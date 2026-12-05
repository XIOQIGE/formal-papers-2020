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

public import Papers.arxiv_2012_02062.RollingBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Section 5 Spanish COVID-19 Case Study and Joint Rolling-Horizon Witness

Formalizes the regional Spanish ventilator redistribution configurations and structural claims from
Section 5 of Blanco, Gázquez, and Leal, *Reallocating and Sharing Health Equipments in Sanitary
Emergency Situations: The COVID-19 Case in Spain*, together with a concrete multiperiod,
multiscenario, two-subperiod rolling-horizon witness:

1. **49-day / 12-subperiod horizon (`spainBreaks`, `spainFortyNineDayBreaks_spec`)**: exact
   disjoint covering partition of `Finset.Icc 1 49` into `12` subperiods.
2. **Madrid regional configuration (`madridLCNetwork`, `madridCNetwork`, `madridRegions`,
   `madridLCConfig_spec`, `madridGraphComparison_spec`)**: `51` hospitals, single logistic center,
   `50` undirected links (`100` directed arcs), universal reachability, `956` extra stock units,
   Section 5 capacity parameters (`γ = 0.8`, `g = 20`, `Q` and `a`), global `(StochP)`
   feasibility via the uncapacitated hub buffer, `(StochP)`/`(RegretP)` attainment, and
   `Φ₂ ≤ Φ₁ ≤ Φ₃ = Φ₄`.
3. **Andalucía regional configuration (`andaluciaGroupNodes`, `andaluciaRegions`,
   `andaluciaLCNetwork`, `andaluciaLCConfig_spec`)**: `106` nodes, `105` undirected links (`210`
   directed arcs), `8` provincial hospital groups `N₁..N₈ = M₁..M₈`, `9`th sharing group `N₉` for
   logistic centers (`0..8`), `429` extra stock units, global feasibility, `(StochP)`/`(RegretP)`
   attainment, and `Φ₁ ≤ Φ₃` when logistic-center ICU demands vanish.
4. **Section 5 scenario ordering (`sectionFive_scenarioOrdering_spec`)**: monotonicity across the
   nested `[0, r_j^±] ⊆ [0, 0.5]` Optimistic / Real / Pessimistic scenarios for `Φ₁`–`Φ₄`.
5. **Two-subperiod rolling-horizon witness (`rollingNet`, `rollingScenario`, `rollingBreaks`,
   `rollingSubPlan`, `twoSubperiod_rolling_spec`)**: joint verification of `(StochP(T_k^+))`
   optimality, Markovian carry-over equivalence, global gluing feasibility, exact `Φ₄`
   decomposition, `Φ₁`–`Φ₃` upper bounds, `(StochP)` and `(RegretP)` optimality,
   `exists_markovHeuristic_feasible`, terminal-period zero-shipment dominance, and strict
   separation against all without-redistribution policies.

## Source correspondence

* `Redistribution_Arxiv.tex`, Section 5 (lines 429–650): Spanish 49-day horizon partitioned into
  `12` subperiods, Madrid and Andalucía C-graph and LC-graph specifications, group/region
  partitions, initial/extra stocks, capacity bounds, Optimistic/Real/Pessimistic scenario
  generation, and rolling-horizon comparison against no-redistribution baselines.
* Quantitative hospital-level CSV datasets, geographical distances, random `[0, 0.5]` scenario
  draws, and Python/Gurobi 9.0 numerical MILP runs reside in external empirical artifacts cited in
  Section 5 rather than the compiled TeX source; unspecified graph weights and ICU capacities are
  represented parametrically.
-/

@[expose] public section

namespace Papers.arxiv_2012_02062

/-! ### 49-Day Horizon Partitioned Into 12 Subperiods -/

section SpainHorizon

/-- Balanced `12`-subperiod breakpoints `breaks k = 4 * k + 1` partitioning the `49`-day Spanish
planning horizon (`1..49`) into `[1, 4], [5, 8], ..., [41, 44], [45, 49]`. -/
def spainBreaks (k : ℕ) : ℕ :=
  4 * k + 1

/-- Definitional formula for `spainBreaks`. -/
lemma spainBreaks_def (k : ℕ) : spainBreaks k = 4 * k + 1 := rfl

/-- **49-day / 12-subperiod horizon partition**: `spainBreaks` satisfies `IsHorizonBreaks 49 12`,
partitions `Finset.Icc 1 49` pairwise disjointly, starts with `[1, 4]`, and ends with the
`5`-day terminal subperiod `[45, 49]` containing day `49`. -/
theorem spainFortyNineDayBreaks_spec :
    IsHorizonBreaks 49 12 spainBreaks ∧
      (Finset.range 12).biUnion (subperiod spainBreaks 12) = Finset.Icc 1 49 ∧
      Set.PairwiseDisjoint ↑(Finset.range 12) (subperiod spainBreaks 12) ∧
      subperiod spainBreaks 12 0 = Finset.Icc 1 4 ∧
      subperiod spainBreaks 12 11 = Finset.Icc 45 49 ∧
      49 ∈ subperiod spainBreaks 12 11 := by
  have hb : IsHorizonBreaks 49 12 spainBreaks :=
    ⟨by decide, rfl, fun k _ ↦ by rw [spainBreaks_def, spainBreaks_def]; omega, rfl⟩
  have h0 : subperiod spainBreaks 12 0 = Finset.Icc 1 4 := by
    rw [subperiod_def, subEnd_of_lt (by decide), spainBreaks_def, spainBreaks_def]
  have h11 : subperiod spainBreaks 12 11 = Finset.Icc 45 49 := by
    rw [subperiod_def, subEnd_last (by decide), spainBreaks_def, spainBreaks_def]
  refine ⟨hb, biUnion_subperiod_eq_Icc hb, subperiod_pairwise_disjoint hb, h0, h11, ?_⟩
  rw [h11]
  decide

end SpainHorizon

/-! ### Madrid Regional Network Configuration (`51` Hospitals, Single Hub) -/

section MadridCaseStudy

/-- Extra ventilator arrivals scheduled for Madrid (`11` Galicia, `22` Andalucía, `10`
Extremadura, `351` Madrid late March, `213` Madrid early April, `9` Murcia, `340` national and
private donations) inside the `[1, 49]` horizon. -/
def madridExtraSchedule (t : ℕ) : ℕ :=
  match t with
  | 20 => 11
  | 22 => 22
  | 23 => 10
  | 24 => 351
  | 26 => 213
  | 27 => 9
  | 34 => 340
  | _ => 0

/-- Definitional formula for `madridExtraSchedule`. -/
lemma madridExtraSchedule_def (t : ℕ) :
    madridExtraSchedule t =
      match t with
      | 20 => 11
      | 22 => 22
      | 23 => 10
      | 24 => 351
      | 26 => 213
      | 27 => 9
      | 34 => 340
      | _ => 0 := rfl

/-- Total Madrid extra stock over the `49`-day horizon equals `956` ventilators. -/
theorem sum_madridExtraSchedule_eq :
    ∑ t ∈ Finset.Icc 1 49, madridExtraSchedule t = 956 := by
  decide

/-- Single-hub `LC-graph` supply network for the Region of Madrid (`51` hospitals, single regional
logistic center `regHub`, single group `N₁ = univ`, `γ = 0.8`, `g = 20`, `Q(regHub) = ⊤`,
`Q(i ≠ regHub) = 20 = 0.4 * 50`, `a(regHub) = ⊤`, `a(i ≠ regHub) = 2 * icuBeds i`). -/
noncomputable def madridLCNetwork (regHub : Fin 51) (w : Fin 51 → Fin 51 → ℝ)
    (hw : ∀ ⦃i j : Fin 51⦄, (logisticCenterDigraph (fun _ ↦ regHub) regHub).Adj i j → 0 ≤ w i j)
    (icuBeds : Fin 51 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) : SupplyNetwork (Fin 51) (Fin 1) where
  toWeightedDigraph := logisticCenterWeightedDigraph (fun _ ↦ regHub) regHub w hw
  groupNodes _ := Finset.univ
  initStock := icuBeds
  initStock_nonneg := hicu
  extraStock _ t := madridExtraSchedule t
  maxLoads i := if i = regHub then ⊤ else (20 : ℝ)
  shareProp _ := 0.8
  shareProp_nonneg _ := by norm_num
  shareProp_le_one _ := by norm_num
  maxDeliveryQty _ := 20
  maxDeliveryQty_nonneg _ := by norm_num
  storageCap i := if i = regHub then ⊤ else ((2 * icuBeds i : ℝ) : WithTop ℝ)

@[simp]
theorem madridLCNetwork_groupNodes (regHub : Fin 51) (w : Fin 51 → Fin 51 → ℝ)
    (hw : ∀ ⦃i j : Fin 51⦄, (logisticCenterDigraph (fun _ ↦ regHub) regHub).Adj i j → 0 ≤ w i j)
    (icuBeds : Fin 51 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) (k : Fin 1) :
    (madridLCNetwork regHub w hw icuBeds hicu).groupNodes k = Finset.univ := rfl

@[simp]
theorem madridLCNetwork_initStock (regHub : Fin 51) (w : Fin 51 → Fin 51 → ℝ)
    (hw : ∀ ⦃i j : Fin 51⦄, (logisticCenterDigraph (fun _ ↦ regHub) regHub).Adj i j → 0 ≤ w i j)
    (icuBeds : Fin 51 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) :
    (madridLCNetwork regHub w hw icuBeds hicu).initStock = icuBeds := rfl

@[simp]
theorem madridLCNetwork_extraStock (regHub : Fin 51) (w : Fin 51 → Fin 51 → ℝ)
    (hw : ∀ ⦃i j : Fin 51⦄, (logisticCenterDigraph (fun _ ↦ regHub) regHub).Adj i j → 0 ≤ w i j)
    (icuBeds : Fin 51 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) (k : Fin 1) (t : ℕ) :
    (madridLCNetwork regHub w hw icuBeds hicu).extraStock k t = madridExtraSchedule t := rfl

@[simp]
theorem madridLCNetwork_toWeightedDigraph (regHub : Fin 51) (w : Fin 51 → Fin 51 → ℝ)
    (hw : ∀ ⦃i j : Fin 51⦄, (logisticCenterDigraph (fun _ ↦ regHub) regHub).Adj i j → 0 ≤ w i j)
    (icuBeds : Fin 51 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) :
    (madridLCNetwork regHub w hw icuBeds hicu).toWeightedDigraph =
      logisticCenterWeightedDigraph (fun _ ↦ regHub) regHub w hw := rfl

/-- Complete-graph (`C-graph`) supply network for the Region of Madrid (`51` hospitals,
`Q = 5`, `γ = 0.8`, `g = 20`, storage capacity `2 * icuBeds i`). -/
noncomputable def madridCNetwork (w : Fin 51 → Fin 51 → ℝ)
    (hw : ∀ ⦃i j : Fin 51⦄, i ≠ j → 0 ≤ w i j)
    (icuBeds : Fin 51 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) : SupplyNetwork (Fin 51) (Fin 1) where
  toWeightedDigraph := completeWeightedDigraph (Fin 51) w hw
  groupNodes _ := Finset.univ
  initStock := icuBeds
  initStock_nonneg := hicu
  extraStock _ t := madridExtraSchedule t
  maxLoads _ := (5 : ℝ)
  shareProp _ := 0.8
  shareProp_nonneg _ := by norm_num
  shareProp_le_one _ := by norm_num
  maxDeliveryQty _ := 20
  maxDeliveryQty_nonneg _ := by norm_num
  storageCap i := ((2 * icuBeds i : ℝ) : WithTop ℝ)

@[simp]
theorem madridCNetwork_toWeightedDigraph (w : Fin 51 → Fin 51 → ℝ)
    (hw : ∀ ⦃i j : Fin 51⦄, i ≠ j → 0 ≤ w i j)
    (icuBeds : Fin 51 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) :
    (madridCNetwork w hw icuBeds hicu).toWeightedDigraph =
      completeWeightedDigraph (Fin 51) w hw := rfl

/-- Single regional evaluation set `M₁ = univ` for Madrid matching `N₁`. -/
def madridRegions : Fin 1 → Finset (Fin 51) :=
  fun _ ↦ Finset.univ

/-- Definitional formula for `madridRegions`. -/
lemma madridRegions_def (k : Fin 1) : madridRegions k = Finset.univ := rfl

/-- Without-redistribution baseline allocating all Madrid extra stock to the uncapacitated
regional hub `regHub`. -/
def madridHubBufferPlan (regHub : Fin 51) : AllocationPlan (Fin 51) (Fin 1) where
  share i _ t := if i = regHub then madridExtraSchedule t else 0
  ship _ _ _ := 0
  load _ _ _ := 0

@[simp]
theorem madridHubBufferPlan_share (regHub i : Fin 51) (k : Fin 1) (t : ℕ) :
    (madridHubBufferPlan regHub).share i k t =
      if i = regHub then madridExtraSchedule t else 0 := rfl

@[simp]
theorem madridHubBufferPlan_ship (regHub i j : Fin 51) (t : ℕ) :
    (madridHubBufferPlan regHub).ship i j t = 0 := rfl

@[simp]
theorem madridHubBufferPlan_load (regHub i j : Fin 51) (t : ℕ) :
    (madridHubBufferPlan regHub).load i j t = 0 := rfl

private lemma madridRegions_isPartition : IsRegionPartition madridRegions := by
  rw [isRegionPartition_def]
  refine ⟨fun i ↦ ⟨0, by simp [madridRegions_def]⟩, fun k₁ k₂ hne ↦ ?_⟩
  exact False.elim (hne (Subsingleton.elim k₁ k₂))

private lemma madrid_hubBuffer_feasible {Ω : Type*} [Fintype Ω] (regHub : Fin 51)
    (w : Fin 51 → Fin 51 → ℝ)
    (hw : ∀ ⦃i j : Fin 51⦄, (logisticCenterDigraph (fun _ ↦ regHub) regHub).Adj i j → 0 ≤ w i j)
    (icuBeds : Fin 51 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) (scen : ScenarioDistribution (Fin 51) Ω) :
    IsGloballyFeasible (madridLCNetwork regHub w hw icuBeds hicu) scen 49
      (madridHubBufferPlan regHub) := by
  classical
  let net := madridLCNetwork regHub w hw icuBeds hicu
  let plan := madridHubBufferPlan regHub
  have hnr : plan.IsNoRedistribution := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hQ : ∀ i : Fin 51, (0 : WithTop ℝ) ≤ net.maxLoads i := fun i ↦ by
    change (0 : WithTop ℝ) ≤ if i = regHub then (⊤ : WithTop ℝ) else ((20 : ℝ) : WithTop ℝ)
    split_ifs
    · exact le_top
    · exact WithTop.coe_le_coe.mpr (by norm_num)
  rw [isGloballyFeasible_def, isFeasiblePlan_of_isNoRedistribution net scen.demand Finset.univ 1 49
    hnr hQ]
  refine ⟨fun k t _ ↦ ?_, fun ω _ i t _ ↦ ?_⟩
  · simp [net, plan]
  · change (excess net scen.demand 1 plan i t ω : WithTop ℝ) ≤
      if i = regHub then (⊤ : WithTop ℝ) else ((2 * icuBeds i : ℝ) : WithTop ℝ)
    split_ifs with heq
    · exact le_top
    · rw [WithTop.coe_le_coe, excess_le_iff]
      refine ⟨mul_nonneg (by norm_num) (hicu i), ?_⟩
      have hS : cumStock net 1 plan i t = icuBeds i := by
        rw [cumStock_def, madridLCNetwork_initStock]
        have hzero : (∑ k ∈ @Finset.filter (Fin 1) (fun k ↦ i ∈ net.groupNodes k)
            (fun _ ↦ Classical.propDecidable _) Finset.univ,
            ∑ t' ∈ Finset.Icc 1 t, (plan.share i k t' : ℝ)) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [plan, madridHubBufferPlan_share, heq]
        rw [hzero, add_zero]
      have hR := cumReceived_eq_zero_of_isNoRedistribution net 1 hnr i t
      have hP := prevDelivered_eq_zero_of_isNoRedistribution net 1 hnr i t
      rw [preDemandStock_def, hS, hR, hP]
      linarith [hicu i, scen.demand_nonneg i t ω]

/-- **Madrid `LC-graph` specification and attainment**: verifies the `50` undirected links (`100`
directed arcs) and universal reachability, `956` extra ventilators, `IsRegionPartition` for `M₁`,
global `(StochP)` feasibility, existence of global `(StochP)` and `(RegretP)` optima across all
four criteria `Φ₁`–`Φ₄`, and `Φ₂ ≤ Φ₁ ≤ Φ₃ = Φ₄`. -/
theorem madridLCConfig_spec {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (regHub : Fin 51)
    (w : Fin 51 → Fin 51 → ℝ)
    (hw : ∀ ⦃i j : Fin 51⦄, (logisticCenterDigraph (fun _ ↦ regHub) regHub).Adj i j → 0 ≤ w i j)
    (icuBeds : Fin 51 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) (scen : ScenarioDistribution (Fin 51) Ω) :
    let net := madridLCNetwork regHub w hw icuBeds hicu
    (logisticCenterDigraph (fun _ ↦ regHub) regHub).toSimpleGraphInclusive.edgeFinset.card = 50 ∧
      (Finset.univ.filter fun p : Fin 51 × Fin 51 ↦
        (logisticCenterDigraph (fun _ ↦ regHub) regHub).Adj p.1 p.2).card = 100 ∧
      (∀ i j : Fin 51, net.Reachable i j) ∧
      IsRegionPartition madridRegions ∧
      ∑ t ∈ Finset.Icc 1 49, net.extraStock 0 t = 956 ∧
      IsGloballyFeasible net scen 49 (madridHubBufferPlan regHub) ∧
      ((∃ p1, IsGloballyFeasible net scen 49 p1 ∧
        IsLeast {y : ℝ | ∃ p, IsGloballyFeasible net scen 49 p ∧ objPhi1 net scen 1 49 p = y}
          (objPhi1 net scen 1 49 p1)) ∧
      (∃ p4, IsGloballyFeasible net scen 49 p4 ∧
        IsLeast {y : ℝ | ∃ p, IsGloballyFeasible net scen 49 p ∧ objPhi4 net scen 1 49 p = y}
          (objPhi4 net scen 1 49 p4)) ∧
      (∃ r2, IsRegretEpigraphFeasible net scen 1 49 (objPhi2 net)
        (maxRegret net scen 1 49 (objPhi2 net) r2) r2) ∧
      (∃ r4, IsRegretEpigraphFeasible net scen 1 49 (objPhi4 net)
        (maxRegret net scen 1 49 (objPhi4 net) r4) r4)) ∧
      ∀ p : AllocationPlan (Fin 51) (Fin 1),
        objPhi2 net scen 1 49 p ≤ objPhi1 net scen 1 49 p ∧
        objPhi1 net scen 1 49 p ≤ objPhi3 madridRegions net scen 1 49 p ∧
        objPhi3 madridRegions net scen 1 49 p = objPhi4 net scen 1 49 p := by
  intro net
  have hspec := madridSingleHubLC_spec regHub
  have hfeas := madrid_hubBuffer_feasible regHub w hw icuBeds hicu scen
  have hne : ∃ p, IsFeasiblePlan net scen.demand Finset.univ 1 49 p := ⟨_, hfeas⟩
  refine ⟨hspec.1, hspec.2.1, logisticCenterWeightedDigraph_reachable (fun _ ↦ rfl),
    madridRegions_isPartition, sum_madridExtraSchedule_eq, hfeas, ⟨?_, ?_, ?_, ?_⟩, fun p ↦ ?_⟩
  · simpa [isGloballyFeasible_def] using exists_isLeast_objPhi1 net scen 1 49 Finset.univ hne
  · simpa [isGloballyFeasible_def] using exists_isLeast_objPhi4 net scen 1 49 Finset.univ hne
  · obtain ⟨r2, hr2, _⟩ := exists_isLeast_regretEpigraph_objPhi2 net scen 1 49 hne
    exact ⟨r2, hr2⟩
  · obtain ⟨r4, hr4, _⟩ := exists_isLeast_regretEpigraph_objPhi4 net scen 1 49 hne
    exact ⟨r4, hr4⟩
  · exact ⟨objPhi2_le_objPhi1 net scen 1 49 p,
      objPhi1_le_objPhi3_of_isRegionPartition net scen 1 49 p madridRegions_isPartition,
      objPhi3_eq_objPhi4_of_unique net scen 1 49 p madridRegions_isPartition⟩

/-- **Madrid `C-graph` vs. `LC-graph` comparison**: direct `C-graph` delivery times weakly
dominate `LC-graph` shortest-path times whenever arc weights satisfy `wC ≤ wLC` along `LC` arcs,
and both graph structures are universally reachable on `Fin 51`. -/
theorem madridGraphComparison_spec (regHub : Fin 51)
    {wC wLC : Fin 51 → Fin 51 → ℝ}
    (hwC : ∀ ⦃i j : Fin 51⦄, i ≠ j → 0 ≤ wC i j)
    (hwLC : ∀ ⦃i j : Fin 51⦄, (logisticCenterDigraph (fun _ ↦ regHub) regHub).Adj i j →
      0 ≤ wLC i j)
    (hwLe : ∀ ⦃u v : Fin 51⦄, (logisticCenterDigraph (fun _ ↦ regHub) regHub).Adj u v →
      wC u v ≤ wLC u v)
    (icuBeds : Fin 51 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) (i j : Fin 51) :
    (madridCNetwork wC hwC icuBeds hicu).Reachable i j ∧
      (madridLCNetwork regHub wLC hwLC icuBeds hicu).Reachable i j ∧
      (madridCNetwork wC hwC icuBeds hicu).shortestPathLength i j ≤
        (madridLCNetwork regHub wLC hwLC icuBeds hicu).shortestPathLength i j := by
  rw [madridCNetwork_toWeightedDigraph, madridLCNetwork_toWeightedDigraph]
  exact ⟨completeWeightedDigraph_reachable wC hwC i j,
    logisticCenterWeightedDigraph_reachable (provHub := fun _ ↦ regHub) (regHub := regHub)
      (fun _ ↦ rfl) i j,
    logisticCenterWeightedDigraph_shortestPathLength_ge_complete (provHub := fun _ ↦ regHub)
      (regHub := regHub) (fun _ ↦ rfl) hwLe i j⟩

end MadridCaseStudy

/-! ### Andalucía Regional Network Configuration (`106` Nodes, `8` Provinces, `9` Groups) -/

section AndaluciaCaseStudy

/-- Sharing groups `N₁..N₉` for Andalucía (`Fin 106` nodes): `k < 8` gives the hospitals of
province `k + 1` (`9 ≤ i.1`), and `k = 8` (`N₉`) collects the logistic centers (`i.1 < 9`). -/
def andaluciaGroupNodes (k : Fin 9) : Finset (Fin 106) :=
  if k.1 < 8 then Finset.univ.filter fun i : Fin 106 ↦ 9 ≤ i.1 ∧ (andaluciaSampleHub i).1 = k.1 + 1
  else Finset.univ.filter fun i : Fin 106 ↦ i.1 < 9

/-- Definitional formula for `andaluciaGroupNodes`. -/
lemma andaluciaGroupNodes_def (k : Fin 9) :
    andaluciaGroupNodes k =
      if k.1 < 8 then
        Finset.univ.filter fun i : Fin 106 ↦ 9 ≤ i.1 ∧ (andaluciaSampleHub i).1 = k.1 + 1
      else Finset.univ.filter fun i : Fin 106 ↦ i.1 < 9 := rfl

/-- Evaluation regions `M₁..M₈` for `Φ₃` in Andalucía, matching the eight provincial hospital
groups `N₁..N₈` while omitting the logistic-center group `N₉`. -/
def andaluciaRegions (k : Fin 8) : Finset (Fin 106) :=
  andaluciaGroupNodes k.castSucc

/-- Definitional formula for `andaluciaRegions`. -/
lemma andaluciaRegions_def (k : Fin 8) :
    andaluciaRegions k =
      Finset.univ.filter fun i : Fin 106 ↦ 9 ≤ i.1 ∧ (andaluciaSampleHub i).1 = k.1 + 1 := by
  rw [andaluciaRegions, andaluciaGroupNodes_def]
  split_ifs with h
  · rfl
  · exact absurd k.isLt h

private lemma andaluciaSampleHub_hospital_range :
    ∀ i : Fin 106, 9 ≤ i.1 → 1 ≤ (andaluciaSampleHub i).1 ∧ (andaluciaSampleHub i).1 < 9 := by
  decide

private lemma andaluciaGroupNodes_isPartition : IsRegionPartition andaluciaGroupNodes := by
  rw [isRegionPartition_def]
  refine ⟨fun i ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩
  · by_cases hi : i.1 < 9
    · refine ⟨(8 : Fin 9), ?_⟩
      rw [andaluciaGroupNodes_def]
      simp [hi]
    · have hi9 : 9 ≤ i.1 := Nat.le_of_not_lt hi
      have hrange := andaluciaSampleHub_hospital_range i hi9
      refine ⟨⟨(andaluciaSampleHub i).1 - 1, by omega⟩, ?_⟩
      rw [andaluciaGroupNodes_def]
      have hk : (⟨(andaluciaSampleHub i).1 - 1, by omega⟩ : Fin 9).1 < 8 := by dsimp; omega
      simp [hk, hi9, Nat.sub_add_cancel hrange.1]
  · rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [andaluciaGroupNodes_def] at hi₁ hi₂
    split_ifs at hi₁ hi₂ with h1 h2
    · rw [Finset.mem_filter] at hi₁ hi₂
      have heq : k₁.1 = k₂.1 := by omega
      exact hne (Fin.ext heq)
    · rw [Finset.mem_filter] at hi₁ hi₂
      omega
    · rw [Finset.mem_filter] at hi₁ hi₂
      omega
    · have heq : k₁.1 = k₂.1 := by omega
      exact hne (Fin.ext heq)

private lemma andaluciaRegions_partition_hospitals :
    Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin 8)) andaluciaRegions ∧
      (Finset.univ : Finset (Fin 8)).biUnion andaluciaRegions =
        Finset.univ.filter fun i : Fin 106 ↦ 9 ≤ i.1 := by
  refine ⟨fun k₁ _ k₂ _ hne ↦ ?_, ?_⟩
  · dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [andaluciaRegions_def, Finset.mem_filter] at hi₁ hi₂
    exact hne (Fin.ext (by omega))
  · ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      andaluciaRegions_def]
    constructor
    · rintro ⟨k, hk1, _⟩
      exact hk1
    · intro hi9
      have hrange := andaluciaSampleHub_hospital_range i hi9
      exact ⟨⟨(andaluciaSampleHub i).1 - 1, by omega⟩, hi9, by dsimp; omega⟩

/-- Andalucía extra stock (`429` ventilators from national supply/donations in the second week of
April, assigned to the logistic-center sharing group `N₉` at day `34`). -/
def andaluciaExtraSchedule (k : Fin 9) (t : ℕ) : ℕ :=
  if k = (8 : Fin 9) ∧ t = 34 then 429 else 0

/-- Definitional formula for `andaluciaExtraSchedule`. -/
lemma andaluciaExtraSchedule_def (k : Fin 9) (t : ℕ) :
    andaluciaExtraSchedule k t = if k = (8 : Fin 9) ∧ t = 34 then 429 else 0 := rfl

/-- Load bound `Q_i` for the Andalucía `LC-graph`: `⊤` on logistic centers (`i < 9`) and
`0.4` times the degree of node `i`'s provincial logistic center on hospitals (`9 ≤ i`). -/
noncomputable def andaluciaMaxLoads (i : Fin 106) : WithTop ℝ :=
  if i.1 < 9 then ⊤
  else ((0.4 * ((Finset.univ.filter fun j : Fin 106 ↦
    (logisticCenterDigraph andaluciaSampleHub 0).Adj (andaluciaSampleHub i) j).card : ℝ) : ℝ) :
    WithTop ℝ)

/-- Definitional formula for `andaluciaMaxLoads`. -/
lemma andaluciaMaxLoads_def (i : Fin 106) :
    andaluciaMaxLoads i =
      if i.1 < 9 then ⊤
      else ((0.4 * ((Finset.univ.filter fun j : Fin 106 ↦
        (logisticCenterDigraph andaluciaSampleHub 0).Adj (andaluciaSampleHub i) j).card : ℝ) :
        ℝ) : WithTop ℝ) := rfl

/-- Andalucía `LC-graph` supply network on `Fin 106` with `9` sharing groups `N₁..N₉`, `429`
extra ventilators, `γ = 0.8`, `g = 20`, infinite hub storage caps, and `2 * icuBeds i` hospital
storage caps. -/
noncomputable def andaluciaLCNetwork (w : Fin 106 → Fin 106 → ℝ)
    (hw : ∀ ⦃i j : Fin 106⦄,
      (logisticCenterDigraph andaluciaSampleHub 0).Adj i j → 0 ≤ w i j)
    (icuBeds : Fin 106 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) : SupplyNetwork (Fin 106) (Fin 9) where
  toWeightedDigraph := logisticCenterWeightedDigraph andaluciaSampleHub 0 w hw
  groupNodes := andaluciaGroupNodes
  initStock := icuBeds
  initStock_nonneg := hicu
  extraStock := andaluciaExtraSchedule
  maxLoads := andaluciaMaxLoads
  shareProp _ := 0.8
  shareProp_nonneg _ := by norm_num
  shareProp_le_one _ := by norm_num
  maxDeliveryQty _ := 20
  maxDeliveryQty_nonneg _ := by norm_num
  storageCap i := if i.1 < 9 then ⊤ else ((2 * icuBeds i : ℝ) : WithTop ℝ)

/-- Without-redistribution baseline allocating Andalucía's `429` extra ventilators to regional
logistic center `0 ∈ N₉`. -/
def andaluciaHubBufferPlan : AllocationPlan (Fin 106) (Fin 9) where
  share i k t := if i = 0 ∧ k = (8 : Fin 9) ∧ t = 34 then 429 else 0
  ship _ _ _ := 0
  load _ _ _ := 0

@[simp]
theorem andaluciaHubBufferPlan_share (i : Fin 106) (k : Fin 9) (t : ℕ) :
    andaluciaHubBufferPlan.share i k t =
      if i = 0 ∧ k = (8 : Fin 9) ∧ t = 34 then 429 else 0 := rfl

private lemma andalucia_hubBuffer_feasible {Ω : Type*} [Fintype Ω] (w : Fin 106 → Fin 106 → ℝ)
    (hw : ∀ ⦃i j : Fin 106⦄, (logisticCenterDigraph andaluciaSampleHub 0).Adj i j → 0 ≤ w i j)
    (icuBeds : Fin 106 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) (scen : ScenarioDistribution (Fin 106) Ω) :
    IsGloballyFeasible (andaluciaLCNetwork w hw icuBeds hicu) scen 49
      andaluciaHubBufferPlan := by
  classical
  let net := andaluciaLCNetwork w hw icuBeds hicu
  let plan := andaluciaHubBufferPlan
  have hnr : plan.IsNoRedistribution := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hQ : ∀ i : Fin 106, (0 : WithTop ℝ) ≤ net.maxLoads i := fun i ↦ by
    change (0 : WithTop ℝ) ≤ andaluciaMaxLoads i
    rw [andaluciaMaxLoads_def]
    split_ifs
    · exact le_top
    · exact WithTop.coe_le_coe.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  rw [isGloballyFeasible_def, isFeasiblePlan_of_isNoRedistribution net scen.demand Finset.univ 1 49
    hnr hQ]
  refine ⟨fun k t _ ↦ ?_, fun ω _ i t _ ↦ ?_⟩
  · change ∑ i ∈ andaluciaGroupNodes k, plan.share i k t = andaluciaExtraSchedule k t
    rw [andaluciaExtraSchedule_def]
    by_cases hkt : k = (8 : Fin 9) ∧ t = 34
    · rcases hkt with ⟨rfl, rfl⟩
      have h0 : (0 : Fin 106) ∈ andaluciaGroupNodes (8 : Fin 9) := by
        rw [andaluciaGroupNodes_def]; simp
      have hcongr : ∑ i ∈ andaluciaGroupNodes (8 : Fin 9), plan.share i (8 : Fin 9) 34 =
          ∑ i ∈ andaluciaGroupNodes (8 : Fin 9), if i = 0 then 429 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          change andaluciaHubBufferPlan.share i (8 : Fin 9) 34 = _
          rw [andaluciaHubBufferPlan_share]
          simp
      rw [hcongr, Finset.sum_ite_eq']
      simp [h0]
    · have hzero : ∑ i ∈ andaluciaGroupNodes k, plan.share i k t = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          change andaluciaHubBufferPlan.share i k t = 0
          rw [andaluciaHubBufferPlan_share, ite_eq_right_iff]
          exact fun h ↦ False.elim (hkt h.2)
      rw [hzero]
      symm
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hkt h)
  · change (excess net scen.demand 1 plan i t ω : WithTop ℝ) ≤
      if i.1 < 9 then (⊤ : WithTop ℝ) else ((2 * icuBeds i : ℝ) : WithTop ℝ)
    split_ifs with hhub
    · exact le_top
    · rw [WithTop.coe_le_coe, excess_le_iff]
      refine ⟨mul_nonneg (by norm_num) (hicu i), ?_⟩
      have hne0 : i ≠ 0 := fun h0 ↦ hhub (by subst h0; decide)
      have hS : cumStock net 1 plan i t = icuBeds i := by
        rw [cumStock_def]
        have hinit : net.initStock i = icuBeds i := rfl
        have hzero : (∑ k ∈ @Finset.filter (Fin 9) (fun k ↦ i ∈ net.groupNodes k)
            (fun _ ↦ Classical.propDecidable _) Finset.univ,
            ∑ t' ∈ Finset.Icc 1 t, (plan.share i k t' : ℝ)) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [plan, andaluciaHubBufferPlan_share, hne0]
        rw [hinit, hzero, add_zero]
      have hR := cumReceived_eq_zero_of_isNoRedistribution net 1 hnr i t
      have hP := prevDelivered_eq_zero_of_isNoRedistribution net 1 hnr i t
      rw [preDemandStock_def, hS, hR, hP]
      linarith [hicu i, scen.demand_nonneg i t ω]

private lemma unitExpectedNCD_eq_zero_of_demand_zero {V P Ω : Type*} [Fintype V] [Fintype P]
    [Fintype Ω] (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) {q : ℕ}
    {plan : AllocationPlan V P} (hfeas : IsGloballyFeasible net scen q plan) {i : V}
    (hd : ∀ t ω, scen.demand i t ω = 0) :
    unitExpectedNCD net scen 1 q plan i = 0 := by
  let ⟨ω₀⟩ := scen.nonempty
  rw [unitExpectedNCD_eq_sum_expectedPosNCD]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [expectedPosNCD_def]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  have hinv := netInventory_nonneg_of_feasible (by decide) ⟨ω₀, Finset.mem_univ ω₀⟩
    (fun _ _ j t' ↦ scen.demand_nonneg j t' _) hfeas i ht
  have hpos0 : posNonCoveredDemand net scen.demand 1 plan i t ω = 0 := by
    rw [posNonCoveredDemand_def, max_eq_left]
    rw [nonCoveredDemand_def, hd t ω]
    linarith
  rw [hpos0, mul_zero]

/-- **Andalucía `LC-graph` specification and attainment**: verifies the `105` undirected links
(`210` directed arcs) and universal reachability, the partition of `Fin 106` by sharing groups
`N₁..N₉` and of the `97` hospital nodes by evaluation regions `M₁..M₈`, the total extra stock `429`,
global `(StochP)` feasibility, `(StochP)` and `(RegretP)` attainment for `Φ₁`–`Φ₄`, the
unconditional objective inequalities, and `Φ₁ ≤ Φ₃` for feasible plans when logistic centers carry
zero patient ICU demand. -/
theorem andaluciaLCConfig_spec {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Fin 106 → Fin 106 → ℝ)
    (hw : ∀ ⦃i j : Fin 106⦄, (logisticCenterDigraph andaluciaSampleHub 0).Adj i j → 0 ≤ w i j)
    (icuBeds : Fin 106 → ℝ) (hicu : ∀ i, 0 ≤ icuBeds i) (scen : ScenarioDistribution (Fin 106) Ω) :
    let net := andaluciaLCNetwork w hw icuBeds hicu
    (logisticCenterDigraph andaluciaSampleHub 0).toSimpleGraphInclusive.edgeFinset.card = 105 ∧
      (Finset.univ.filter fun p : Fin 106 × Fin 106 ↦
        (logisticCenterDigraph andaluciaSampleHub 0).Adj p.1 p.2).card = 210 ∧
      (∀ i j : Fin 106, net.Reachable i j) ∧
      IsRegionPartition net.groupNodes ∧
      Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin 8)) andaluciaRegions ∧
      (Finset.univ : Finset (Fin 8)).biUnion andaluciaRegions =
        (Finset.univ.filter fun i : Fin 106 ↦ 9 ≤ i.1) ∧
      (∑ k : Fin 9, ∑ t ∈ Finset.Icc 1 49, net.extraStock k t) = 429 ∧
      IsGloballyFeasible net scen 49 andaluciaHubBufferPlan ∧
      ((∃ p1, IsGloballyFeasible net scen 49 p1 ∧
        IsLeast {y : ℝ | ∃ p, IsGloballyFeasible net scen 49 p ∧ objPhi1 net scen 1 49 p = y}
          (objPhi1 net scen 1 49 p1)) ∧
      (∃ p3, IsGloballyFeasible net scen 49 p3 ∧
        IsLeast {y : ℝ | ∃ p, IsGloballyFeasible net scen 49 p ∧
          objPhi3 andaluciaRegions net scen 1 49 p = y}
          (objPhi3 andaluciaRegions net scen 1 49 p3)) ∧
      (∃ r3, IsRegretEpigraphFeasible net scen 1 49 (objPhi3 andaluciaRegions net)
        (maxRegret net scen 1 49 (objPhi3 andaluciaRegions net) r3) r3) ∧
      (∃ r4, IsRegretEpigraphFeasible net scen 1 49 (objPhi4 net)
        (maxRegret net scen 1 49 (objPhi4 net) r4) r4)) ∧
      (∀ p : AllocationPlan (Fin 106) (Fin 9),
        objPhi2 net scen 1 49 p ≤ objPhi1 net scen 1 49 p ∧
        objPhi3 andaluciaRegions net scen 1 49 p ≤ objPhi4 net scen 1 49 p) ∧
      ((∀ i : Fin 106, i.1 < 9 → ∀ t ω, scen.demand i t ω = 0) →
        ∀ p : AllocationPlan (Fin 106) (Fin 9), IsGloballyFeasible net scen 49 p →
          objPhi1 net scen 1 49 p ≤ objPhi3 andaluciaRegions net scen 1 49 p) := by
  intro net
  have hspec := andaluciaSampleLC_spec
  have hpart := andaluciaRegions_partition_hospitals
  have hfeas := andalucia_hubBuffer_feasible w hw icuBeds hicu scen
  have hne : ∃ p, IsFeasiblePlan net scen.demand Finset.univ 1 49 p := ⟨_, hfeas⟩
  have hsum_ext : (∑ k : Fin 9, ∑ t ∈ Finset.Icc 1 49, net.extraStock k t) = 429 := by
    change (∑ k : Fin 9, ∑ t ∈ Finset.Icc 1 49, andaluciaExtraSchedule k t) = 429
    rw [Finset.sum_eq_single (8 : Fin 9)]
    · rw [Finset.sum_eq_single 34]
      · simp [andaluciaExtraSchedule_def]
      · intro t _ ht
        simp [andaluciaExtraSchedule_def, ht]
      · intro h34
        exact False.elim (h34 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · intro k _ hk
      exact Finset.sum_eq_zero fun t _ ↦ by simp [andaluciaExtraSchedule_def, hk]
    · intro hk
      exact False.elim (hk (Finset.mem_univ _))
  refine ⟨hspec.1, hspec.2.1, logisticCenterWeightedDigraph_reachable andaluciaSampleHub_idem,
    andaluciaGroupNodes_isPartition, hpart.1, hpart.2, hsum_ext, hfeas, ⟨?_, ?_, ?_, ?_⟩,
    fun p ↦ ⟨objPhi2_le_objPhi1 net scen 1 49 p,
      objPhi3_le_objPhi4 net scen 1 49 p andaluciaRegions⟩,
    fun hzero p hp ↦ ?_⟩
  · simpa [isGloballyFeasible_def] using exists_isLeast_objPhi1 net scen 1 49 Finset.univ hne
  · simpa [isGloballyFeasible_def] using
      exists_isLeast_objPhi3 net scen 1 49 andaluciaRegions Finset.univ hne
  · obtain ⟨r3, hr3, _⟩ := exists_isLeast_regretEpigraph_objPhi3 andaluciaRegions net scen 1 49 hne
    exact ⟨r3, hr3⟩
  · obtain ⟨r4, hr4, _⟩ := exists_isLeast_regretEpigraph_objPhi4 net scen 1 49 hne
    exact ⟨r4, hr4⟩
  · rw [objPhi1_def]
    refine finsetMax_le (objPhi3_nonneg andaluciaRegions net scen 1 49 p) fun i _ ↦ ?_
    by_cases hi : i.1 < 9
    · rw [unitExpectedNCD_eq_zero_of_demand_zero net scen hp (hzero i hi)]
      exact objPhi3_nonneg andaluciaRegions net scen 1 49 p
    · have hi_mem : i ∈ (Finset.univ : Finset (Fin 8)).biUnion andaluciaRegions := by
        rw [hpart.2, Finset.mem_filter]
        exact ⟨Finset.mem_univ i, Nat.le_of_not_lt hi⟩
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hi_mem
      rw [objPhi3_eq_max_sum_unitExpectedNCD]
      exact (Finset.single_le_sum (fun i' _ ↦ unitExpectedNCD_nonneg net scen 1 49 p i') hk).trans
        (le_finsetMax (fun k' ↦ ∑ i' ∈ andaluciaRegions k', unitExpectedNCD net scen 1 49 p i')
          (Finset.mem_univ k))

end AndaluciaCaseStudy

/-! ### Scenario Ordering (`Optimistic ≤ Real ≤ Pessimistic`) -/

section ScenarioMonotonicity

/-- **Scenario ordering**: under provincial/unit multiplicative perturbations
`rMinus i ∈ [0, rMinusP (prov i)] ⊆ [0, 0.5]` and `rPlus i ∈ [0, rPlusP (prov i)] ⊆ [0, 0.5]`,
the Optimistic, Real, and Pessimistic scenario demands lie in the `[0.5, 1.5]` envelope around
`scen.demand`, and satisfy `Φ_m(Optimistic) ≤ Φ_m(Real) ≤ Φ_m(Pessimistic)` simultaneously for
`Φ₁, Φ₂, Φ₃, Φ₄` and every `plan`. -/
theorem sectionFive_scenarioOrdering_spec {V P Ω R : Type*} [Fintype V] [Fintype P] [Fintype Ω]
    [Fintype R] (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (prov : V → P) (rMinusP rPlusP : P → ℝ) (rMinus rPlus : V → ℝ)
    (hrMP : ∀ j, 0 ≤ rMinusP j ∧ rMinusP j ≤ 0.5)
    (hrPP : ∀ j, 0 ≤ rPlusP j ∧ rPlusP j ≤ 0.5)
    (hrM : ∀ i, 0 ≤ rMinus i ∧ rMinus i ≤ rMinusP (prov i))
    (hrP : ∀ i, 0 ≤ rPlus i ∧ rPlus i ≤ rPlusP (prov i))
    (regions : R → Finset V) (tStart tEnd : ℕ) (plan : AllocationPlan V P) :
    have hM1 : ∀ i, rMinus i ≤ 1 := fun i ↦ (hrM i).2.trans ((hrMP (prov i)).2.trans (by norm_num))
    have hP0 : ∀ i, 0 ≤ rPlus i := fun i ↦ (hrP i).1
    let scenOpt := scen.optimistic rMinus hM1
    let scenPes := scen.pessimistic rPlus hP0
    (∀ i t ω, 0.5 * scen.demand i t ω ≤ scenOpt.demand i t ω ∧
      scenPes.demand i t ω ≤ 1.5 * scen.demand i t ω) ∧
      objPhi1 net scenOpt tStart tEnd plan ≤ objPhi1 net scen tStart tEnd plan ∧
      objPhi1 net scen tStart tEnd plan ≤ objPhi1 net scenPes tStart tEnd plan ∧
      objPhi2 net scenOpt tStart tEnd plan ≤ objPhi2 net scen tStart tEnd plan ∧
      objPhi2 net scen tStart tEnd plan ≤ objPhi2 net scenPes tStart tEnd plan ∧
      objPhi3 regions net scenOpt tStart tEnd plan ≤ objPhi3 regions net scen tStart tEnd plan ∧
      objPhi3 regions net scen tStart tEnd plan ≤ objPhi3 regions net scenPes tStart tEnd plan ∧
      objPhi4 net scenOpt tStart tEnd plan ≤ objPhi4 net scen tStart tEnd plan ∧
      objPhi4 net scen tStart tEnd plan ≤ objPhi4 net scenPes tStart tEnd plan := by
  have hM1 : ∀ i, rMinus i ≤ 1 := fun i ↦ (hrM i).2.trans ((hrMP (prov i)).2.trans (by norm_num))
  have hP0 : ∀ i, 0 ≤ rPlus i := fun i ↦ (hrP i).1
  have hOR_d : ∀ i t ω, (scen.optimistic rMinus hM1).demand i t ω ≤ scen.demand i t ω := by
    intro i t ω
    change optimisticDemand rMinus (fun i' t' ↦ scen.demand i' t' ω) i t ≤ scen.demand i t ω
    exact optimisticDemand_le (d := fun i' t' ↦ scen.demand i' t' ω) (hrM i).1
      (scen.demand_nonneg i t ω)
  have hRP_d : ∀ i t ω, scen.demand i t ω ≤ (scen.pessimistic rPlus hP0).demand i t ω := by
    intro i t ω
    change scen.demand i t ω ≤ pessimisticDemand rPlus (fun i' t' ↦ scen.demand i' t' ω) i t
    exact le_pessimisticDemand (d := fun i' t' ↦ scen.demand i' t' ω) (hrP i).1
      (scen.demand_nonneg i t ω)
  have henv : ∀ i t ω, 0.5 * scen.demand i t ω ≤ (scen.optimistic rMinus hM1).demand i t ω ∧
      (scen.pessimistic rPlus hP0).demand i t ω ≤ 1.5 * scen.demand i t ω := by
    intro i t ω
    rw [ScenarioDistribution.optimistic_demand, ScenarioDistribution.pessimistic_demand]
    have hM_half : rMinus i ≤ 0.5 := (hrM i).2.trans (hrMP (prov i)).2
    have hP_half : rPlus i ≤ 0.5 := (hrP i).2.trans (hrPP (prov i)).2
    have hd := scen.demand_nonneg i t ω
    exact ⟨by nlinarith, by nlinarith⟩
  have hOR := objPhi_mono_demand net tStart tEnd plan (scen.optimistic_prob rMinus hM1) hOR_d
  have hRP := objPhi_mono_demand net tStart tEnd plan (scen.pessimistic_prob rPlus hP0).symm hRP_d
  have hOR3 := objPhi3_mono_demand net tStart tEnd plan regions
    (scen.optimistic_prob rMinus hM1) hOR_d
  have hRP3 := objPhi3_mono_demand net tStart tEnd plan regions
    (scen.pessimistic_prob rPlus hP0).symm hRP_d
  exact ⟨henv, hOR.1, hRP.1, hOR.2.1, hRP.2.1, hOR3, hRP3, hOR.2.2, hRP.2.2⟩

end ScenarioMonotonicity

/-! ### Joint Two-Subperiod Rolling-Horizon Witness -/

section TwoSubperiodRollingWitness

/-- Two-unit unit-delay complete weighted digraph (`ℓ_{01} = ℓ_{10} = 1`) for the two-subperiod
rolling-horizon witness. -/
noncomputable def rollingGraph : WeightedDigraph (Fin 2) :=
  completeWeightedDigraph (Fin 2) (fun _ _ ↦ 1) (fun _ _ _ ↦ zero_le_one)

private lemma rollingGraph_reachable (i j : Fin 2) : rollingGraph.Reachable i j :=
  completeWeightedDigraph_reachable _ _ i j

private lemma rollingGraph_outReachable (i : Fin 2) : rollingGraph.outReachable i = Finset.univ :=
  completeWeightedDigraph_outReachable _ _ i

private lemma rollingGraph_inReachable (i : Fin 2) : rollingGraph.inReachable i = Finset.univ :=
  completeWeightedDigraph_inReachable _ _ i

private lemma rollingGraph_spl (i j : Fin 2) :
    rollingGraph.shortestPathLength i j = if i = j then 0 else 1 :=
  completeWeightedDigraph_const_shortestPathLength zero_le_one i j

/-- Concrete two-hospital `4`-period supply network (`q = 4`, `initStock = (10, 0)`, extra stock
`1` at `t = 1, 4`, Spanish sharing parameters `γ = 0.8`, `g = 20`, `Q = 1`, `storageCap = ⊤`). -/
noncomputable def rollingNet : SupplyNetwork (Fin 2) (Fin 1) where
  toWeightedDigraph := rollingGraph
  groupNodes _ := Finset.univ
  initStock i := if i = 0 then 10 else 0
  initStock_nonneg i := by fin_cases i <;> norm_num
  extraStock _ t := if t = 1 ∨ t = 4 then 1 else 0
  maxLoads _ := (1 : ℝ)
  shareProp _ := 0.8
  shareProp_nonneg _ := by norm_num
  shareProp_le_one _ := by norm_num
  maxDeliveryQty _ := 20
  maxDeliveryQty_nonneg _ := by norm_num
  storageCap _ := ⊤

@[simp]
theorem rollingNet_groupNodes (k : Fin 1) : rollingNet.groupNodes k = Finset.univ := rfl

@[simp]
theorem rollingNet_initStock (i : Fin 2) :
    rollingNet.initStock i = if i = 0 then 10 else 0 := rfl

@[simp]
theorem rollingNet_extraStock (k : Fin 1) (t : ℕ) :
    rollingNet.extraStock k t = if t = 1 ∨ t = 4 then 1 else 0 := rfl

@[simp]
theorem rollingNet_maxLoads (i : Fin 2) : rollingNet.maxLoads i = (1 : ℝ) := rfl

@[simp]
theorem rollingNet_shareProp (i : Fin 2) : rollingNet.shareProp i = 0.8 := rfl

@[simp]
theorem rollingNet_maxDeliveryQty (i : Fin 2) : rollingNet.maxDeliveryQty i = 20 := rfl

@[simp]
theorem rollingNet_storageCap (i : Fin 2) : rollingNet.storageCap i = ⊤ := rfl

private lemma rollingNet_reachable (i j : Fin 2) : rollingNet.Reachable i j :=
  rollingGraph_reachable i j

private lemma rollingNet_outReachable (i : Fin 2) : rollingNet.outReachable i = Finset.univ :=
  rollingGraph_outReachable i

private lemma rollingNet_inReachable (i : Fin 2) : rollingNet.inReachable i = Finset.univ :=
  rollingGraph_inReachable i

private lemma rollingNet_spl (i j : Fin 2) :
    rollingNet.shortestPathLength i j = if i = j then 0 else 1 :=
  rollingGraph_spl i j

/-- Baseline Real-scenario demands for the `4`-period rolling-horizon witness (`d₀ = 2`,
`d₁ = 0, 4, 4, 5`). -/
def rollingRealDemand (i : Fin 2) (t : ℕ) : ℝ :=
  if i = 0 then 2 else if t = 1 then 0 else if t = 4 then 5 else 4

/-- Definitional formula for `rollingRealDemand`. -/
lemma rollingRealDemand_def (i : Fin 2) (t : ℕ) :
    rollingRealDemand i t = if i = 0 then 2 else if t = 1 then 0 else if t = 4 then 5 else 4 :=
  rfl

private lemma rollingRealDemand_nonneg (i : Fin 2) (t : ℕ) : 0 ≤ rollingRealDemand i t := by
  dsimp [rollingRealDemand]
  split_ifs <;> norm_num

/-- Three-scenario demand distribution (`0`: Real `prob 1/2`, `1`: Pessimistic `+0.5` `prob 1/4`,
`2`: Optimistic `-0.5` `prob 1/4`) over `Fin 2 × Fin 3`. -/
noncomputable def rollingScenario : ScenarioDistribution (Fin 2) (Fin 3) where
  demand i t ω :=
    if ω = 0 then rollingRealDemand i t
    else if ω = 1 then pessimisticDemand (fun _ ↦ 0.5) rollingRealDemand i t
    else optimisticDemand (fun _ ↦ 0.5) rollingRealDemand i t
  demand_nonneg i t ω := by
    fin_cases ω <;> dsimp
    · exact rollingRealDemand_nonneg i t
    · exact pessimisticDemand_nonneg (by norm_num) (rollingRealDemand_nonneg i t)
    · exact optimisticDemand_nonneg (by norm_num) (rollingRealDemand_nonneg i t)
  prob ω := if ω = 0 then (1 / 2 : ℝ) else (1 / 4 : ℝ)
  prob_nonneg ω := by fin_cases ω <;> norm_num
  sum_prob := by rw [Fin.sum_univ_three]; norm_num

@[simp]
theorem rollingScenario_demand (i : Fin 2) (t : ℕ) (ω : Fin 3) :
    rollingScenario.demand i t ω =
      if ω = 0 then rollingRealDemand i t
      else if ω = 1 then pessimisticDemand (fun _ ↦ 0.5) rollingRealDemand i t
      else optimisticDemand (fun _ ↦ 0.5) rollingRealDemand i t := rfl

@[simp]
theorem rollingScenario_prob (ω : Fin 3) :
    rollingScenario.prob ω = if ω = 0 then (1 / 2 : ℝ) else (1 / 4 : ℝ) := rfl

/-- Two-subperiod horizon breakpoints `1 < 3 < 4` (`T₁ = {1, 2}`, `T₁⁺ = {1, 2, 3}`, `T₂ = {3, 4}`,
`T₂⁺ = {3, 4}`). -/
def rollingBreaks (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = 1 then 3 else 4

/-- Definitional formula for `rollingBreaks`. -/
lemma rollingBreaks_def (k : ℕ) :
    rollingBreaks k = if k = 0 then 1 else if k = 1 then 3 else 4 := rfl

/-- Optimal subperiod plans for `k = 0` (`share 1 0 1 = 1`, `ship 0 1 1 = 5`) and `k = 1`
(`share 1 0 4 = 1`, `ship 0 1 3 = 1`). -/
def rollingSubPlan (k : ℕ) : AllocationPlan (Fin 2) (Fin 1) :=
  if k = 0 then
    { share := fun i _ t ↦ if i = 1 ∧ t = 1 then 1 else 0
      ship := fun i j t ↦ if i = 0 ∧ j = 1 ∧ t = 1 then 5 else 0
      load := fun i j t ↦ if i = 0 ∧ j = 1 ∧ t = 1 then 1 else 0 }
  else
    { share := fun i _ t ↦ if i = 1 ∧ t = 4 then 1 else 0
      ship := fun i j t ↦ if i = 0 ∧ j = 1 ∧ t = 3 then 1 else 0
      load := fun i j t ↦ if i = 0 ∧ j = 1 ∧ t = 3 then 1 else 0 }

private lemma rollingSubPlan_zero_share (i : Fin 2) (k : Fin 1) (t : ℕ) :
    (rollingSubPlan 0).share i k t = if i = 1 ∧ t = 1 then 1 else 0 := rfl

private lemma rollingSubPlan_zero_ship (i j : Fin 2) (t : ℕ) :
    (rollingSubPlan 0).ship i j t = if i = 0 ∧ j = 1 ∧ t = 1 then 5 else 0 := rfl

private lemma rollingSubPlan_zero_load (i j : Fin 2) (t : ℕ) :
    (rollingSubPlan 0).load i j t = if i = 0 ∧ j = 1 ∧ t = 1 then 1 else 0 := rfl

private lemma rollingSubPlan_one_share (i : Fin 2) (k : Fin 1) (t : ℕ) :
    (rollingSubPlan 1).share i k t = if i = 1 ∧ t = 4 then 1 else 0 := rfl

private lemma rollingSubPlan_one_ship (i j : Fin 2) (t : ℕ) :
    (rollingSubPlan 1).ship i j t = if i = 0 ∧ j = 1 ∧ t = 3 then 1 else 0 := rfl

private lemma rollingSubPlan_one_load (i j : Fin 2) (t : ℕ) :
    (rollingSubPlan 1).load i j t = if i = 0 ∧ j = 1 ∧ t = 3 then 1 else 0 := rfl

/-- Glued rolling-horizon plan assembled from `rollingBreaks` and `rollingSubPlan`. -/
def rollingGluedPlan : AllocationPlan (Fin 2) (Fin 1) :=
  gluePlans rollingBreaks 2 rollingSubPlan

private lemma rollingBreaks_valid : IsHorizonBreaks 4 2 rollingBreaks :=
  ⟨by decide, rfl, fun k hk ↦ by interval_cases k <;> decide, rfl⟩

private lemma rollingNet_delay_le_one (j i : Fin 2) (_ : rollingNet.Reachable j i) :
    rollingNet.shortestPathLength j i ≤ 1 := by
  rw [rollingNet_spl]; split_ifs <;> norm_num

private lemma rollingSub0_cumStock (i : Fin 2) (t : ℕ) (ht1 : 1 ≤ t) :
    cumStock rollingNet 1 (rollingSubPlan 0) i t = if i = 0 then 10 else 1 := by
  rw [cumStock_def]
  have hfil : @Finset.filter (Fin 1) (fun l ↦ i ∈ rollingNet.groupNodes l)
      (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ := by
    ext l; simp
  rw [hfil, Fin.sum_univ_one]
  fin_cases i
  · simp [rollingSubPlan_zero_share]
  · have hsum : (∑ t' ∈ Finset.Icc 1 t, ((rollingSubPlan 0).share 1 0 t' : ℝ)) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [rollingSubPlan_zero_share]
      · intro b _ hb; simp [rollingSubPlan_zero_share, hb]
      · intro h1; exact False.elim (h1 (Finset.mem_Icc.mpr ⟨le_rfl, ht1⟩))
    simp [hsum]

private lemma rollingSub0_cumDelivered (i : Fin 2) (t : ℕ) (ht1 : 1 ≤ t) :
    cumDelivered rollingNet 1 (rollingSubPlan 0) i t = if i = 0 then 5 else 0 := by
  rw [cumDelivered_def, rollingNet_outReachable, Fin.sum_univ_two]
  fin_cases i
  · have h0 : (∑ t' ∈ Finset.Icc 1 t, ((rollingSubPlan 0).ship 0 0 t' : ℝ)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [rollingSubPlan_zero_ship]
    have h1 : (∑ t' ∈ Finset.Icc 1 t, ((rollingSubPlan 0).ship 0 1 t' : ℝ)) = 5 := by
      rw [Finset.sum_eq_single 1]
      · simp [rollingSubPlan_zero_ship]
      · intro b _ hb; simp [rollingSubPlan_zero_ship, hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_Icc.mpr ⟨le_rfl, ht1⟩))
    simp [h0, h1]
  · simp [rollingSubPlan_zero_ship]

private lemma rollingSub0_received (i : Fin 2) (t : ℕ) (ht2 : 2 ≤ t) :
    cumReceived rollingNet 1 (rollingSubPlan 0) i t = if i = 0 then 0 else 5 := by
  rw [cumReceived_def, rollingNet_inReachable, Fin.sum_univ_two]
  by_cases hi0 : i = 0
  · subst hi0
    simp [rollingSubPlan_zero_ship]
  · have hi1 : i = 1 := by omega
    subst hi1
    have h11 : (∑ t' ∈ @Finset.filter ℕ
        (fun t' ↦ (t' : ℝ) + rollingNet.shortestPathLength 1 1 ≤ (t : ℝ))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 t),
        ((rollingSubPlan 0).ship 1 1 t' : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_; simp [rollingSubPlan_zero_ship]
    have h01 : (∑ t' ∈ @Finset.filter ℕ
        (fun t' ↦ (t' : ℝ) + rollingNet.shortestPathLength 0 1 ≤ (t : ℝ))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 t),
        ((rollingSubPlan 0).ship 0 1 t' : ℝ)) = 5 := by
      rw [Finset.sum_eq_single 1]
      · simp [rollingSubPlan_zero_ship]
      · intro b _ hb; simp [rollingSubPlan_zero_ship, hb]
      · intro hmem
        exfalso
        refine hmem ((@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr ?_)
        refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
        rw [rollingNet_spl, ite_eq_right_iff.mpr (by decide)]
        have ht2r : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht2
        simp only [Nat.cast_one] at *
        linarith
    rw [h01, h11, add_zero]
    rfl

private lemma rolling_markov_one (i : Fin 2) :
    markovInitStock rollingNet rollingBreaks rollingSubPlan 1 i = if i = 0 then 5 else 6 := by
  rw [markovInitStock_succ, markovInitStock_zero, show rollingBreaks 0 = 1 from rfl,
    show rollingBreaks 1 = 3 from rfl, show (3 - 1 : ℕ) = 2 from rfl,
    rollingSub0_cumStock i 2 (by decide), rollingSub0_cumDelivered i 2 (by decide),
    ← receivedFromInterval_eq_cumReceived_restrict rollingNet (a := 1) (b := 2) (by decide)
      (rollingSubPlan 0) i]
  have h1 : (rollingSubPlan 0).restrict rollingNet 1 2 = rollingSubPlan 0 := by
    ext j k t
    · by_cases ht : t ∈ Finset.Icc 1 2
      · rw [AllocationPlan.restrict_share_of_mem
          (by rw [rollingNet_groupNodes]; exact Finset.mem_univ _) ht]
      · rw [AllocationPlan.restrict_share_of_not_mem fun h ↦ ht h.2, rollingSubPlan_zero_share]
        symm
        rw [ite_eq_right_iff]
        rintro ⟨_, rfl⟩
        exact False.elim (ht (by decide))
    · by_cases ht : t ∈ Finset.Icc 1 2
      · rw [AllocationPlan.restrict_ship_of_mem (rollingNet_reachable j k) ht]
      · rw [AllocationPlan.restrict_ship_of_not_mem fun h ↦ ht h.2, rollingSubPlan_zero_ship]
        symm
        rw [ite_eq_right_iff]
        rintro ⟨_, _, rfl⟩
        exact False.elim (ht (by decide))
    · by_cases ht : t ∈ Finset.Icc 1 2
      · rw [AllocationPlan.restrict_load_of_mem (rollingNet_reachable j k) ht]
      · rw [AllocationPlan.restrict_load_of_not_mem fun h ↦ ht h.2, rollingSubPlan_zero_load]
        symm
        rw [ite_eq_right_iff]
        rintro ⟨_, _, rfl⟩
        exact False.elim (ht (by decide))
  rw [h1, rollingSub0_received i 3 (by decide)]
  fin_cases i <;> simp <;> norm_num

private lemma rolling_markov_nonneg (k : ℕ) (hk : k ≤ 2) (i : Fin 2) :
    0 ≤ markovInitStock rollingNet rollingBreaks rollingSubPlan k i := by
  interval_cases k
  · rw [markovInitStock_zero]; exact rollingNet.initStock_nonneg i
  · rw [rolling_markov_one i]; split_ifs <;> norm_num
  · rw [markovInitStock_succ, rolling_markov_one i, rollingNet_initStock]
    by_cases hi0 : i = 0
    · subst hi0
      have hS : cumStock rollingNet (rollingBreaks 1) (rollingSubPlan 1) 0
          (rollingBreaks 2 - 1) = 10 := by
        rw [cumStock_def, rollingNet_initStock]
        simp [rollingBreaks_def, rollingSubPlan_one_share]
      have hR : receivedFromInterval rollingNet (rollingBreaks 1) (rollingBreaks 2 - 1)
          (rollingSubPlan 1) 0 (rollingBreaks 2) = 0 := by
        rw [receivedFromInterval_def]
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t' _ ↦ ?_
        simp [rollingSubPlan_one_ship]
      have hD : cumDelivered rollingNet (rollingBreaks 1) (rollingSubPlan 1) 0
          (rollingBreaks 2 - 1) = 1 := by
        rw [cumDelivered_def, rollingNet_outReachable, Fin.sum_univ_two,
          show rollingBreaks 1 = 3 from rfl, show rollingBreaks 2 - 1 = 3 from rfl,
          Finset.Icc_self, Finset.sum_singleton]
        simp [rollingSubPlan_one_ship]
      rw [hS, hR, hD]; norm_num
    · have hi1 : i = 1 := by omega
      subst hi1
      have hS_nn : 0 ≤ cumStock rollingNet (rollingBreaks 1) (rollingSubPlan 1) 1
          (rollingBreaks 2 - 1) :=
        cumStock_nonneg rollingNet (rollingBreaks 1) (rollingSubPlan 1) 1 _
      have hR_nn : 0 ≤ receivedFromInterval rollingNet (rollingBreaks 1) (rollingBreaks 2 - 1)
          (rollingSubPlan 1) 1 (rollingBreaks 2) :=
        receivedFromInterval_nonneg rollingNet _ _ (rollingSubPlan 1) 1 _
      have hD : cumDelivered rollingNet (rollingBreaks 1) (rollingSubPlan 1) 1
          (rollingBreaks 2 - 1) = 0 := by
        rw [cumDelivered_def]
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t' _ ↦ ?_
        simp [rollingSubPlan_one_ship]
      rw [hD]; norm_num; linarith

private lemma rollingSub0_feasible :
    IsFeasiblePlan rollingNet rollingScenario.demand Finset.univ 1 3 (rollingSubPlan 0) := by
  rw [isFeasiblePlan_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ i _ _ ↦ by rw [rollingNet_storageCap]; exact le_top⟩
  · intro i j _ t _; dsimp [rollingSubPlan]; split_ifs <;> decide
  · intro ω _ i t ht
    rw [rollingNet_outReachable, Fin.sum_univ_two]
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    by_cases h01 : i = 0 ∧ t = 1
    · rcases h01 with ⟨rfl, rfl⟩
      rw [excess_def, preDemandStock_def, prevDelivered_start rollingNet le_rfl,
        rollingSub0_cumStock 0 1 le_rfl]
      have hR : cumReceived rollingNet 1 (rollingSubPlan 0) 0 1 = 0 := by
        rw [cumReceived_def]
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t' _ ↦ ?_
        simp [rollingSubPlan_zero_ship]
      rw [hR]
      fin_cases ω <;>
        simp [rollingSubPlan_zero_ship, rollingRealDemand_def,
          pessimisticDemand_def, optimisticDemand_def] <;> norm_num
    · exact le_trans (by simp [rollingSubPlan_zero_ship, h01])
        (mul_nonneg (rollingNet.shareProp_nonneg i) (excess_nonneg ..))
  · intro i j _ t _; dsimp [rollingNet, rollingSubPlan]; split_ifs <;> norm_num
  · intro i t _; rw [rollingNet_outReachable, Fin.sum_univ_two]
    change ((_ : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ); rw [WithTop.coe_le_coe]
    fin_cases i <;> by_cases ht1 : t = 1 <;> simp [rollingSubPlan_zero_load, ht1]
  · intro k t ht; change ∑ i ∈ Finset.univ, _ = _; rw [Fin.sum_univ_two]
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht3⟩
    interval_cases t <;> simp [rollingSubPlan_zero_share]
  · intro i j k _ _ t _
    by_cases ht1 : t = 1 <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [rollingSubPlan_zero_load, ht1]

private lemma rollingScenario_demand_le (i : Fin 2) (t : ℕ) (ω : Fin 3) :
    rollingScenario.demand i t ω ≤ 1.5 * rollingRealDemand i t := by
  have hd := rollingRealDemand_nonneg i t
  fin_cases ω <;> simp [pessimisticDemand_def, optimisticDemand_def] <;> nlinarith

private lemma rollingSub0_objPhi4_zero :
    objPhi4 rollingNet rollingScenario 1 3 (rollingSubPlan 0) = 0 := by
  rw [objPhi4_def]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun i _ ↦ ?_))
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [posNonCoveredDemand_def, max_eq_left]
  rcases Finset.mem_Icc.mp ht with ⟨ht1, ht3⟩
  rw [nonCoveredDemand_def, rollingSub0_cumStock i t ht1, rollingSub0_cumDelivered i t ht1]
  have hd := rollingScenario_demand_le i t ω
  by_cases hi0 : i = 0
  · subst hi0
    have hR := cumReceived_nonneg rollingNet 1 (rollingSubPlan 0) 0 t
    have hr : rollingRealDemand 0 t = 2 := rfl
    rw [hr] at hd
    simp only [↓reduceIte]
    linarith
  · have hi1 : i = 1 := by omega
    subst hi1
    simp only [show (1 : Fin 2) ≠ 0 from by decide, ↓reduceIte]
    interval_cases t
    · have hR := cumReceived_nonneg rollingNet 1 (rollingSubPlan 0) 1 1
      have hr : rollingRealDemand 1 1 = 0 := rfl
      rw [hr] at hd
      linarith
    · have hR : cumReceived rollingNet 1 (rollingSubPlan 0) 1 2 = 5 := by
        rw [rollingSub0_received 1 2 (by decide)]; rfl
      have hr : rollingRealDemand 1 2 = 4 := rfl
      rw [hr] at hd
      linarith
    · have hR : cumReceived rollingNet 1 (rollingSubPlan 0) 1 3 = 5 := by
        rw [rollingSub0_received 1 3 (by decide)]; rfl
      have hr : rollingRealDemand 1 3 = 4 := rfl
      rw [hr] at hd
      linarith

private lemma rollingSub1_feasible
    (hs0 : ∀ i : Fin 2, 0 ≤ markovInitStock rollingNet rollingBreaks rollingSubPlan 1 i) :
    IsFeasiblePlan (rollingNet.withInitStock _ hs0) rollingScenario.demand Finset.univ 3 4
      (rollingSubPlan 1) := by
  let net1 := rollingNet.withInitStock _ hs0
  rw [isFeasiblePlan_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ _ i _ _ ↦ by
    rw [SupplyNetwork.withInitStock_storageCap, rollingNet_storageCap]; exact le_top⟩
  · intro i j _ t _; dsimp [rollingSubPlan]; split_ifs <;> decide
  · intro ω _ i t ht
    change (∑ j ∈ rollingNet.outReachable i, ((rollingSubPlan 1).ship i j t : ℝ)) ≤
      0.8 * excess net1 rollingScenario.demand 3 (rollingSubPlan 1) i t ω
    rw [rollingNet_outReachable, Fin.sum_univ_two]
    by_cases h03 : i = 0 ∧ t = 3
    · rcases h03 with ⟨rfl, rfl⟩
      have hS : cumStock net1 3 (rollingSubPlan 1) 0 3 = 5 := by
        rw [cumStock_withInitStock, cumStock_def, rolling_markov_one]
        simp [rollingSubPlan_one_share]
      have hR : cumReceived net1 3 (rollingSubPlan 1) 0 3 = 0 := by
        rw [cumReceived_withInitStock, cumReceived_def]
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t' _ ↦ ?_
        simp [rollingSubPlan_one_ship]
      rw [excess_def, preDemandStock_def, prevDelivered_start net1 (by decide), hS, hR]
      fin_cases ω <;>
        simp [rollingSubPlan_one_ship, rollingRealDemand_def,
          pessimisticDemand_def, optimisticDemand_def] <;> norm_num
    · exact le_trans (by simp [rollingSubPlan_one_ship, h03])
        (mul_nonneg (by norm_num) (excess_nonneg ..))
  · intro i j _ t _; change _ ∧ (_ : ℝ) ≤ 20 * _; dsimp [rollingSubPlan]; split_ifs <;> norm_num
  · intro i t _; rw [show net1.outReachable i = Finset.univ from rollingNet_outReachable i,
      Fin.sum_univ_two]
    change ((_ : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ); rw [WithTop.coe_le_coe]
    fin_cases i <;> by_cases ht3 : t = 3 <;> simp [rollingSubPlan_one_load, ht3]
  · intro k t ht; change ∑ i ∈ Finset.univ, _ = _; rw [Fin.sum_univ_two]
    rcases Finset.mem_Icc.mp ht with ⟨ht3, ht4⟩
    interval_cases t <;> simp [rollingSubPlan_one_share]
  · intro i j k _ _ t _
    by_cases ht3 : t = 3 <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [rollingSubPlan_one_load, ht3]

private lemma rollingSub1_objPhi4_zero
    (hs0 : ∀ i : Fin 2, 0 ≤ markovInitStock rollingNet rollingBreaks rollingSubPlan 1 i) :
    objPhi4 (rollingNet.withInitStock _ hs0) rollingScenario 3 4 (rollingSubPlan 1) = 0 := by
  let net1 := rollingNet.withInitStock _ hs0
  change objPhi4 net1 rollingScenario 3 4 (rollingSubPlan 1) = 0
  rw [objPhi4_def]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun i _ ↦ ?_))
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [posNonCoveredDemand_def, max_eq_left]
  rw [nonCoveredDemand_def]
  rcases Finset.mem_Icc.mp ht with ⟨ht3, ht4⟩
  have hd := rollingScenario_demand_le i t ω
  have hS : cumStock net1 3 (rollingSubPlan 1) i t =
      if i = 0 then 5 else if t = 3 then 6 else 7 := by
    rw [cumStock_withInitStock, cumStock_def, rolling_markov_one]
    have hfil : @Finset.filter (Fin 1) (fun l ↦ i ∈ rollingNet.groupNodes l)
        (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ := by
      ext l; simp
    rw [hfil, Fin.sum_univ_one]
    by_cases hi0 : i = 0
    · subst hi0; simp [rollingSubPlan_one_share]
    · have hi1 : i = 1 := by omega
      subst hi1
      interval_cases t <;>
        simp [rollingSubPlan_one_share, show Finset.Icc 3 4 = {3, 4} by decide]
      norm_num
  have hD : cumDelivered net1 3 (rollingSubPlan 1) i t = if i = 0 then 1 else 0 := by
    rw [cumDelivered_withInitStock, cumDelivered_def, rollingNet_outReachable, Fin.sum_univ_two]
    by_cases hi0 : i = 0
    · subst hi0
      interval_cases t <;>
        simp [rollingSubPlan_one_ship, show Finset.Icc 3 4 = {3, 4} by decide]
    · have hi1 : i = 1 := by omega
      subst hi1
      interval_cases t <;>
        simp [rollingSubPlan_one_ship, show Finset.Icc 3 4 = {3, 4} by decide]
  rw [hS, hD]
  by_cases hi0 : i = 0
  · subst hi0
    have hR := cumReceived_nonneg net1 3 (rollingSubPlan 1) 0 t
    have hr : rollingRealDemand 0 t = 2 := rfl
    rw [hr] at hd
    simp only [↓reduceIte]
    linarith
  · have hi1 : i = 1 := by omega
    subst hi1
    simp only [show (1 : Fin 2) ≠ 0 from by decide, ↓reduceIte]
    interval_cases t
    · have hR := cumReceived_nonneg net1 3 (rollingSubPlan 1) 1 3
      have hr : rollingRealDemand 1 3 = 4 := rfl
      rw [hr] at hd
      simp only [↓reduceIte]
      linarith
    · have hR : 1 ≤ cumReceived net1 3 (rollingSubPlan 1) 1 4 := by
        rw [cumReceived_withInitStock, cumReceived_def, rollingNet_inReachable, Fin.sum_univ_two]
        have h01 : (∑ t' ∈ @Finset.filter ℕ
            (fun t' ↦ (t' : ℝ) + rollingNet.shortestPathLength 0 1 ≤ ((4 : ℕ) : ℝ))
            (fun _ ↦ Classical.propDecidable _) (Finset.Icc 3 4),
            ((rollingSubPlan 1).ship 0 1 t' : ℝ)) = 1 := by
          rw [Finset.sum_eq_single 3]
          · simp [rollingSubPlan_one_ship]
          · intro b hb hb3
            have hmem := (Finset.mem_Icc.mp
              ((@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hb).1)
            have hb4 : b = 4 := by omega
            simp [rollingSubPlan_one_ship, hb4]
          · intro hmem
            exfalso
            refine hmem ((@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mpr ?_)
            refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩, ?_⟩
            rw [rollingNet_spl, ite_eq_right_iff.mpr (by decide)]; norm_num
        have h11 : 0 ≤ ∑ t' ∈ @Finset.filter ℕ
            (fun t' ↦ (t' : ℝ) + rollingNet.shortestPathLength 1 1 ≤ ((4 : ℕ) : ℝ))
            (fun _ ↦ Classical.propDecidable _) (Finset.Icc 3 4),
            ((rollingSubPlan 1).ship 1 1 t' : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        linarith
      have hr : rollingRealDemand 1 4 = 5 := rfl
      rw [hr] at hd
      simp only [show (4 : ℕ) ≠ 3 from by decide, ↓reduceIte]
      linarith

private lemma rollingNoRedist_objPhi4_ge {nr : AllocationPlan (Fin 2) (Fin 1)}
    (hnr : nr.IsNoRedistribution) (hfeas : IsGloballyFeasible rollingNet rollingScenario 4 nr) :
    3 / 2 ≤ objPhi4 rollingNet rollingScenario 1 4 nr := by
  have hS12 : cumStock rollingNet 1 nr 1 2 ≤ 1 := by
    rw [cumStock_def]
    have hfil : @Finset.filter (Fin 1) (fun l ↦ (1 : Fin 2) ∈ rollingNet.groupNodes l)
        (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ := by
      ext l; simp
    rw [hfil, Fin.sum_univ_one, rollingNet_initStock, ite_eq_right_iff.mpr (by decide), zero_add,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hc1 := hfeas.c4 0 1 (by decide)
    have hc2 := hfeas.c4 0 2 (by decide)
    change ∑ i : Fin 2, nr.share i 0 1 = 1 at hc1
    change ∑ i : Fin 2, nr.share i 0 2 = 0 at hc2
    rw [Fin.sum_univ_two] at hc1 hc2
    exact_mod_cast (by omega : nr.share 1 0 1 + nr.share 1 0 2 ≤ 1)
  have hD := cumDelivered_eq_zero_of_isNoRedistribution rollingNet 1 hnr 1 2
  have hR := cumReceived_eq_zero_of_isNoRedistribution rollingNet 1 hnr 1 2
  have hpos : 3 ≤ posNonCoveredDemand rollingNet rollingScenario.demand 1 nr 1 2 0 := by
    rw [posNonCoveredDemand_def]
    refine le_max_of_le_right ?_
    rw [nonCoveredDemand_def, hD, hR]
    have hd : rollingScenario.demand 1 2 0 = 4 := by simp [rollingRealDemand_def]
    linarith
  have hexp : 3 / 2 ≤ expectedPosNCD rollingNet rollingScenario 1 nr 1 2 := by
    rw [expectedPosNCD_def, Fin.sum_univ_three]
    have hp0 : rollingScenario.prob 0 = 1 / 2 := by rw [rollingScenario_prob]; simp
    have h1 := mul_nonneg (rollingScenario.prob_nonneg 1)
      (posNonCoveredDemand_nonneg rollingNet rollingScenario.demand 1 nr 1 2 1)
    have h2 := mul_nonneg (rollingScenario.prob_nonneg 2)
      (posNonCoveredDemand_nonneg rollingNet rollingScenario.demand 1 nr 1 2 2)
    rw [hp0]
    linarith
  exact hexp.trans ((expectedPosNCD_le_unitExpectedNCD rollingNet rollingScenario 1 4 nr 1
    (by decide)).trans (by
      rw [objPhi4_eq_sum_unitExpectedNCD, Fin.sum_univ_two]
      linarith [unitExpectedNCD_nonneg rollingNet rollingScenario 1 4 nr 0]))

private lemma rollingSub_feasible_least_spec
    (hs0 : ∀ k ≤ 2, ∀ i : Fin 2, 0 ≤ markovInitStock rollingNet rollingBreaks rollingSubPlan k i) :
    (∀ (k : ℕ) (hk : k < 2),
      IsFeasiblePlan (rollingNet.withInitStock _ (hs0 k hk.le)) rollingScenario.demand
        Finset.univ (rollingBreaks k) (lookaheadEnd rollingBreaks 2 k) (rollingSubPlan k) ∧
      IsLeast {y : ℝ | ∃ p, IsFeasiblePlan (rollingNet.withInitStock _ (hs0 k hk.le))
          rollingScenario.demand Finset.univ (rollingBreaks k)
          (lookaheadEnd rollingBreaks 2 k) p ∧
        objPhi4 (rollingNet.withInitStock _ (hs0 k hk.le)) rollingScenario
          (rollingBreaks k) (lookaheadEnd rollingBreaks 2 k) p = y} 0) ∧
      objPhi4 rollingNet rollingScenario 1 4 rollingGluedPlan =
        ∑ k : Fin 2, objPhi4 (rollingNet.withInitStock _ (hs0 k.1 k.2.le)) rollingScenario
          (rollingBreaks k.1) (subEnd rollingBreaks 2 k.1) (rollingSubPlan k.1) ∧
      objPhi4 rollingNet rollingScenario 1 4 rollingGluedPlan = 0 := by
  have hsub : ∀ (k : ℕ) (hk : k < 2),
      IsFeasiblePlan (rollingNet.withInitStock _ (hs0 k hk.le)) rollingScenario.demand Finset.univ
        (rollingBreaks k) (lookaheadEnd rollingBreaks 2 k) (rollingSubPlan k) := by
    intro k hk
    interval_cases k
    · have hnet : rollingNet.withInitStock _ (hs0 0 (by decide)) = rollingNet := by
        ext i <;> rfl
      rw [hnet, lookaheadEnd_eq_breaks_succ hk, show rollingBreaks 0 = 1 from rfl,
        show rollingBreaks 1 = 3 from rfl]
      exact rollingSub0_feasible
    · rw [lookaheadEnd_eq_breaks_succ hk, show rollingBreaks 1 = 3 from rfl,
        show rollingBreaks 2 = 4 from rfl]
      exact rollingSub1_feasible (hs0 1 (by decide))
  have hsub_least : ∀ (k : ℕ) (hk : k < 2),
      IsLeast {y : ℝ | ∃ p, IsFeasiblePlan (rollingNet.withInitStock _ (hs0 k hk.le))
          rollingScenario.demand Finset.univ (rollingBreaks k) (lookaheadEnd rollingBreaks 2 k) p ∧
        objPhi4 (rollingNet.withInitStock _ (hs0 k hk.le)) rollingScenario
          (rollingBreaks k) (lookaheadEnd rollingBreaks 2 k) p = y} 0 := by
    intro k hk
    have hval : objPhi4 (rollingNet.withInitStock _ (hs0 k hk.le)) rollingScenario
        (rollingBreaks k) (lookaheadEnd rollingBreaks 2 k) (rollingSubPlan k) = 0 := by
      interval_cases k
      · have hnet : rollingNet.withInitStock _ (hs0 0 (by decide)) = rollingNet := by
          ext i <;> rfl
        rw [hnet, lookaheadEnd_eq_breaks_succ hk, show rollingBreaks 0 = 1 from rfl,
          show rollingBreaks 1 = 3 from rfl]
        exact rollingSub0_objPhi4_zero
      · rw [lookaheadEnd_eq_breaks_succ hk, show rollingBreaks 1 = 3 from rfl,
          show rollingBreaks 2 = 4 from rfl]
        exact rollingSub1_objPhi4_zero (hs0 1 (by decide))
    refine ⟨⟨rollingSubPlan k, hsub k hk, hval⟩, ?_⟩
    rintro y ⟨p, _, rfl⟩
    exact objPhi4_nonneg _ _ _ _ _
  have hdec4 : objPhi4 rollingNet rollingScenario 1 4 rollingGluedPlan =
      ∑ k : Fin 2, objPhi4 (rollingNet.withInitStock _ (hs0 k.1 k.2.le)) rollingScenario
        (rollingBreaks k.1) (subEnd rollingBreaks 2 k.1) (rollingSubPlan k.1) :=
    objPhi4_gluePlans_eq_sum_of_delay_le_one rollingBreaks_valid rollingNet
      rollingScenario rollingSubPlan rollingNet_delay_le_one (fun k hk ↦ hs0 k hk.le)
  have hphi4_eq : objPhi4 rollingNet rollingScenario 1 4 rollingGluedPlan = 0 := by
    rw [hdec4, Fin.sum_univ_two]
    have hsub0 : objPhi4 (rollingNet.withInitStock _ (hs0 0 (by decide))) rollingScenario
        (rollingBreaks 0) (subEnd rollingBreaks 2 0) (rollingSubPlan 0) = 0 := by
      have hnet : rollingNet.withInitStock _ (hs0 0 (by decide)) = rollingNet := by
        ext i <;> rfl
      rw [hnet, subEnd_of_lt (by decide), show rollingBreaks 0 = 1 from rfl,
        show rollingBreaks 1 - 1 = 2 from rfl]
      exact le_antisymm
        (by
          rw [← rollingSub0_objPhi4_zero, objPhi4_def, objPhi4_def]
          refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by decide))
              fun _ _ _ ↦ posNonCoveredDemand_nonneg ..) (rollingScenario.prob_nonneg ω))
        (objPhi4_nonneg ..)
    have hsub1 : objPhi4 (rollingNet.withInitStock _ (hs0 1 (by decide))) rollingScenario
        (rollingBreaks 1) (subEnd rollingBreaks 2 1) (rollingSubPlan 1) = 0 := by
      rw [subEnd_last (by decide), show rollingBreaks 1 = 3 from rfl,
        show rollingBreaks 2 = 4 from rfl]
      exact rollingSub1_objPhi4_zero (hs0 1 (by decide))
    simp only [Fin.val_zero, Fin.val_one]
    rw [hsub0, hsub1, add_zero]
  exact ⟨fun k hk ↦ ⟨hsub k hk, hsub_least k hk⟩, hdec4, hphi4_eq⟩

private lemma rollingGlued_regret_opt_spec
    (hglob : IsGloballyFeasible rollingNet rollingScenario 4 rollingGluedPlan)
    (hphi4_eq : objPhi4 rollingNet rollingScenario 1 4 rollingGluedPlan = 0) :
    maxRegret rollingNet rollingScenario 1 4 (objPhi4 rollingNet) rollingGluedPlan = 0 ∧
      sInf {y : ℝ | ∃ p, IsGloballyFeasible rollingNet rollingScenario 4 p ∧
        objPhi4 rollingNet rollingScenario 1 4 p = y} = 0 ∧
      sInf {α : ℝ | ∃ p, IsRegretEpigraphFeasible rollingNet rollingScenario 1 4
        (objPhi4 rollingNet) α p} = 0 := by
  have hregret : maxRegret rollingNet rollingScenario 1 4 (objPhi4 rollingNet) rollingGluedPlan =
      0 := by
    refine le_antisymm ?_ (maxRegret_nonneg_of_feasible rollingNet rollingScenario 1 4
      (objPhi4 rollingNet) (fun s p ↦ objPhi4_restrict rollingNet s 1 4 p) hglob)
    rw [maxRegret_def]
    refine finsetMax_le le_rfl fun ω _ ↦ ?_
    rw [regret_def]
    have hsingle : objPhi4 rollingNet
        (ScenarioDistribution.single rollingScenario.demand rollingScenario.demand_nonneg ω) 1 4
        rollingGluedPlan = 0 := by
      have hp_val : 0 < rollingScenario.prob ω := by fin_cases ω <;> simp
      have hterm0 : (∑ i : Fin 2, ∑ t ∈ Finset.Icc 1 4,
          posNonCoveredDemand rollingNet rollingScenario.demand 1 rollingGluedPlan i t ω) = 0 := by
        rw [objPhi4_def] at hphi4_eq
        have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ ↦
          mul_nonneg (rollingScenario.prob_nonneg ω') (Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ posNonCoveredDemand_nonneg ..)).mp hphi4_eq ω
          (Finset.mem_univ ω)
        exact (mul_eq_zero.mp hmul0).resolve_left hp_val.ne'
      rw [objPhi4_single]
      exact hterm0
    have hglob_feas : IsFeasiblePlan rollingNet rollingScenario.demand Finset.univ 1 4
        rollingGluedPlan := (isGloballyFeasible_def ..).mp hglob
    have hopt_nn : 0 ≤ singleScenarioOpt rollingNet rollingScenario 1 4 (objPhi4 rollingNet) ω := by
      rw [singleScenarioOpt_def]
      refine le_csInf ⟨_, rollingGluedPlan,
        hglob_feas.mono_scenarios (Finset.subset_univ {ω}), rfl⟩ ?_
      rintro y ⟨p, _, rfl⟩
      exact objPhi4_nonneg ..
    linarith
  have hinf4 : sInf {y : ℝ | ∃ p, IsGloballyFeasible rollingNet rollingScenario 4 p ∧
      objPhi4 rollingNet rollingScenario 1 4 p = y} = 0 := by
    have hub := heuristic_obj_upper_bound rollingSubPlan (objPhi4 rollingNet rollingScenario 1 4)
      (fun p ↦ objPhi4_restrict rollingNet rollingScenario 1 4 p) hglob
    refine le_antisymm (hub.2.trans hphi4_eq.le) ?_
    refine le_csInf ⟨_, rollingGluedPlan, hglob, rfl⟩ ?_
    rintro y ⟨p, _, rfl⟩
    exact objPhi4_nonneg ..
  have hinfReg : sInf {α : ℝ | ∃ p, IsRegretEpigraphFeasible rollingNet rollingScenario 1 4
      (objPhi4 rollingNet) α p} = 0 := by
    have hub := heuristic_regret_upper_bound rollingSubPlan (objPhi4 rollingNet)
      (fun s p ↦ objPhi4_restrict rollingNet s 1 4 p) hglob
    refine le_antisymm (hub.2.1.trans hregret.le) ?_
    refine le_csInf ⟨0, rollingGluedPlan, (isRegretEpigraphFeasible_iff _ _ _ _ _ _ _).mpr
      ⟨hglob, hregret.le⟩⟩ ?_
    rintro α ⟨p, hp⟩
    rw [isRegretEpigraphFeasible_iff] at hp
    exact (maxRegret_nonneg_of_feasible rollingNet rollingScenario 1 4 (objPhi4 rollingNet)
      (fun s p' ↦ objPhi4_restrict rollingNet s 1 4 p') hp.1).trans hp.2
  exact ⟨hregret, hinf4, hinfReg⟩

/-- **Joint two-subperiod rolling-horizon intended-domain witness**: simultaneously instantiates
and connects horizon partitioning, Markovian carry-over equivalence, subproblem `(StochP(T_k^+))`
optimality (`objPhi4 = 0`), global gluing feasibility, exact `Φ₄` decomposition, `Φ₁`–`Φ₃` upper
bounds, global `(StochP)`/`(RegretP)` optimality, `exists_markovHeuristic_feasible`,
terminal-period dominance, and strict improvement over every feasible without-redistribution plan.
-/
theorem twoSubperiod_rolling_spec {R : Type*} [Fintype R] (regions : R → Finset (Fin 2)) :
    IsHorizonBreaks 4 2 rollingBreaks ∧
      (∃ hs0 :
          ∀ k ≤ 2, ∀ i : Fin 2, 0 ≤ markovInitStock rollingNet rollingBreaks rollingSubPlan k i,
        markovInitStock rollingNet rollingBreaks rollingSubPlan 1 =
            (fun i ↦ if i = 0 then 5 else 6) ∧
        (∀ k ≤ 2, ∀ i : Fin 2,
          markovInitStock rollingNet rollingBreaks rollingSubPlan k i =
            historyCarryOver rollingNet rollingBreaks k rollingGluedPlan i) ∧
        (∀ (k : ℕ) (hk : k < 2),
          IsFeasiblePlan (rollingNet.withInitStock _ (hs0 k hk.le)) rollingScenario.demand
            Finset.univ (rollingBreaks k) (lookaheadEnd rollingBreaks 2 k) (rollingSubPlan k) ∧
          IsLeast {y : ℝ | ∃ p, IsFeasiblePlan (rollingNet.withInitStock _ (hs0 k hk.le))
              rollingScenario.demand Finset.univ (rollingBreaks k)
              (lookaheadEnd rollingBreaks 2 k) p ∧
            objPhi4 (rollingNet.withInitStock _ (hs0 k hk.le)) rollingScenario
              (rollingBreaks k) (lookaheadEnd rollingBreaks 2 k) p = y} 0) ∧
        objPhi4 rollingNet rollingScenario 1 4 rollingGluedPlan =
          ∑ k : Fin 2, objPhi4 (rollingNet.withInitStock _ (hs0 k.1 k.2.le)) rollingScenario
            (rollingBreaks k.1) (subEnd rollingBreaks 2 k.1) (rollingSubPlan k.1) ∧
        objPhi1 rollingNet rollingScenario 1 4 rollingGluedPlan ≤
          ∑ k : Fin 2, objPhi1 (rollingNet.withInitStock _ (hs0 k.1 k.2.le)) rollingScenario
            (rollingBreaks k.1) (subEnd rollingBreaks 2 k.1) (rollingSubPlan k.1) ∧
        objPhi2 rollingNet rollingScenario 1 4 rollingGluedPlan ≤
          finsetMax Finset.univ (fun k : Fin 2 ↦
            objPhi2 (rollingNet.withInitStock _ (hs0 k.1 k.2.le)) rollingScenario
              (rollingBreaks k.1) (subEnd rollingBreaks 2 k.1) (rollingSubPlan k.1)) ∧
        objPhi3 regions rollingNet rollingScenario 1 4 rollingGluedPlan ≤
          ∑ k : Fin 2, objPhi3 regions (rollingNet.withInitStock _ (hs0 k.1 k.2.le))
            rollingScenario (rollingBreaks k.1) (subEnd rollingBreaks 2 k.1) (rollingSubPlan k.1)) ∧
      IsGloballyFeasible rollingNet rollingScenario 4 rollingGluedPlan ∧
      objPhi4 rollingNet rollingScenario 1 4 rollingGluedPlan = 0 ∧
      maxRegret rollingNet rollingScenario 1 4 (objPhi4 rollingNet) rollingGluedPlan = 0 ∧
      sInf {y : ℝ | ∃ p, IsGloballyFeasible rollingNet rollingScenario 4 p ∧
        objPhi4 rollingNet rollingScenario 1 4 p = y} = 0 ∧
      sInf {α : ℝ | ∃ p, IsRegretEpigraphFeasible rollingNet rollingScenario 1 4
        (objPhi4 rollingNet) α p} = 0 ∧
      IsFeasiblePlan rollingNet rollingScenario.demand Finset.univ 1 3
        (zeroTerminalShip 3 (rollingSubPlan 0)) ∧
      (∀ (F : ℕ → (Fin 2 → ℝ) → AllocationPlan (Fin 2) (Fin 1) → ℝ),
        (∀ k s₀ p, F k s₀ (p.restrict rollingNet (rollingBreaks k)
          (lookaheadEnd rollingBreaks 2 k)) = F k s₀ p) →
        ∃ sp, (∀ k ≤ 2, ∀ i, 0 ≤ markovInitStock rollingNet rollingBreaks sp k i) ∧
          IsGloballyFeasible rollingNet rollingScenario 4 (gluePlans rollingBreaks 2 sp)) ∧
      (∀ nr : AllocationPlan (Fin 2) (Fin 1), nr.IsNoRedistribution →
        IsGloballyFeasible rollingNet rollingScenario 4 nr →
        objPhi4 rollingNet rollingScenario 1 4 rollingGluedPlan <
          objPhi4 rollingNet rollingScenario 1 4 nr ∧
        3 / 2 ≤ objPhi4 rollingNet rollingScenario 1 4 nr) := by
  have hs0 := rolling_markov_nonneg
  obtain ⟨hsub_pair, hdec4, hphi4_eq⟩ := rollingSub_feasible_least_spec hs0
  have hglob : IsGloballyFeasible rollingNet rollingScenario 4 rollingGluedPlan :=
    isGloballyFeasible_gluePlans_of_delay_le_one rollingBreaks_valid rollingSubPlan
      rollingNet_delay_le_one (fun k hk ↦ hs0 k hk.le) fun k hk ↦ (hsub_pair k hk).1
  obtain ⟨hregret, hinf4, hinfReg⟩ := rollingGlued_regret_opt_spec hglob hphi4_eq
  have hdom : IsFeasiblePlan rollingNet rollingScenario.demand Finset.univ 1 3
      (zeroTerminalShip 3 (rollingSubPlan 0)) := by
    refine isFeasiblePlan_zeroTerminal le_rfl (fun i j _ hne ↦ ?_) rollingSub0_feasible
    rw [rollingNet_spl, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    exact zero_lt_one
  refine ⟨rollingBreaks_valid, ⟨hs0, funext rolling_markov_one,
    fun k hk i ↦ (markovInitStock_eq_historyCarryOver_of_delay_le_one rollingBreaks_valid
      rollingNet rollingSubPlan rollingNet_delay_le_one k hk i),
    hsub_pair, hdec4,
    objPhi1_gluePlans_le_sum rollingBreaks_valid rollingNet rollingScenario rollingSubPlan
      (fun k hk ↦ hs0 k hk.le),
    objPhi2_gluePlans_le_finsetMax rollingBreaks_valid rollingNet rollingScenario rollingSubPlan
      (fun k hk ↦ hs0 k hk.le),
    objPhi3_gluePlans_le_sum regions rollingBreaks_valid rollingNet rollingScenario rollingSubPlan
      (fun k hk ↦ hs0 k hk.le)⟩,
    hglob, hphi4_eq, hregret, hinf4, hinfReg, hdom, fun F hF ↦ ?_, fun nr hnr hfeas_nr ↦ ?_⟩
  · obtain ⟨sp, hsp0, _, hsp_glob⟩ := exists_markovHeuristic_feasible rollingNet rollingScenario
      rollingBreaks_valid (fun i ↦ WithTop.coe_le_coe.mpr zero_le_one)
      (fun _ ↦ rfl) (fun _ _ _ _ ↦ Finset.univ_nonempty) F hF
    exact ⟨sp, hsp0, hsp_glob⟩
  · have hge := rollingNoRedist_objPhi4_ge hnr hfeas_nr
    exact ⟨by linarith, hge⟩

end TwoSubperiodRollingWitness

end Papers.arxiv_2012_02062
