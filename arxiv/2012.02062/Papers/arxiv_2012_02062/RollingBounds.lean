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

public import Papers.arxiv_2012_02062.Heuristic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Terminal-Period Dominance and Rolling-Horizon Upper Bounds

Formalizes the Section 4 terminal-period shipment dominance observation (`zeroTerminalShip`
preserves subproblem feasibility and weakly improves all four objectives `Φ₁`–`Φ₄` when reachable
transfer times between distinct units are positive) and the rolling-horizon optimality and subperiod
decomposition upper bounds for Blanco, Gázquez, and Leal, *Reallocating and Sharing Health
Equipments in Sanitary Emergency Situations: The COVID-19 Case in Spain*.

## Main declarations

* `Papers.arxiv_2012_02062.zeroTerminalShip`, `isFeasiblePlan_zeroTerminal`,
  `posNonCoveredDemand_zeroTerminal_le`, `objPhi1_zeroTerminal_le`–`objPhi4_zeroTerminal_le`:
  setting end-of-interval `ship` and `load` variables to `0` preserves feasibility on
  `[tStart, tEnd]` (when `1 ≤ tStart` and `0 < ℓ_{ji}` for `j ≠ i`) and never increases `Φ₁`–`Φ₄`.
* `Papers.arxiv_2012_02062.heuristic_obj_upper_bound`,
  `heuristic_regret_upper_bound`: any globally feasible glued rolling-horizon plan upper-bounds the
  exact global optimum of `(StochP)` and the minimax regret optimum of `(RegretP₀)` and
  `(RegretP)`.
* `Papers.arxiv_2012_02062.posNonCoveredDemand_gluePlans_le`,
  `posNonCoveredDemand_gluePlans_eq_of_delay_le_one`,
  `objPhi4_gluePlans_le_sum`, `objPhi4_gluePlans_le_sum_lookahead`,
  `objPhi4_gluePlans_eq_sum_of_delay_le_one`, `objPhi1_gluePlans_le_sum`,
  `objPhi2_gluePlans_le_finsetMax`, `objPhi3_gluePlans_le_sum`: exact subperiod upper bounds and
  unit-delay equality for `Φ₁`–`Φ₄` along sequential Algorithm 1 execution.

## Source correspondence

* `Redistribution_Arxiv.tex`, Section 4 (lines 353 and 426):
  terminal-period zero-shipment remark (`unless delivering times are zero, the x and y variables
  in the last period of each interval are zero`) and global upper bounds from the math-heuristic.
-/

@[expose] public section

namespace Papers.arxiv_2012_02062

/-! ### Terminal-Period Zero-Shipment Dominance -/

section TerminalDominance

variable {V P Ω R : Type*}

/-- Modifies `plan` by zeroing `ship` and `load` variables in the terminal period `tEnd`, while
preserving all extra-stock allocations `share` and earlier decisions. -/
def zeroTerminalShip (tEnd : ℕ) (plan : AllocationPlan V P) : AllocationPlan V P where
  share := plan.share
  ship i j t := if t = tEnd then 0 else plan.ship i j t
  load i j t := if t = tEnd then 0 else plan.load i j t

/-- Definitional formula for `zeroTerminalShip`. -/
lemma zeroTerminalShip_def (tEnd : ℕ) (plan : AllocationPlan V P) :
    zeroTerminalShip tEnd plan =
      { share := plan.share
        ship := fun i j t ↦ if t = tEnd then 0 else plan.ship i j t
        load := fun i j t ↦ if t = tEnd then 0 else plan.load i j t } := rfl

@[simp, grind =]
theorem zeroTerminalShip_share (tEnd : ℕ) (plan : AllocationPlan V P) (i : V) (l : P) (t : ℕ) :
    (zeroTerminalShip tEnd plan).share i l t = plan.share i l t := rfl

@[simp, grind =]
theorem zeroTerminalShip_ship (tEnd : ℕ) (plan : AllocationPlan V P) (i j : V) (t : ℕ) :
    (zeroTerminalShip tEnd plan).ship i j t = if t = tEnd then 0 else plan.ship i j t := rfl

@[simp, grind =]
theorem zeroTerminalShip_load (tEnd : ℕ) (plan : AllocationPlan V P) (i j : V) (t : ℕ) :
    (zeroTerminalShip tEnd plan).load i j t = if t = tEnd then 0 else plan.load i j t := rfl

private lemma prevDelivered_zeroTerminalShip [Fintype V] (net : SupplyNetwork V P)
    {tStart tEnd t : ℕ} (hstart : 1 ≤ tStart) (ht : t ≤ tEnd) (plan : AllocationPlan V P)
    (i : V) :
    prevDelivered net tStart (zeroTerminalShip tEnd plan) i t =
      prevDelivered net tStart plan i t := by
  rw [prevDelivered_def, prevDelivered_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t' ht' ↦ ?_
  have ht'_mem := Finset.mem_Icc.mp ht'
  have hne : t' ≠ tEnd := by omega
  congr 1
  rw [zeroTerminalShip_ship, ite_eq_right_iff]
  intro heq
  exact False.elim (hne heq)

private lemma cumReceived_zeroTerminalShip [Fintype V] (net : SupplyNetwork V P)
    {tStart tEnd t : ℕ} (ht : t ≤ tEnd) {plan : AllocationPlan V P} {i : V}
    (hpos : ∀ j : V, net.Reachable j i → j ≠ i → 0 < net.shortestPathLength j i)
    (hc2 : ConstraintC2 net tStart tEnd plan) (hc5 : ConstraintC5 net tStart tEnd plan) :
    cumReceived net tStart (zeroTerminalShip tEnd plan) i t = cumReceived net tStart plan i t := by
  classical
  rw [cumReceived_def, cumReceived_def]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun t' ht' ↦ ?_
  have hjr := (WeightedDigraph.mem_inReachable _).mp hj
  have ht'_mem := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp ht'
  rw [zeroTerminalShip_ship]
  split_ifs with heq
  · subst heq
    have hself : j = i := by
      by_contra hne
      have hlt := hpos j hjr hne
      have hle_t : (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ) := ht'_mem.2
      have ht_le : (t : ℝ) ≤ (t' : ℝ) := Nat.cast_le.mpr ht
      linarith
    subst hself
    rw [self_ship_eq_zero hc2 hc5 j (Finset.Icc_subset_Icc_right ht ht'_mem.1), Nat.cast_zero]
  · rfl

private lemma preDemandStock_zeroTerminalShip [Fintype V] [Fintype P] (net : SupplyNetwork V P)
    {tStart tEnd t : ℕ} (hstart : 1 ≤ tStart) (ht : t ≤ tEnd) {plan : AllocationPlan V P}
    {i : V} (hpos : ∀ j : V, net.Reachable j i → j ≠ i → 0 < net.shortestPathLength j i)
    (hc2 : ConstraintC2 net tStart tEnd plan) (hc5 : ConstraintC5 net tStart tEnd plan) :
    preDemandStock net tStart (zeroTerminalShip tEnd plan) i t =
      preDemandStock net tStart plan i t := by
  have hS : cumStock net tStart (zeroTerminalShip tEnd plan) i t =
      cumStock net tStart plan i t := by
    rw [cumStock_def, cumStock_def]
    rfl
  rw [preDemandStock_def, preDemandStock_def, hS,
    cumReceived_zeroTerminalShip net ht hpos hc2 hc5,
    prevDelivered_zeroTerminalShip net hstart ht plan i]

private lemma cumDelivered_zeroTerminalShip_le [Fintype V] (net : SupplyNetwork V P)
    (tStart tEnd : ℕ) (plan : AllocationPlan V P) (i : V) (t : ℕ) :
    cumDelivered net tStart (zeroTerminalShip tEnd plan) i t ≤
      cumDelivered net tStart plan i t := by
  rw [cumDelivered_def, cumDelivered_def]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t' _ ↦ ?_
  rw [zeroTerminalShip_ship]
  split_ifs
  · rw [Nat.cast_zero]
    exact Nat.cast_nonneg _
  · exact le_rfl

/-- **Terminal-period feasibility preservation**: zeroing `ship` and `load` variables in the final
period `tEnd` preserves `IsFeasiblePlan` on `[tStart, tEnd]` whenever `1 ≤ tStart` and transfer
times between distinct reachable nodes are strictly positive. -/
theorem isFeasiblePlan_zeroTerminal [Fintype V] [Fintype P] {net : SupplyNetwork V P}
    {d : V → ℕ → Ω → ℝ} {Ωset : Finset Ω} {tStart tEnd : ℕ} (hstart : 1 ≤ tStart)
    (hpos : ∀ i j : V, net.Reachable j i → j ≠ i → 0 < net.shortestPathLength j i)
    {plan : AllocationPlan V P} (hf : IsFeasiblePlan net d Ωset tStart tEnd plan) :
    IsFeasiblePlan net d Ωset tStart tEnd (zeroTerminalShip tEnd plan) := by
  have hpre : ∀ i : V, ∀ t ∈ Finset.Icc tStart tEnd,
      preDemandStock net tStart (zeroTerminalShip tEnd plan) i t =
        preDemandStock net tStart plan i t := fun i t ht ↦
    preDemandStock_zeroTerminalShip net hstart (Finset.mem_Icc.mp ht).2
      (hpos i) hf.c2 hf.c5
  have hEx : ∀ ω : Ω, ∀ i : V, ∀ t ∈ Finset.Icc tStart tEnd,
      excess net d tStart (zeroTerminalShip tEnd plan) i t ω =
        excess net d tStart plan i t ω := fun ω i t ht ↦ by
    rw [excess_def, excess_def, hpre i t ht]
  rw [isFeasiblePlan_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isBinaryLoad_def]
    intro i j hij t ht
    rw [zeroTerminalShip_load]
    split_ifs
    · exact Nat.zero_le 1
    · exact hf.binaryLoad i j hij t ht
  · rw [constraintC1_def]
    intro ω hω i t ht
    rw [hEx ω i t ht]
    by_cases hteq : t = tEnd
    · have hzero : (∑ j ∈ net.outReachable i,
          ((zeroTerminalShip tEnd plan).ship i j t : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [zeroTerminalShip_ship, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hteq),
            Nat.cast_zero]
      rw [hzero]
      exact mul_nonneg (net.shareProp_nonneg i) (excess_nonneg ..)
    · have hcongr : (∑ j ∈ net.outReachable i,
          ((zeroTerminalShip tEnd plan).ship i j t : ℝ)) =
          ∑ j ∈ net.outReachable i, (plan.ship i j t : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [zeroTerminalShip_ship, ite_eq_right_iff.mpr fun heq ↦ False.elim (hteq heq)]
      rw [hcongr]
      exact hf.c1 ω hω i t ht
  · rw [constraintC2_def]
    intro i j hij t ht
    rw [zeroTerminalShip_load, zeroTerminalShip_ship]
    split_ifs
    · exact ⟨le_rfl, by rw [Nat.cast_zero, mul_zero]⟩
    · exact hf.c2 i j hij t ht
  · rw [constraintC3_def]
    intro i t ht
    have hle : (∑ j ∈ net.outReachable i, ((zeroTerminalShip tEnd plan).load i j t : ℝ)) ≤
        ∑ j ∈ net.outReachable i, (plan.load i j t : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [zeroTerminalShip_load]
      split_ifs
      · rw [Nat.cast_zero]
        exact Nat.cast_nonneg _
      · exact le_rfl
    exact (WithTop.coe_le_coe.mpr hle).trans (hf.c3 i t ht)
  · rw [constraintC4_def]
    intro l t ht
    simpa using hf.c4 l t ht
  · rw [constraintC5_def]
    intro i j r hij hjr t ht
    rw [zeroTerminalShip_load, zeroTerminalShip_load]
    split_ifs
    · exact Nat.zero_le 1
    · exact hf.c5 i j r hij hjr t ht
  · rw [constraintC6_def]
    intro ω hω i t ht
    rw [hEx ω i t ht]
    exact hf.c6 ω hω i t ht

/-- Pointwise dominance on `posNonCoveredDemand`: zeroing terminal shipments never increases
nonnegative non-covered demand on `[tStart, tEnd]`. -/
theorem posNonCoveredDemand_zeroTerminal_le [Fintype V] [Fintype P] {net : SupplyNetwork V P}
    (d : V → ℕ → Ω → ℝ) {Ωset : Finset Ω} {tStart tEnd : ℕ}
    (hpos : ∀ i j : V, net.Reachable j i → j ≠ i → 0 < net.shortestPathLength j i)
    {plan : AllocationPlan V P} (hf : IsFeasiblePlan net d Ωset tStart tEnd plan)
    (i : V) {t : ℕ} (ht : t ≤ tEnd) (ω : Ω) :
    posNonCoveredDemand net d tStart (zeroTerminalShip tEnd plan) i t ω ≤
      posNonCoveredDemand net d tStart plan i t ω := by
  rw [posNonCoveredDemand_def, posNonCoveredDemand_def, nonCoveredDemand_def, nonCoveredDemand_def]
  have hS : cumStock net tStart (zeroTerminalShip tEnd plan) i t = cumStock net tStart plan i t :=
    by rw [cumStock_def, cumStock_def]; rfl
  have hR := cumReceived_zeroTerminalShip net ht (hpos i) hf.c2 hf.c5
  have hD := cumDelivered_zeroTerminalShip_le net tStart tEnd plan i t
  exact max_le_max_left 0 (by linarith)

/-- Zeroing terminal shipments never increases `expectedPosNCD` on `[tStart, tEnd]`. -/
theorem expectedPosNCD_zeroTerminal_le [Fintype V] [Fintype P] [Fintype Ω]
    {net : SupplyNetwork V P} (scen : ScenarioDistribution V Ω) {Ωset : Finset Ω}
    {tStart tEnd : ℕ}
    (hpos : ∀ i j : V, net.Reachable j i → j ≠ i → 0 < net.shortestPathLength j i)
    {plan : AllocationPlan V P} (hf : IsFeasiblePlan net scen.demand Ωset tStart tEnd plan)
    (i : V) {t : ℕ} (ht : t ≤ tEnd) :
    expectedPosNCD net scen tStart (zeroTerminalShip tEnd plan) i t ≤
      expectedPosNCD net scen tStart plan i t := by
  rw [expectedPosNCD_def, expectedPosNCD_def]
  refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (scen.prob_nonneg ω)
  exact posNonCoveredDemand_zeroTerminal_le scen.demand hpos hf i ht ω

/-- Zeroing terminal shipments never increases `unitExpectedNCD` on `[tStart, tEnd]`. -/
theorem unitExpectedNCD_zeroTerminal_le [Fintype V] [Fintype P] [Fintype Ω]
    {net : SupplyNetwork V P} (scen : ScenarioDistribution V Ω) {Ωset : Finset Ω}
    {tStart tEnd : ℕ}
    (hpos : ∀ i j : V, net.Reachable j i → j ≠ i → 0 < net.shortestPathLength j i)
    {plan : AllocationPlan V P} (hf : IsFeasiblePlan net scen.demand Ωset tStart tEnd plan)
    (i : V) :
    unitExpectedNCD net scen tStart tEnd (zeroTerminalShip tEnd plan) i ≤
      unitExpectedNCD net scen tStart tEnd plan i := by
  rw [unitExpectedNCD_eq_sum_expectedPosNCD, unitExpectedNCD_eq_sum_expectedPosNCD]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  exact expectedPosNCD_zeroTerminal_le scen hpos hf i (Finset.mem_Icc.mp ht).2

/-- Terminal-period zero-shipment dominance for `Φ₁`. -/
theorem objPhi1_zeroTerminal_le [Fintype V] [Fintype P] [Fintype Ω] {net : SupplyNetwork V P}
    (scen : ScenarioDistribution V Ω) {Ωset : Finset Ω} {tStart tEnd : ℕ}
    (hpos : ∀ i j : V, net.Reachable j i → j ≠ i → 0 < net.shortestPathLength j i)
    {plan : AllocationPlan V P} (hf : IsFeasiblePlan net scen.demand Ωset tStart tEnd plan) :
    objPhi1 net scen tStart tEnd (zeroTerminalShip tEnd plan) ≤
      objPhi1 net scen tStart tEnd plan := by
  rw [objPhi1_def, objPhi1_def]
  exact finsetMax_le_of_le Finset.univ fun i _ ↦ unitExpectedNCD_zeroTerminal_le scen hpos hf i

/-- Terminal-period zero-shipment dominance for `Φ₂`. -/
theorem objPhi2_zeroTerminal_le [Fintype V] [Fintype P] [Fintype Ω] {net : SupplyNetwork V P}
    (scen : ScenarioDistribution V Ω) {Ωset : Finset Ω} {tStart tEnd : ℕ}
    (hpos : ∀ i j : V, net.Reachable j i → j ≠ i → 0 < net.shortestPathLength j i)
    {plan : AllocationPlan V P} (hf : IsFeasiblePlan net scen.demand Ωset tStart tEnd plan) :
    objPhi2 net scen tStart tEnd (zeroTerminalShip tEnd plan) ≤
      objPhi2 net scen tStart tEnd plan := by
  rw [objPhi2_def, objPhi2_def]
  refine finsetMax_le_of_le Finset.univ fun i _ ↦
    finsetMax_le_of_le (Finset.Icc tStart tEnd) fun t ht ↦ ?_
  exact expectedPosNCD_zeroTerminal_le scen hpos hf i (Finset.mem_Icc.mp ht).2

/-- Terminal-period zero-shipment dominance for `Φ₃`. -/
theorem objPhi3_zeroTerminal_le [Fintype V] [Fintype P] [Fintype Ω] [Fintype R]
    (regions : R → Finset V) {net : SupplyNetwork V P} (scen : ScenarioDistribution V Ω)
    {Ωset : Finset Ω} {tStart tEnd : ℕ}
    (hpos : ∀ i j : V, net.Reachable j i → j ≠ i → 0 < net.shortestPathLength j i)
    {plan : AllocationPlan V P} (hf : IsFeasiblePlan net scen.demand Ωset tStart tEnd plan) :
    objPhi3 regions net scen tStart tEnd (zeroTerminalShip tEnd plan) ≤
      objPhi3 regions net scen tStart tEnd plan := by
  rw [objPhi3_eq_max_sum_unitExpectedNCD, objPhi3_eq_max_sum_unitExpectedNCD]
  exact finsetMax_le_of_le Finset.univ fun k _ ↦
    Finset.sum_le_sum fun i _ ↦ unitExpectedNCD_zeroTerminal_le scen hpos hf i

/-- Terminal-period zero-shipment dominance for `Φ₄`. -/
theorem objPhi4_zeroTerminal_le [Fintype V] [Fintype P] [Fintype Ω] {net : SupplyNetwork V P}
    (scen : ScenarioDistribution V Ω) {Ωset : Finset Ω} {tStart tEnd : ℕ}
    (hpos : ∀ i j : V, net.Reachable j i → j ≠ i → 0 < net.shortestPathLength j i)
    {plan : AllocationPlan V P} (hf : IsFeasiblePlan net scen.demand Ωset tStart tEnd plan) :
    objPhi4 net scen tStart tEnd (zeroTerminalShip tEnd plan) ≤
      objPhi4 net scen tStart tEnd plan := by
  rw [objPhi4_eq_sum_unitExpectedNCD, objPhi4_eq_sum_unitExpectedNCD]
  exact Finset.sum_le_sum fun i _ ↦ unitExpectedNCD_zeroTerminal_le scen hpos hf i

end TerminalDominance

/-! ### Global Optimality Upper Bounds and Subperiod Decompositions -/

section UpperBounds

variable {V P Ω R : Type*}

/-- **Rolling-horizon upper bound (`StochP`)**: for any truncation-invariant objective `F`, a
globally feasible glued plan yields an upper bound on the exact global minimum value of `(StochP)`.
-/
theorem heuristic_obj_upper_bound [Fintype V] [Fintype P] [Fintype Ω]
    {net : SupplyNetwork V P} {scen : ScenarioDistribution V Ω} {q K : ℕ} {breaks : ℕ → ℕ}
    (subPlan : ℕ → AllocationPlan V P) (F : AllocationPlan V P → ℝ)
    (hF : ∀ p, F (p.restrict net 1 q) = F p)
    (hglued : IsGloballyFeasible net scen q (gluePlans breaks K subPlan)) :
    (∃ pOpt, IsGloballyFeasible net scen q pOpt ∧
      IsLeast {y : ℝ | ∃ p, IsGloballyFeasible net scen q p ∧ F p = y} (F pOpt)) ∧
    sInf {y : ℝ | ∃ p, IsGloballyFeasible net scen q p ∧ F p = y} ≤
      F (gluePlans breaks K subPlan) := by
  have hne : ∃ p, IsFeasiblePlan net scen.demand Finset.univ 1 q p := ⟨_, hglued⟩
  obtain ⟨pOpt, hpOpt, hleast⟩ :=
    exists_isLeast_of_feasible net scen.demand Finset.univ 1 q F hF hne
  simp_rw [isGloballyFeasible_def] at hglued hpOpt ⊢
  refine ⟨⟨pOpt, hpOpt, hleast⟩, ?_⟩
  rw [hleast.csInf_eq]
  exact hleast.2 ⟨gluePlans breaks K subPlan, hglued, rfl⟩

/-- **Rolling-horizon upper bound (`RegretP₀` and `RegretP`)**: any globally feasible glued plan
provides an explicit minimax-regret upper bound for both `(RegretP₀)` and its epigraph reformulation
`(RegretP)`. -/
theorem heuristic_regret_upper_bound [Fintype V] [Fintype P] [Fintype Ω] [DecidableEq Ω]
    {net : SupplyNetwork V P} {scen : ScenarioDistribution V Ω} {q K : ℕ} {breaks : ℕ → ℕ}
    (subPlan : ℕ → AllocationPlan V P)
    (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (hΦ : ∀ s p, Φ s 1 q (p.restrict net 1 q) = Φ s 1 q p)
    (hglued : IsGloballyFeasible net scen q (gluePlans breaks K subPlan)) :
    (∃ pStar, IsGloballyFeasible net scen q pStar ∧
      IsLeast {y : ℝ | ∃ p, IsGloballyFeasible net scen q p ∧
        maxRegret net scen 1 q Φ p = y} (maxRegret net scen 1 q Φ pStar)) ∧
    sInf {α : ℝ | ∃ p, IsRegretEpigraphFeasible net scen 1 q Φ α p} ≤
      maxRegret net scen 1 q Φ (gluePlans breaks K subPlan) ∧
    sInf {y : ℝ | ∃ p, IsGloballyFeasible net scen q p ∧
        maxRegret net scen 1 q Φ p = y} ≤
      maxRegret net scen 1 q Φ (gluePlans breaks K subPlan) := by
  have hne : ∃ p, IsFeasiblePlan net scen.demand Finset.univ 1 q p := ⟨_, hglued⟩
  obtain ⟨pStar, hpStar, hleast⟩ := exists_isLeast_maxRegret net scen 1 q Φ hΦ hne
  obtain ⟨pEp, hpEp, hleastEp⟩ := exists_isLeast_regretEpigraph net scen 1 q Φ hΦ hne
  simp_rw [isGloballyFeasible_def] at hglued hpStar ⊢
  refine ⟨⟨pStar, hpStar, hleast⟩, ?_, ?_⟩
  · rw [hleastEp.csInf_eq]
    exact hleastEp.2 ⟨gluePlans breaks K subPlan,
      (isRegretEpigraphFeasible_iff net scen 1 q Φ _ _).mpr ⟨hglued, le_rfl⟩⟩
  · rw [hleast.csInf_eq]
    exact hleast.2 ⟨gluePlans breaks K subPlan, hglued, rfl⟩

/-- **Pointwise non-covered demand bound under Markovian carry-over**: on every subperiod
`t ∈ subperiod breaks K k`, global `posNonCoveredDemand` under `gluePlans breaks K subPlan` never
exceeds the subproblem `posNonCoveredDemand` initialized with `markovInitStock`. -/
theorem posNonCoveredDemand_gluePlans_le [Fintype V] [Fintype P] {q K : ℕ} {breaks : ℕ → ℕ}
    (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P) (d : V → ℕ → Ω → ℝ)
    (subPlan : ℕ → AllocationPlan V P) {k : ℕ} (hk : k < K)
    (hs0 : ∀ i, 0 ≤ markovInitStock net breaks subPlan k i)
    (i : V) {t : ℕ} (ht : t ∈ subperiod breaks K k) (ω : Ω) :
    posNonCoveredDemand net d 1 (gluePlans breaks K subPlan) i t ω ≤
      posNonCoveredDemand (net.withInitStock _ hs0) d (breaks k) (subPlan k) i t ω := by
  rw [posNonCoveredDemand_def, posNonCoveredDemand_def,
    nonCoveredDemand_gluePlans h net d subPlan _ hs0 hk i ht ω]
  have hdiff : 0 ≤ historyCarryOver net breaks k (gluePlans breaks K subPlan) i -
      markovInitStock net breaks subPlan k i :=
    sub_nonneg.mpr (markovInitStock_le_historyCarryOver h net subPlan k hk.le i)
  have hit := inTransitArrivals_nonneg net breaks k (gluePlans breaks K subPlan) i t
  exact max_le_max_left 0 (by linarith)

/-- **Exact pointwise non-covered demand equality when transfer times satisfy `ℓ_{ji} ≤ 1`**: on
every subperiod `t ∈ subperiod breaks K k`, global `posNonCoveredDemand` coincides identically with
the Markovian subproblem `posNonCoveredDemand`. -/
theorem posNonCoveredDemand_gluePlans_eq_of_delay_le_one [Fintype V] [Fintype P]
    {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P)
    (d : V → ℕ → Ω → ℝ) (subPlan : ℕ → AllocationPlan V P)
    (hdel : ∀ j i : V, net.Reachable j i → net.shortestPathLength j i ≤ 1)
    {k : ℕ} (hk : k < K) (hs0 : ∀ i, 0 ≤ markovInitStock net breaks subPlan k i)
    (i : V) {t : ℕ} (ht : t ∈ subperiod breaks K k) (ω : Ω) :
    posNonCoveredDemand net d 1 (gluePlans breaks K subPlan) i t ω =
      posNonCoveredDemand (net.withInitStock _ hs0) d (breaks k) (subPlan k) i t ω := by
  rw [posNonCoveredDemand_def, posNonCoveredDemand_def,
    nonCoveredDemand_gluePlans h net d subPlan _ hs0 hk i ht ω,
    ← markovInitStock_eq_historyCarryOver_of_delay_le_one h net subPlan hdel k hk.le i,
    inTransitArrivals_eq_zero_of_delay_le_one net breaks k (h.one_le_breaks hk.le) i
      (fun j hj ↦ hdel j i hj) _ t]
  simp only [sub_self, sub_zero]

private lemma sum_Icc_subperiods {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks)
    (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 q, f t = ∑ k : Fin K, ∑ t ∈ subperiod breaks K k.1, f t := by
  rw [← biUnion_subperiod_eq_Icc h, Finset.sum_biUnion (subperiod_pairwise_disjoint h)]
  exact (Fin.sum_univ_eq_sum_range (fun k ↦ ∑ t ∈ subperiod breaks K k, f t) K).symm

private lemma expectedPosNCD_gluePlans_le [Fintype V] [Fintype P] [Fintype Ω]
    {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P)
    (scen : ScenarioDistribution V Ω) (subPlan : ℕ → AllocationPlan V P) {k : ℕ} (hk : k < K)
    (hs0 : ∀ i, 0 ≤ markovInitStock net breaks subPlan k i)
    (i : V) {t : ℕ} (ht : t ∈ subperiod breaks K k) :
    expectedPosNCD net scen 1 (gluePlans breaks K subPlan) i t ≤
      expectedPosNCD (net.withInitStock _ hs0) scen (breaks k) (subPlan k) i t := by
  rw [expectedPosNCD_def, expectedPosNCD_def]
  refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ (scen.prob_nonneg ω)
  exact posNonCoveredDemand_gluePlans_le h net scen.demand subPlan hk hs0 i ht ω

private lemma subperiod_unitExpectedNCD_le [Fintype V] [Fintype P] [Fintype Ω]
    {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P)
    (scen : ScenarioDistribution V Ω) (subPlan : ℕ → AllocationPlan V P)
    (hs0 : ∀ k < K, ∀ i, 0 ≤ markovInitStock net breaks subPlan k i) (i : V) :
    unitExpectedNCD net scen 1 q (gluePlans breaks K subPlan) i ≤
      ∑ k : Fin K, unitExpectedNCD (net.withInitStock _ (hs0 k.1 k.2)) scen
        (breaks k.1) (subEnd breaks K k.1) (subPlan k.1) i := by
  rw [unitExpectedNCD_eq_sum_expectedPosNCD, sum_Icc_subperiods h]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [unitExpectedNCD_eq_sum_expectedPosNCD, ← subperiod_def]
  exact Finset.sum_le_sum fun t ht ↦
    expectedPosNCD_gluePlans_le h net scen subPlan k.2 (hs0 k.1 k.2) i ht

/-- **Rolling-horizon subperiod upper bound for `Φ₄`**: the global total expected non-covered
demand of `gluePlans breaks K subPlan` is bounded above by the sum of the subproblem `Φ₄`
objectives over the covering subperiods `subperiod breaks K k`. -/
theorem objPhi4_gluePlans_le_sum [Fintype V] [Fintype P] [Fintype Ω]
    {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P)
    (scen : ScenarioDistribution V Ω) (subPlan : ℕ → AllocationPlan V P)
    (hs0 : ∀ k < K, ∀ i, 0 ≤ markovInitStock net breaks subPlan k i) :
    objPhi4 net scen 1 q (gluePlans breaks K subPlan) ≤
      ∑ k : Fin K, objPhi4 (net.withInitStock _ (hs0 k.1 k.2)) scen
        (breaks k.1) (subEnd breaks K k.1) (subPlan k.1) := by
  rw [objPhi4_eq_sum_unitExpectedNCD]
  have hle : ∑ i : V, unitExpectedNCD net scen 1 q (gluePlans breaks K subPlan) i ≤
      ∑ i : V, ∑ k : Fin K, unitExpectedNCD (net.withInitStock _ (hs0 k.1 k.2)) scen
        (breaks k.1) (subEnd breaks K k.1) (subPlan k.1) i :=
    Finset.sum_le_sum fun i _ ↦ subperiod_unitExpectedNCD_le h net scen subPlan hs0 i
  refine hle.trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (objPhi4_eq_sum_unitExpectedNCD (net.withInitStock _ (hs0 k.1 k.2)) scen
    (breaks k.1) (subEnd breaks K k.1) (subPlan k.1)).symm

/-- **Rolling-horizon lookahead subperiod upper bound for `Φ₄`**: the global total expected
non-covered demand of `gluePlans breaks K subPlan` is bounded above by the sum of the lookahead
subproblem `Φ₄` objective values solved in `(StochP(T_k^+))`. -/
theorem objPhi4_gluePlans_le_sum_lookahead [Fintype V] [Fintype P] [Fintype Ω]
    {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P)
    (scen : ScenarioDistribution V Ω) (subPlan : ℕ → AllocationPlan V P)
    (hs0 : ∀ k < K, ∀ i, 0 ≤ markovInitStock net breaks subPlan k i) :
    objPhi4 net scen 1 q (gluePlans breaks K subPlan) ≤
      ∑ k : Fin K, objPhi4 (net.withInitStock _ (hs0 k.1 k.2)) scen
        (breaks k.1) (lookaheadEnd breaks K k.1) (subPlan k.1) := by
  refine (objPhi4_gluePlans_le_sum h net scen subPlan hs0).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [objPhi4_def, objPhi4_def]
  refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (subEnd_le_lookaheadEnd breaks K k.1))
      fun _ _ _ ↦ posNonCoveredDemand_nonneg _ _ _ _ _ _ _) (scen.prob_nonneg ω)

/-- **Exact rolling-horizon `Φ₄` decomposition for transfer times `≤ 1`**: when every reachable
shortest-path transfer time is at most `1`, global `objPhi4` equals the exact sum of Markovian
subproblem `objPhi4` values over `[breaks k, subEnd breaks K k]`. -/
theorem objPhi4_gluePlans_eq_sum_of_delay_le_one [Fintype V] [Fintype P] [Fintype Ω]
    {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P)
    (scen : ScenarioDistribution V Ω) (subPlan : ℕ → AllocationPlan V P)
    (hdel : ∀ j i : V, net.Reachable j i → net.shortestPathLength j i ≤ 1)
    (hs0 : ∀ k < K, ∀ i, 0 ≤ markovInitStock net breaks subPlan k i) :
    objPhi4 net scen 1 q (gluePlans breaks K subPlan) =
      ∑ k : Fin K, objPhi4 (net.withInitStock _ (hs0 k.1 k.2)) scen
        (breaks k.1) (subEnd breaks K k.1) (subPlan k.1) := by
  rw [objPhi4_eq_sum_unitExpectedNCD]
  have heq : ∑ i : V, unitExpectedNCD net scen 1 q (gluePlans breaks K subPlan) i =
      ∑ i : V, ∑ k : Fin K, unitExpectedNCD (net.withInitStock _ (hs0 k.1 k.2)) scen
        (breaks k.1) (subEnd breaks K k.1) (subPlan k.1) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [unitExpectedNCD_eq_sum_expectedPosNCD, sum_Icc_subperiods h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [unitExpectedNCD_eq_sum_expectedPosNCD, ← subperiod_def]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [expectedPosNCD_def, expectedPosNCD_def]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [posNonCoveredDemand_gluePlans_eq_of_delay_le_one h net scen.demand subPlan hdel k.2
      (hs0 k.1 k.2) i ht ω]
  rw [heq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (objPhi4_eq_sum_unitExpectedNCD (net.withInitStock _ (hs0 k.1 k.2)) scen
    (breaks k.1) (subEnd breaks K k.1) (subPlan k.1)).symm

/-- **Rolling-horizon subperiod upper bound for `Φ₁`**: global `objPhi1` of `gluePlans` is bounded
above by the sum of the Markovian subproblem `objPhi1` values. -/
theorem objPhi1_gluePlans_le_sum [Fintype V] [Fintype P] [Fintype Ω]
    {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P)
    (scen : ScenarioDistribution V Ω) (subPlan : ℕ → AllocationPlan V P)
    (hs0 : ∀ k < K, ∀ i, 0 ≤ markovInitStock net breaks subPlan k i) :
    objPhi1 net scen 1 q (gluePlans breaks K subPlan) ≤
      ∑ k : Fin K, objPhi1 (net.withInitStock _ (hs0 k.1 k.2)) scen
        (breaks k.1) (subEnd breaks K k.1) (subPlan k.1) := by
  rw [objPhi1_def]
  refine finsetMax_le (Finset.sum_nonneg fun k _ ↦ objPhi1_nonneg _ _ _ _ _) fun i _ ↦ ?_
  refine (subperiod_unitExpectedNCD_le h net scen subPlan hs0 i).trans (Finset.sum_le_sum ?_)
  intro k _
  rw [objPhi1_def]
  exact le_finsetMax
    (unitExpectedNCD (net.withInitStock _ (hs0 k.1 k.2)) scen (breaks k.1) (subEnd breaks K k.1)
      (subPlan k.1))
    (Finset.mem_univ i)

/-- **Rolling-horizon subperiod upper bound for `Φ₂`**: global `objPhi2` of `gluePlans` is bounded
above by the maximum over `k : Fin K` of the Markovian subproblem `objPhi2` values. -/
theorem objPhi2_gluePlans_le_finsetMax [Fintype V] [Fintype P] [Fintype Ω]
    {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks) (net : SupplyNetwork V P)
    (scen : ScenarioDistribution V Ω) (subPlan : ℕ → AllocationPlan V P)
    (hs0 : ∀ k < K, ∀ i, 0 ≤ markovInitStock net breaks subPlan k i) :
    objPhi2 net scen 1 q (gluePlans breaks K subPlan) ≤
      finsetMax Finset.univ fun k : Fin K ↦
        objPhi2 (net.withInitStock _ (hs0 k.1 k.2)) scen
          (breaks k.1) (subEnd breaks K k.1) (subPlan k.1) := by
  rw [objPhi2_def]
  let rhs := finsetMax Finset.univ fun k : Fin K ↦
    objPhi2 (net.withInitStock _ (hs0 k.1 k.2)) scen
      (breaks k.1) (subEnd breaks K k.1) (subPlan k.1)
  have hrhs : 0 ≤ rhs := finsetMax_nonneg fun k _ ↦ objPhi2_nonneg _ _ _ _ _
  refine finsetMax_le hrhs fun i _ ↦ finsetMax_le hrhs fun t ht ↦ ?_
  obtain ⟨k, ⟨hk, hmem⟩, _⟩ := exists_unique_subperiod_mem h ht
  let kf : Fin K := ⟨k, hk⟩
  let netk := net.withInitStock _ (hs0 kf.1 kf.2)
  have hexp := expectedPosNCD_gluePlans_le h net scen subPlan kf.2 (hs0 kf.1 kf.2) i hmem
  have hmem' : t ∈ Finset.Icc (breaks kf.1) (subEnd breaks K kf.1) := by
    rwa [← subperiod_def]
  have hsub2 : expectedPosNCD netk scen (breaks kf.1) (subPlan kf.1) i t ≤
      objPhi2 netk scen (breaks kf.1) (subEnd breaks K kf.1) (subPlan kf.1) := by
    rw [objPhi2_def]
    exact (le_finsetMax (expectedPosNCD netk scen (breaks kf.1) (subPlan kf.1) i) hmem').trans
      (le_finsetMax (fun i' ↦ finsetMax (Finset.Icc (breaks kf.1) (subEnd breaks K kf.1))
        (expectedPosNCD netk scen (breaks kf.1) (subPlan kf.1) i'))
        (Finset.mem_univ i))
  exact (hexp.trans hsub2).trans (le_finsetMax (fun k' : Fin K ↦
    objPhi2 (net.withInitStock _ (hs0 k'.1 k'.2)) scen
      (breaks k'.1) (subEnd breaks K k'.1) (subPlan k'.1))
    (Finset.mem_univ kf))

/-- **Rolling-horizon subperiod upper bound for `Φ₃`**: global `objPhi3` of `gluePlans` is bounded
above by the sum of the Markovian subproblem `objPhi3` values. -/
theorem objPhi3_gluePlans_le_sum [Fintype V] [Fintype P] [Fintype Ω] [Fintype R]
    (regions : R → Finset V) {q K : ℕ} {breaks : ℕ → ℕ} (h : IsHorizonBreaks q K breaks)
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (subPlan : ℕ → AllocationPlan V P)
    (hs0 : ∀ k < K, ∀ i, 0 ≤ markovInitStock net breaks subPlan k i) :
    objPhi3 regions net scen 1 q (gluePlans breaks K subPlan) ≤
      ∑ k : Fin K, objPhi3 regions (net.withInitStock _ (hs0 k.1 k.2)) scen
        (breaks k.1) (subEnd breaks K k.1) (subPlan k.1) := by
  rw [objPhi3_eq_max_sum_unitExpectedNCD]
  refine finsetMax_le (Finset.sum_nonneg fun k _ ↦ objPhi3_nonneg _ _ _ _ _ _) fun r _ ↦ ?_
  have hsum : ∑ i ∈ regions r, unitExpectedNCD net scen 1 q (gluePlans breaks K subPlan) i ≤
      ∑ i ∈ regions r, ∑ k : Fin K,
        unitExpectedNCD (net.withInitStock _ (hs0 k.1 k.2)) scen
          (breaks k.1) (subEnd breaks K k.1) (subPlan k.1) i :=
    Finset.sum_le_sum fun i _ ↦ subperiod_unitExpectedNCD_le h net scen subPlan hs0 i
  refine hsum.trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [objPhi3_eq_max_sum_unitExpectedNCD]
  exact le_finsetMax (f := fun r' : R ↦ ∑ i ∈ regions r',
    unitExpectedNCD (net.withInitStock _ (hs0 k.1 k.2)) scen
      (breaks k.1) (subEnd breaks K k.1) (subPlan k.1) i)
    (Finset.mem_univ r)

end UpperBounds

end Papers.arxiv_2012_02062
