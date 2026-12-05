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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Section 4 Rolling-Horizon Counterexamples and Errata Witnesses

Provides self-contained Lean counterexamples on genuine `SupplyNetwork` and `ScenarioDistribution`
instances (built on `completeWeightedDigraph` and `finTwoCompleteGraph`, satisfying every standing
assumption of the paper) demonstrating the four statement/proof discrepancies in Section 4
(`Algorithm 1` and Theorem 1) together with their repaired counterparts:

1. **Off-by-one terminal subperiod**: `literalSubEnd` (`T_k = [t_{k-1}, t_k - 1]`, `T_K^+ = T_K`)
   omits the final period `t_K = q`, so subproblem-feasible plans extended by `0` can violate
   `(C₄)` at `t = q` when `extraStock l q > 0`, whereas `subperiod` partitions `[1, q]`.
2. **Subperiod-boundary double-counting and stock identity typo**: literal Step 3 (`s_i^0(k) =
   S_i^{t_k} + R_i^{t_k} - D_i^{(t_k - 1)}`) double-counts boundary period `t_k` allocations
   against `[t_k, t_{k+1} - 1]`, rendering subsequent subproblems strictly infeasible under finite
   storage capacity `storageCap` (even when `(StochP)` is globally feasible); also notes the line
   413 typo `S_i^t + R_i^t - D_i^t` versus `S_i^t + R_i^t - D_i^{t-1}`.
3. **Cross-boundary in-transit shipments omitted**: subproblem trajectories `R_i^t(k)` summing
   only departures `t' ≥ t_{k-1}` omit shipments departing before `breaks k` and arriving
   inside `(breaks k, t]`, causing Markovian subproblem-feasible plans to violate global `(C₆)`.
4. **Finite storage capacities invalidate global feasibility even for `ℓ_{ji} ≤ 1`**: with unit
   transfer times (`inTransitArrivals = 0`) and finite capacities `a_i`, a globally feasible
   instance can have every `Φ₄`-optimal first-stage plan drive the second-stage subproblem
   `(StochP(T_2^+))` to strict infeasibility.

## Source correspondence

* `Redistribution_Arxiv.tex`, Section 4 (Algorithm 1, lines 353–424): subperiod definitions,
  Algorithm 1 Steps 1–3, and proof of Theorem 1.
* All four counterexamples correspond directly to the four Section 4 items documented in
  `README.md#formalization-notes`, and their repaired positive theorems appear in `Heuristic.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2012_02062

section CommonNetworks

/-- Two-unit unit-delay complete network on `Fin 2` (`ℓ_{ij} = 1` for `i ≠ j`). -/
noncomputable def finTwoUnitGraph : WeightedDigraph (Fin 2) :=
  completeWeightedDigraph (Fin 2) (fun _ _ ↦ 1) (fun _ _ _ ↦ zero_le_one)

private lemma finTwoUnitGraph_reachable (i j : Fin 2) : finTwoUnitGraph.Reachable i j :=
  completeWeightedDigraph_reachable _ _ i j

private lemma finTwoUnitGraph_outReachable (i : Fin 2) :
    finTwoUnitGraph.outReachable i = Finset.univ := by
  ext j
  simp only [WeightedDigraph.mem_outReachable, Finset.mem_univ, iff_true]
  exact finTwoUnitGraph_reachable i j

private lemma finTwoUnitGraph_inReachable (i : Fin 2) :
    finTwoUnitGraph.inReachable i = Finset.univ := by
  ext j
  simp only [WeightedDigraph.mem_inReachable, Finset.mem_univ, iff_true]
  exact finTwoUnitGraph_reachable j i

private lemma finTwoUnitGraph_spl (i j : Fin 2) :
    finTwoUnitGraph.shortestPathLength i j = if i = j then 0 else 1 :=
  completeWeightedDigraph_const_shortestPathLength zero_le_one i j

private lemma finTwoCompleteGraph_outReachable (i : Fin 2) :
    finTwoCompleteGraph.outReachable i = Finset.univ := by
  ext j
  simp only [WeightedDigraph.mem_outReachable, Finset.mem_univ, iff_true]
  exact completeWeightedDigraph_reachable _ _ i j

private lemma finTwoCompleteGraph_inReachable (i : Fin 2) :
    finTwoCompleteGraph.inReachable i = Finset.univ := by
  ext j
  simp only [WeightedDigraph.mem_inReachable, Finset.mem_univ, iff_true]
  exact completeWeightedDigraph_reachable _ _ j i

private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- Deterministic single-scenario distribution on `Fin 2 × Fin 1` with given demand `d`. -/
def detScenario (d : Fin 2 → ℕ → ℝ) (hd : ∀ i t, 0 ≤ d i t) :
    ScenarioDistribution (Fin 2) (Fin 1) where
  demand i t _ := d i t
  demand_nonneg i t _ := hd i t
  prob _ := 1
  prob_nonneg _ := zero_le_one
  sum_prob := by simp

@[simp]
lemma detScenario_demand (d : Fin 2 → ℕ → ℝ) (hd : ∀ i t, 0 ≤ d i t)
    (i : Fin 2) (t : ℕ) (ω : Fin 1) : (detScenario d hd).demand i t ω = d i t := rfl

@[simp]
lemma detScenario_prob (d : Fin 2 → ℕ → ℝ) (hd : ∀ i t, 0 ≤ d i t) (ω : Fin 1) :
    (detScenario d hd).prob ω = 1 := rfl

end CommonNetworks

/-! ### Erratum 1: Off-by-One Terminal Subperiod Omits `q` -/

section Erratum1TerminalPeriod

/-- Two-hospital unit-delay supply network (`q = 4`, `K = 2`, `extraStock 0 4 = 1`) illustrating
terminal-period omission. -/
noncomputable def ce1Net : SupplyNetwork (Fin 2) (Fin 1) where
  toWeightedDigraph := finTwoUnitGraph
  groupNodes _ := Finset.univ
  initStock _ := 0
  initStock_nonneg _ := le_rfl
  extraStock _ t := if t = 4 then 1 else 0
  maxLoads _ := (1 : ℝ)
  shareProp _ := 1
  shareProp_nonneg _ := zero_le_one
  shareProp_le_one _ := le_rfl
  maxDeliveryQty _ := 1
  maxDeliveryQty_nonneg _ := zero_le_one
  storageCap _ := ⊤

/-- Horizon breakpoints `[1, 3, 4]` for `ce1Net` (`q = 4`, `K = 2`). -/
def ce1Breaks (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = 1 then 3 else 4

private lemma ce1Breaks_valid : IsHorizonBreaks 4 2 ce1Breaks := by
  refine ⟨by decide, rfl, fun k hk ↦ ?_, rfl⟩
  interval_cases k <;> decide

/-- Zero-demand deterministic scenario used for `ce1Net`. -/
noncomputable def ce1Scen : ScenarioDistribution (Fin 2) (Fin 1) :=
  detScenario (fun _ _ ↦ 0) fun _ _ ↦ le_rfl

/-- Repaired subperiod plans on `ce1Net` allocating `extraStock 0 4 = 1` at `t = 4`. -/
def ce1RepairedSubPlan (k : ℕ) : AllocationPlan (Fin 2) (Fin 1) :=
  if k = 1 then
    { share := fun i _ t ↦ if i = 0 ∧ t = 4 then 1 else 0
      ship := fun _ _ _ ↦ 0
      load := fun _ _ _ ↦ 0 }
  else AllocationPlan.zero

/-- Off-by-one terminal subperiod counterexample: `IsHorizonBreaks 4 2 ce1Breaks` holds, yet
the union of `T_k = [breaks k, literalSubEnd breaks k]` omits `q = 4`, so `AllocationPlan.zero`
satisfies `(StochP)` on each interval `Icc (breaks k) (literalLookaheadEnd ce1Breaks 2 k)`
while failing global `(C₄)` and `IsGloballyFeasible` at `t = 4` (`0 ≠ 1`). Under `subperiod`,
`ce1RepairedSubPlan` satisfies both subproblems and glues into a globally feasible plan. -/
theorem literal_subperiod_omits_q_counterexample :
    IsHorizonBreaks 4 2 ce1Breaks ∧
      4 ∉ (Finset.range 2).biUnion (fun k ↦ Finset.Icc (ce1Breaks k) (literalSubEnd ce1Breaks k)) ∧
      (∀ k < 2, IsFeasiblePlan ce1Net ce1Scen.demand Finset.univ
        (ce1Breaks k) (literalLookaheadEnd ce1Breaks 2 k) AllocationPlan.zero) ∧
      ¬ IsGloballyFeasible ce1Net ce1Scen 4 AllocationPlan.zero ∧
      (Finset.range 2).biUnion (subperiod ce1Breaks 2) = Finset.Icc 1 4 ∧
      IsGloballyFeasible ce1Net ce1Scen 4 (gluePlans ce1Breaks 2 ce1RepairedSubPlan) := by
  have hnot : 4 ∉ (Finset.range 2).biUnion
      (fun k ↦ Finset.Icc (ce1Breaks k) (literalSubEnd ce1Breaks k)) := by
    intro hmem
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨k, hk, h4⟩
    rw [Finset.mem_range] at hk
    exact (literalSubperiod_not_mem_q ce1Breaks_valid).1 k hk h4
  have hQ1 : ∀ i : Fin 2, (0 : WithTop ℝ) ≤ ce1Net.maxLoads i :=
    fun _ ↦ WithTop.coe_le_coe.mpr zero_le_one
  have hlit_feas : ∀ k < 2, IsFeasiblePlan ce1Net ce1Scen.demand Finset.univ
      (ce1Breaks k) (literalLookaheadEnd ce1Breaks 2 k) AllocationPlan.zero := by
    intro k hk
    rw [isFeasiblePlan_of_isNoRedistribution _ _ _ _ _ AllocationPlan.isNoRedistribution_zero hQ1]
    refine ⟨fun l t ht ↦ ?_, fun _ _ i _ _ ↦ by simp [ce1Net]⟩
    have h4 : t ≠ 4 := by
      rw [Finset.mem_Icc, literalLookaheadEnd_def] at ht
      interval_cases k <;> simp [ce1Breaks] at ht <;> omega
    have hzero : (∑ i ∈ ce1Net.groupNodes l, (AllocationPlan.zero :
        AllocationPlan (Fin 2) (Fin 1)).share i l t) = 0 := by
      simp [ce1Net]
    rw [hzero]
    simp [ce1Net, h4]
  have hnot_glob : ¬ IsGloballyFeasible ce1Net ce1Scen 4 AllocationPlan.zero := by
    intro hglob
    have hc4 := hglob.c4 0 4 (by decide)
    have hzero : (∑ i ∈ ce1Net.groupNodes 0, (AllocationPlan.zero :
        AllocationPlan (Fin 2) (Fin 1)).share i 0 4) = 0 := by
      simp [ce1Net]
    rw [hzero] at hc4
    simp [ce1Net] at hc4
  have hrep_glob :
      IsGloballyFeasible ce1Net ce1Scen 4 (gluePlans ce1Breaks 2 ce1RepairedSubPlan) := by
    let hs0 :
        ∀ k < 2, ∀ i : Fin 2, 0 ≤ markovInitStock ce1Net ce1Breaks ce1RepairedSubPlan k i := by
      intro k hk i
      interval_cases k
      · rw [markovInitStock_zero]; exact ce1Net.initStock_nonneg i
      · rw [markovInitStock_succ]
        have h0 : cumStock ce1Net (ce1Breaks 0) (ce1RepairedSubPlan 0) i (ce1Breaks 1 - 1) = 0 := by
          rw [cumStock_def]; simp [ce1Net, ce1RepairedSubPlan]
        have hR : receivedFromInterval ce1Net (ce1Breaks 0) (ce1Breaks 1 - 1)
            (ce1RepairedSubPlan 0) i (ce1Breaks 1) = 0 := by
          rw [receivedFromInterval_def]; simp [ce1RepairedSubPlan]
        have hD :
            cumDelivered ce1Net (ce1Breaks 0) (ce1RepairedSubPlan 0) i (ce1Breaks 1 - 1) = 0 := by
          rw [cumDelivered_def]; simp [ce1RepairedSubPlan]
        rw [h0, hR, hD]
        simp [ce1Net]
    refine isGloballyFeasible_gluePlans_of_delay_le_one ce1Breaks_valid ce1RepairedSubPlan
      (fun j i _ ↦ by
        change finTwoUnitGraph.shortestPathLength j i ≤ 1
        rw [finTwoUnitGraph_spl]; split_ifs <;> norm_num)
      hs0 fun k hk ↦ ?_
    have hnr : (ce1RepairedSubPlan k).IsNoRedistribution := by
      dsimp [ce1RepairedSubPlan]
      split_ifs
      · exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
      · exact AllocationPlan.isNoRedistribution_zero
    have hQk : ∀ i : Fin 2,
        (0 : WithTop ℝ) ≤ (ce1Net.withInitStock _ (hs0 k hk)).maxLoads i :=
      fun _ ↦ WithTop.coe_le_coe.mpr zero_le_one
    rw [isFeasiblePlan_of_isNoRedistribution _ _ _ _ _ hnr hQk]
    refine ⟨fun l t ht ↦ ?_, fun _ _ i _ _ ↦ by simp [ce1Net]⟩
    change ∑ i ∈ Finset.univ, _ = _
    rw [Fin.sum_univ_two]
    interval_cases k
    · have hlt : t ≤ 3 := by
        rw [Finset.mem_Icc, lookaheadEnd_eq_breaks_succ hk] at ht
        simpa [ce1Breaks] using ht.2
      have hne4 : t ≠ 4 := by omega
      simp [ce1Net, ce1RepairedSubPlan, hne4]
    · by_cases ht4 : t = 4 <;> simp [ce1Net, ce1RepairedSubPlan, ht4]
  exact ⟨ce1Breaks_valid, hnot, hlit_feas, hnot_glob, biUnion_subperiod_eq_Icc ce1Breaks_valid,
    hrep_glob⟩

end Erratum1TerminalPeriod

/-! ### Erratum 2: Subperiod-Boundary Double-Counting and Line-413 Stock Identity Typo -/

section Erratum2BoundaryDoubleCounting

/-- Inclusive boundary carry-over stock `S_i^{t_k} + R_i^{t_k} - D_i^{(t_k - 1)}` evaluated at
the break period `t_k = breaks k` (which also belongs to `T_{k+1}`). -/
noncomputable def literalStep3InitStock {V P : Type*} [Fintype V] [Fintype P]
    (net : SupplyNetwork V P) (breaks : ℕ → ℕ) (k : ℕ) (plan : AllocationPlan V P)
    (i : V) : ℝ :=
  cumStock net 1 plan i (breaks k) + cumReceived net 1 plan i (breaks k) -
    prevDelivered net 1 plan i (breaks k)

/-- Supply network (`q = 3`, `K = 2`, `breaks = [1, 2, 3]`, `extraStock 0 2 = 2`,
`storageCap = (1, 2)`) where `(StochP)` and repaired `markovInitStock` carry-over are feasible,
yet inclusive boundary double-counting renders subproblem 2 strictly infeasible for every
feasible subproblem-1 plan. -/
noncomputable def ce2Net : SupplyNetwork (Fin 2) (Fin 1) where
  toWeightedDigraph := finTwoUnitGraph
  groupNodes _ := Finset.univ
  initStock _ := 0
  initStock_nonneg _ := le_rfl
  extraStock _ t := if t = 2 then 2 else 0
  maxLoads _ := (1 : ℝ)
  shareProp _ := 1
  shareProp_nonneg _ := zero_le_one
  shareProp_le_one _ := le_rfl
  maxDeliveryQty _ := 5
  maxDeliveryQty_nonneg _ := by norm_num
  storageCap i := if i = 0 then (1 : ℝ) else (2 : ℝ)

/-- Horizon breakpoints `[1, 2, 3]` for the boundary double-counting, in-transit arrival, and
bounded-storage counterexamples (`q = 3`, `K = 2`). -/
def ce2Breaks (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = 1 then 2 else 3

private lemma ce2Breaks_valid : IsHorizonBreaks 3 2 ce2Breaks := by
  refine ⟨by decide, rfl, fun k hk ↦ ?_, rfl⟩
  interval_cases k <;> decide

/-- Zero-demand deterministic scenario used in the boundary double-counting counterexample. -/
noncomputable def ce2Scen : ScenarioDistribution (Fin 2) (Fin 1) :=
  detScenario (fun _ _ ↦ 0) fun _ _ ↦ le_rfl

/-- Repaired subplans for `ce2Net`: each subproblem receives one of the two period-`2` extra stock
units via `subPlan 0` / `subPlan 1`, avoiding boundary double-counting. -/
def ce2SubPlan (k : ℕ) : AllocationPlan (Fin 2) (Fin 1) :=
  if k = 1 then
    { share := fun _ _ t ↦ if t = 2 then 1 else 0
      ship := fun _ _ _ ↦ 0
      load := fun _ _ _ ↦ 0 }
  else
    { share := fun _ _ t ↦ if t = 2 then 1 else 0
      ship := fun _ _ _ ↦ 0
      load := fun _ _ _ ↦ 0 }

/-- Plan with a single delivery `ship 0 1 2 = 1` separating `preDemandStock` from
`cumStock + cumReceived - cumDelivered`. -/
def ce2TypoShipPlan : AllocationPlan (Fin 2) (Fin 1) where
  share _ _ _ := 0
  ship i j t := if i = 0 ∧ j = 1 ∧ t = 2 then 1 else 0
  load i j t := if i = 0 ∧ j = 1 ∧ t = 2 then 1 else 0

private lemma ce2Net_outReachable (i : Fin 2) : ce2Net.outReachable i = Finset.univ :=
  finTwoUnitGraph_outReachable i

private lemma ce2Net_inReachable (i : Fin 2) : ce2Net.inReachable i = Finset.univ :=
  finTwoUnitGraph_inReachable i

private lemma ce2Net_spl (i j : Fin 2) :
    ce2Net.shortestPathLength i j = if i = j then 0 else 1 :=
  finTwoUnitGraph_spl i j

private lemma ce2Net_storageCap_zero : ce2Net.storageCap 0 = ((1 : ℝ) : WithTop ℝ) := rfl

private lemma ce2Net_storageCap_one : ce2Net.storageCap 1 = ((2 : ℝ) : WithTop ℝ) := rfl

private lemma ce2Repaired_globallyFeasible :
    IsGloballyFeasible ce2Net ce2Scen 3 (gluePlans ce2Breaks 2 ce2SubPlan) := by
  have hmk : ∀ k < 2, ∀ i : Fin 2, markovInitStock ce2Net ce2Breaks ce2SubPlan k i = 0 := by
    intro k hk i
    interval_cases k
    · rfl
    · rw [markovInitStock_succ]
      have hS : cumStock ce2Net (ce2Breaks 0) (ce2SubPlan 0) i (ce2Breaks 1 - 1) = 0 := by
        rw [cumStock_def]; simp [ce2Net, ce2SubPlan, ce2Breaks]
      have hR : receivedFromInterval ce2Net (ce2Breaks 0) (ce2Breaks 1 - 1) (ce2SubPlan 0) i
          (ce2Breaks 1) = 0 := by
        rw [receivedFromInterval_def]; simp [ce2SubPlan]
      have hD : cumDelivered ce2Net (ce2Breaks 0) (ce2SubPlan 0) i (ce2Breaks 1 - 1) = 0 := by
        rw [cumDelivered_def]; simp [ce2SubPlan]
      rw [hS, hR, hD]; simp [ce2Net]
  have hs0 : ∀ k < 2, ∀ i : Fin 2, 0 ≤ markovInitStock ce2Net ce2Breaks ce2SubPlan k i :=
    fun k hk i ↦ by rw [hmk k hk i]
  refine isGloballyFeasible_gluePlans_of_delay_le_one ce2Breaks_valid ce2SubPlan
    (fun j i _ ↦ by rw [ce2Net_spl]; split_ifs <;> norm_num)
    hs0 fun k hk ↦ ?_
  have hnr : (ce2SubPlan k).IsNoRedistribution := by
    dsimp [ce2SubPlan]; split_ifs <;> exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hQk : ∀ i : Fin 2,
      (0 : WithTop ℝ) ≤ (ce2Net.withInitStock _ (hs0 k hk)).maxLoads i :=
    fun _ ↦ WithTop.coe_le_coe.mpr zero_le_one
  rw [isFeasiblePlan_of_isNoRedistribution _ _ _ _ _ hnr hQk]
  refine ⟨fun l t ht ↦ ?_, fun _ _ i t ht ↦ ?_⟩
  · fin_cases l
    change ∑ i ∈ Finset.univ, _ = _
    rw [Fin.sum_univ_two, SupplyNetwork.withInitStock_extraStock]
    by_cases hk1 : k = 1 <;> by_cases ht2 : t = 2 <;> simp [ce2Net, ce2SubPlan, hk1, ht2]
  · have hs0_eq : markovInitStock ce2Net ce2Breaks ce2SubPlan k i = 0 := hmk k hk i
    have hS_le : cumStock (ce2Net.withInitStock _ (hs0 k hk)) (ce2Breaks k)
        (ce2SubPlan k) i t ≤ 1 := by
      rw [cumStock_withInitStock, cumStock_def, hs0_eq]
      have ht_le : t ≤ 3 := by
        rw [Finset.mem_Icc, lookaheadEnd_eq_breaks_succ hk] at ht
        have ht2 := ht.2
        interval_cases k <;> simp [ce2Breaks] at ht2 <;> omega
      have hIcc1 : Finset.Icc (ce2Breaks k) t ⊆ Finset.Icc 1 3 :=
        Finset.Icc_subset_Icc (ce2Breaks_valid.one_le_breaks hk.le) ht_le
      have hsum_le : (∑ t' ∈ Finset.Icc (ce2Breaks k) t, ((ce2SubPlan k).share i 0 t' : ℝ)) ≤
          1 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hIcc1 fun _ _ _ ↦
          Nat.cast_nonneg _).trans ?_
        rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
        by_cases hk1 : k = 1 <;> simp [ce2SubPlan, hk1]
      have hfil : @Finset.filter (Fin 1) (fun l ↦ i ∈ ce2Net.groupNodes l)
          (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ := by
        ext l; simp [ce2Net]
      rw [hfil, Fin.sum_univ_one]
      simpa [ce2Net] using hsum_le
    have hR0 : cumReceived (ce2Net.withInitStock _ (hs0 k hk)) (ce2Breaks k) (ce2SubPlan k) i t =
        0 := by
      rw [cumReceived_withInitStock, cumReceived_eq_zero_of_isNoRedistribution _ _ hnr]
    have hP0 :
        prevDelivered (ce2Net.withInitStock _ (hs0 k hk)) (ce2Breaks k) (ce2SubPlan k) i t =
          0 := by
      rw [prevDelivered_withInitStock, prevDelivered_eq_zero_of_isNoRedistribution _ _ hnr]
    have hex_le : excess (ce2Net.withInitStock _ (hs0 k hk)) ce2Scen.demand (ce2Breaks k)
        (ce2SubPlan k) i t 0 ≤ 1 := by
      rw [excess_le_iff]
      refine ⟨zero_le_one, ?_⟩
      rw [preDemandStock_def, hR0, hP0]
      have hd0 : ce2Scen.demand i t 0 = 0 := rfl
      linarith
    rcases fin2_cases i with rfl | rfl <;> rw [SupplyNetwork.withInitStock_storageCap]
    · rw [ce2Net_storageCap_zero, WithTop.coe_le_coe]; exact hex_le
    · rw [ce2Net_storageCap_one, WithTop.coe_le_coe]; exact hex_le.trans (by norm_num)

private lemma ce2_firstStage_step3_sum_eq_two (p₁ : AllocationPlan (Fin 2) (Fin 1))
    (hp₁ : IsFeasiblePlan ce2Net ce2Scen.demand Finset.univ (ce2Breaks 0) (ce2Breaks 1) p₁) :
    ∑ i : Fin 2, literalStep3InitStock ce2Net ce2Breaks 1 p₁ i = 2 := by
  have hpre1 : ∀ i : Fin 2, preDemandStock ce2Net 1 p₁ i 1 = 0 := by
    intro i
    rw [preDemandStock_def, prevDelivered_start ce2Net le_rfl, sub_zero]
    have hS0 : cumStock ce2Net 1 p₁ i 1 = 0 := by
      rw [cumStock_def]
      have hfil : @Finset.filter (Fin 1) (fun l ↦ i ∈ ce2Net.groupNodes l)
          (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ := by
        ext l; simp [ce2Net]
      rw [hfil, Fin.sum_univ_one, Finset.Icc_self, Finset.sum_singleton]
      have hc4 := hp₁.c4 0 1 (by decide)
      change ∑ i' ∈ Finset.univ, p₁.share i' 0 1 = 0 at hc4
      have h0 : p₁.share i 0 1 = 0 := by
        have := Finset.single_le_sum (f := fun i' ↦ p₁.share i' 0 1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      simp [ce2Net, h0]
    have hR0 : cumReceived ce2Net 1 p₁ i 1 = 0 := by
      rw [cumReceived_def]
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun t' ht' ↦ ?_
      have ht'_mem := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp ht'
      have ht'1 : t' = 1 := by have := Finset.mem_Icc.mp ht'_mem.1; omega
      subst ht'1
      by_cases hji : j = i
      · subst hji
        rw [self_ship_eq_zero hp₁.c2 hp₁.c5 j (by decide), Nat.cast_zero]
      · exfalso
        have hspl : ce2Net.shortestPathLength j i = 1 := by
          rw [ce2Net_spl, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        linarith [ht'_mem.2]
    rw [hS0, hR0, add_zero]
  have hship1 : ∀ i j : Fin 2, p₁.ship i j 1 = 0 := by
    intro i j
    have hc1 := hp₁.c1 0 (Finset.mem_univ 0) i 1 (by decide)
    have hex1 : excess ce2Net ce2Scen.demand 1 p₁ i 1 0 = 0 := by
      rw [excess_def, hpre1 i]; simp [ce2Scen]
    rw [show ce2Breaks 0 = 1 from rfl, hex1, mul_zero, ce2Net_outReachable] at hc1
    have hsum0 : ∑ j' : Fin 2, (p₁.ship i j' 1 : ℝ) = 0 :=
      le_antisymm hc1 (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hj0 : (p₁.ship i j 1 : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.cast_nonneg _).mp hsum0 j (Finset.mem_univ j)
    exact Nat.cast_eq_zero.mp hj0
  have hb1 : ce2Breaks 1 = 2 := rfl
  have hS_sum : (∑ i : Fin 2, cumStock ce2Net 1 p₁ i 2) = 2 := by
    have hfil : ∀ i : Fin 2, @Finset.filter (Fin 1) (fun l ↦ i ∈ ce2Net.groupNodes l)
        (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ := fun i ↦ by
      ext l; simp [ce2Net]
    simp_rw [cumStock_def, hfil, Fin.sum_univ_one]
    have hc4_1 : ∑ i : Fin 2, p₁.share i 0 1 = 0 := hp₁.c4 0 1 (by decide)
    have hc4_2 : ∑ i : Fin 2, p₁.share i 0 2 = 2 := hp₁.c4 0 2 (by decide)
    rw [Fin.sum_univ_two, show Finset.Icc 1 2 = {1, 2} by decide]
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, ce2Net, zero_add]
    rw [Fin.sum_univ_two] at hc4_1 hc4_2
    exact_mod_cast show p₁.share 0 0 1 + p₁.share 0 0 2 + (p₁.share 1 0 1 + p₁.share 1 0 2) = 2
      by omega
  have hR_zero : ∀ i : Fin 2, cumReceived ce2Net 1 p₁ i 2 = 0 := by
    intro i
    rw [cumReceived_def]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun t' ht' ↦ ?_
    have ht'_mem := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp ht'
    rcases Finset.mem_Icc.mp ht'_mem.1 with ⟨ht1, ht2⟩
    interval_cases t'
    · rw [hship1 j i, Nat.cast_zero]
    · by_cases hji : j = i
      · subst hji
        rw [self_ship_eq_zero hp₁.c2 hp₁.c5 j (by decide), Nat.cast_zero]
      · exfalso
        have hspl : ce2Net.shortestPathLength j i = 1 := by
          rw [ce2Net_spl, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        linarith [ht'_mem.2]
  have hP_zero : ∀ i : Fin 2, prevDelivered ce2Net 1 p₁ i 2 = 0 := by
    intro i
    rw [prevDelivered_def, show Finset.Icc 1 (2 - 1) = {1} by decide]
    simp_rw [Finset.sum_singleton]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hship1 i j, Nat.cast_zero]
  simp_rw [literalStep3InitStock, hb1, hR_zero, hP_zero, add_zero, sub_zero]
  exact hS_sum

private lemma ce2Literal_infeasible_of_feasible (p₁ : AllocationPlan (Fin 2) (Fin 1))
    (hp₁ : IsFeasiblePlan ce2Net ce2Scen.demand Finset.univ (ce2Breaks 0) (ce2Breaks 1) p₁)
    (hs0 : ∀ i, 0 ≤ literalStep3InitStock ce2Net ce2Breaks 1 p₁ i) :
    (¬ ∃ p₂, IsFeasiblePlan (ce2Net.withInitStock _ hs0) ce2Scen.demand Finset.univ
      (ce2Breaks 1) (ce2Breaks 2) p₂) ∧
      ∑ i : Fin 2, preDemandStock (ce2Net.withInitStock _ hs0) 2 p₁ i 2 ≠
        ∑ i : Fin 2, preDemandStock ce2Net 1 p₁ i 2 := by
  have hs0_sum := ce2_firstStage_step3_sum_eq_two p₁ hp₁
  refine ⟨?_, ?_⟩
  · rintro ⟨p₂, hp₂⟩
    have hc4_2 : (∑ i : Fin 2, (p₂.share i 0 2 : ℝ)) = 2 := by
      exact_mod_cast hp₂.c4 0 2 (by decide)
    have hpre_ge : ∀ i : Fin 2, literalStep3InitStock ce2Net ce2Breaks 1 p₁ i +
        (p₂.share i 0 2 : ℝ) ≤ preDemandStock (ce2Net.withInitStock _ hs0) 2 p₂ i 2 := by
      intro i
      rw [preDemandStock_def, prevDelivered_start _ (by decide), sub_zero,
        cumStock_withInitStock, cumStock_def]
      have hfil : @Finset.filter (Fin 1) (fun l ↦ i ∈ ce2Net.groupNodes l)
          (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ := by
        ext l; simp [ce2Net]
      rw [hfil, Fin.sum_univ_one, Finset.Icc_self, Finset.sum_singleton]
      linarith [cumReceived_nonneg (ce2Net.withInitStock _ hs0) 2 p₂ i 2]
    have hc6_0 := hp₂.c6 0 (Finset.mem_univ 0) 0 2 (by decide)
    have hc6_1 := hp₂.c6 0 (Finset.mem_univ 0) 1 2 (by decide)
    rw [show ce2Breaks 1 = 2 from rfl, SupplyNetwork.withInitStock_storageCap,
      ce2Net_storageCap_zero, WithTop.coe_le_coe, excess_le_iff] at hc6_0
    rw [show ce2Breaks 1 = 2 from rfl, SupplyNetwork.withInitStock_storageCap,
      ce2Net_storageCap_one, WithTop.coe_le_coe, excess_le_iff] at hc6_1
    have hsum_pre : ∑ i : Fin 2, preDemandStock (ce2Net.withInitStock _ hs0) 2 p₂ i 2 ≤ 3 := by
      rw [Fin.sum_univ_two]
      have hd0 : ce2Scen.demand 0 2 0 = 0 := rfl
      have hd1 : ce2Scen.demand 1 2 0 = 0 := rfl
      linarith [hc6_0.2, hc6_1.2]
    have hsum_lb : 4 ≤ ∑ i : Fin 2, preDemandStock (ce2Net.withInitStock _ hs0) 2 p₂ i 2 := by
      calc (4 : ℝ) = 2 + 2 := by norm_num
        _ = (∑ i : Fin 2, literalStep3InitStock ce2Net ce2Breaks 1 p₁ i) +
            ∑ i : Fin 2, (p₂.share i 0 2 : ℝ) := by rw [hs0_sum, hc4_2]
        _ = ∑ i : Fin 2, (literalStep3InitStock ce2Net ce2Breaks 1 p₁ i +
            (p₂.share i 0 2 : ℝ)) := by rw [Finset.sum_add_distrib]
        _ ≤ ∑ i : Fin 2, preDemandStock (ce2Net.withInitStock _ hs0) 2 p₂ i 2 :=
            Finset.sum_le_sum fun i _ ↦ hpre_ge i
    linarith
  · have hc4_2 : (∑ i : Fin 2, (p₁.share i 0 2 : ℝ)) = 2 := by
      exact_mod_cast hp₁.c4 0 2 (by decide)
    have hsub_ge : ∀ i : Fin 2, literalStep3InitStock ce2Net ce2Breaks 1 p₁ i +
        (p₁.share i 0 2 : ℝ) ≤ preDemandStock (ce2Net.withInitStock _ hs0) 2 p₁ i 2 := by
      intro i
      rw [preDemandStock_def, prevDelivered_start _ (by decide), sub_zero,
        cumStock_withInitStock, cumStock_def]
      have hfil : @Finset.filter (Fin 1) (fun l ↦ i ∈ ce2Net.groupNodes l)
          (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ := by
        ext l; simp [ce2Net]
      rw [hfil, Fin.sum_univ_one, Finset.Icc_self, Finset.sum_singleton]
      linarith [cumReceived_nonneg (ce2Net.withInitStock _ hs0) 2 p₁ i 2]
    have hsum_lhs : 4 ≤ ∑ i : Fin 2, preDemandStock (ce2Net.withInitStock _ hs0) 2 p₁ i 2 := by
      calc (4 : ℝ) = 2 + 2 := by norm_num
        _ = (∑ i : Fin 2, literalStep3InitStock ce2Net ce2Breaks 1 p₁ i) +
            ∑ i : Fin 2, (p₁.share i 0 2 : ℝ) := by rw [hs0_sum, hc4_2]
        _ = ∑ i : Fin 2, (literalStep3InitStock ce2Net ce2Breaks 1 p₁ i +
            (p₁.share i 0 2 : ℝ)) := by rw [Finset.sum_add_distrib]
        _ ≤ ∑ i : Fin 2, preDemandStock (ce2Net.withInitStock _ hs0) 2 p₁ i 2 :=
            Finset.sum_le_sum fun i _ ↦ hsub_ge i
    have hsum_rhs : ∑ i : Fin 2, preDemandStock ce2Net 1 p₁ i 2 = 2 := by
      have hsum_eq : ∀ i : Fin 2, preDemandStock ce2Net 1 p₁ i 2 =
          literalStep3InitStock ce2Net ce2Breaks 1 p₁ i := fun i ↦ by
        rw [preDemandStock_def, literalStep3InitStock]; rfl
      simp_rw [hsum_eq, hs0_sum]
    linarith

private lemma ce2TypoShipPlan_preDemandStock_ne :
    preDemandStock ce2Net 1 ce2TypoShipPlan 0 2 ≠
      cumStock ce2Net 1 ce2TypoShipPlan 0 2 + cumReceived ce2Net 1 ce2TypoShipPlan 0 2 -
        cumDelivered ce2Net 1 ce2TypoShipPlan 0 2 := by
  have hS0 : cumStock ce2Net 1 ce2TypoShipPlan 0 2 = 0 := by
    rw [cumStock_def]; simp [ce2Net, ce2TypoShipPlan]
  have hR0 : cumReceived ce2Net 1 ce2TypoShipPlan 0 2 = 0 := by
    rw [cumReceived_def]; simp [ce2TypoShipPlan]
  have hP0 : prevDelivered ce2Net 1 ce2TypoShipPlan 0 2 = 0 := by
    rw [prevDelivered_def, show Finset.Icc 1 (2 - 1) = {1} by decide]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Finset.sum_singleton]
    simp [ce2TypoShipPlan]
  have hD1 : cumDelivered ce2Net 1 ce2TypoShipPlan 0 2 = 1 := by
    rw [cumDelivered_def, show ce2Net.outReachable 0 = Finset.univ from
      finTwoUnitGraph_outReachable 0, Fin.sum_univ_two, show Finset.Icc 1 2 = {1, 2} by decide]
    simp [ce2TypoShipPlan]
  rw [preDemandStock_def, hS0, hR0, hP0, hD1]
  norm_num

/-- **Subperiod-boundary double-counting & stock-identity counterexample**:
on `ce2Net` (`q = 3`, `K = 2`, `breaks = [1, 2, 3]`, `extraStock 0 2 = 2`, `storageCap = (1, 2)`):
1. Global `(StochP)` is feasible and the rolling-horizon carry-over `markovInitStock` is feasible
   and glues into a globally feasible plan.
2. Yet for **every** feasible first-stage plan `p₁` on `T_1^+ = {1, 2}`, setting the second-stage
   initial stock to the inclusive formula `literalStep3InitStock ce2Net ce2Breaks 1 p₁`
   double-counts period-`2` shared stock and renders the second-stage subproblem `(StochP(T_2^+))`
   strictly infeasible (no feasible plan `p₂` exists).
3. Furthermore, at period `t = 2` of `ce2TypoShipPlan`, `preDemandStock ≠ cumStock + cumReceived -
   cumDelivered` (separating `D_i^{t-1}` from `D_i^t`). -/
theorem boundary_doubleCounting_counterexample :
    IsGloballyFeasible ce2Net ce2Scen 3 (gluePlans ce2Breaks 2 ce2SubPlan) ∧
      (∀ p₁, IsFeasiblePlan ce2Net ce2Scen.demand Finset.univ (ce2Breaks 0) (ce2Breaks 1) p₁ →
        ∀ (hs0 : ∀ i, 0 ≤ literalStep3InitStock ce2Net ce2Breaks 1 p₁ i),
          (¬ ∃ p₂, IsFeasiblePlan (ce2Net.withInitStock _ hs0) ce2Scen.demand Finset.univ
            (ce2Breaks 1) (ce2Breaks 2) p₂) ∧
          ∑ i : Fin 2, preDemandStock (ce2Net.withInitStock _ hs0) 2 p₁ i 2 ≠
            ∑ i : Fin 2, preDemandStock ce2Net 1 p₁ i 2) ∧
      preDemandStock ce2Net 1 ce2TypoShipPlan 0 2 ≠
        cumStock ce2Net 1 ce2TypoShipPlan 0 2 + cumReceived ce2Net 1 ce2TypoShipPlan 0 2 -
          cumDelivered ce2Net 1 ce2TypoShipPlan 0 2 :=
  ⟨ce2Repaired_globallyFeasible, ce2Literal_infeasible_of_feasible,
    ce2TypoShipPlan_preDemandStock_ne⟩

end Erratum2BoundaryDoubleCounting

/-! ### Erratum 3: Cross-Boundary In-Transit Arrivals Omitted from Subproblem `(C₆)` -/

section Erratum3InTransitOmitted

/-- Delay-`2`/`3` supply network on `finTwoCompleteGraph` (`ℓ_{01} = 2`, `ℓ_{10} = 3`, `q = 3`,
`K = 2`, `breaks = [1, 2, 3]`, `initStock = (3, 0)`, `storageCap = (⊤, 1)`). -/
noncomputable def ce3Net : SupplyNetwork (Fin 2) (Fin 1) where
  toWeightedDigraph := finTwoCompleteGraph
  groupNodes _ := Finset.univ
  initStock i := if i = 0 then 3 else 0
  initStock_nonneg i := by fin_cases i <;> norm_num
  extraStock _ _ := 0
  maxLoads _ := (1 : ℝ)
  shareProp _ := 1
  shareProp_nonneg _ := zero_le_one
  shareProp_le_one _ := le_rfl
  maxDeliveryQty _ := 3
  maxDeliveryQty_nonneg _ := by norm_num
  storageCap i := if i = 0 then ⊤ else (1 : ℝ)

private lemma ce3Net_outReachable (i : Fin 2) : ce3Net.outReachable i = Finset.univ :=
  finTwoCompleteGraph_outReachable i

private lemma ce3Net_inReachable (i : Fin 2) : ce3Net.inReachable i = Finset.univ :=
  finTwoCompleteGraph_inReachable i

private lemma ce3Net_spl_01 : ce3Net.shortestPathLength 0 1 = 2 :=
  finTwoCompleteGraph_spec.2.1

private lemma ce3Net_storageCap_one : ce3Net.storageCap 1 = ((1 : ℝ) : WithTop ℝ) := rfl

/-- Zero-demand deterministic scenario used in the cross-boundary in-transit counterexample. -/
noncomputable def ce3Scen : ScenarioDistribution (Fin 2) (Fin 1) :=
  detScenario (fun _ _ ↦ 0) fun _ _ ↦ le_rfl

/-- First-stage subplan shipping `2` units from unit `0` to unit `1` at `t = 1` (`ℓ_{01} = 2`),
while the second-stage subplan allocates `0`. -/
def ce3SubPlan (k : ℕ) : AllocationPlan (Fin 2) (Fin 1) :=
  if k = 0 then
    { share := fun _ _ _ ↦ 0
      ship := fun i j t ↦ if i = 0 ∧ j = 1 ∧ t = 1 then 2 else 0
      load := fun i j t ↦ if i = 0 ∧ j = 1 ∧ t = 1 then 1 else 0 }
  else AllocationPlan.zero

private lemma ce3_markovInitStock_one (i : Fin 2) :
    markovInitStock ce3Net ce2Breaks ce3SubPlan 1 i = if i = 0 then 1 else 0 := by
  rw [markovInitStock_succ]
  have hS : cumStock ce3Net 1 (ce3SubPlan 0) i 1 = ce3Net.initStock i := by
    rw [cumStock_def]; simp [ce3Net, ce3SubPlan]
  have hR : receivedFromInterval ce3Net 1 1 (ce3SubPlan 0) i 2 = 0 := by
    rw [receivedFromInterval_def, ce3Net_inReachable, Finset.Icc_self]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t' ht' ↦ ?_
    have hm := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp ht'
    have ht1 : t' = 1 := Finset.mem_singleton.mp hm.1
    subst ht1
    rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases i with rfl | rfl
    · simp [ce3SubPlan]
    · exfalso; have hle := hm.2; rw [ce3Net_spl_01] at hle; norm_num at hle
    · simp [ce3SubPlan]
    · simp [ce3SubPlan]
  have hD : cumDelivered ce3Net 1 (ce3SubPlan 0) i 1 = if i = 0 then 2 else 0 := by
    rw [cumDelivered_def, ce3Net_outReachable i, Fin.sum_univ_two, Finset.Icc_self,
      Finset.sum_singleton]
    rcases fin2_cases i with rfl | rfl <;> simp [ce3SubPlan]
  rw [markovInitStock_zero, show ce2Breaks 0 = 1 from rfl,
    show ce2Breaks 1 = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl, hS, hR, hD]
  rcases fin2_cases i with rfl | rfl <;> simp [ce3Net]; norm_num

private lemma ce3_markovInitStock_nonneg (k : ℕ) (hk : k < 2) (i : Fin 2) :
    0 ≤ markovInitStock ce3Net ce2Breaks ce3SubPlan k i := by
  interval_cases k
  · rw [markovInitStock_zero]; exact ce3Net.initStock_nonneg i
  · rw [ce3_markovInitStock_one i]; split_ifs <;> norm_num

private lemma ce3_subPlan0_feasible :
    IsFeasiblePlan ce3Net ce3Scen.demand Finset.univ 1 2 (ce3SubPlan 0) := by
  rw [isFeasiblePlan_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j _ t _; dsimp [ce3SubPlan]; split_ifs <;> decide
  · intro ω _ i t ht
    rw [ce3Net_outReachable i, Fin.sum_univ_two]
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    interval_cases t <;> rcases fin2_cases i with rfl | rfl
    · have hR : cumReceived ce3Net 1 (ce3SubPlan 0) 0 1 = 0 := by
        rw [cumReceived_def]; simp [ce3SubPlan]
      rw [excess_def, preDemandStock_def, cumStock_def, prevDelivered_start ce3Net le_rfl, hR]
      simp [ce3Net, ce3SubPlan, ce3Scen]; norm_num
    · simp [ce3SubPlan, mul_nonneg (ce3Net.shareProp_nonneg 1) (excess_nonneg ..)]
    · simp [ce3SubPlan, mul_nonneg (ce3Net.shareProp_nonneg 0) (excess_nonneg ..)]
    · simp [ce3SubPlan, mul_nonneg (ce3Net.shareProp_nonneg 1) (excess_nonneg ..)]
  · intro i j _ t _; dsimp [ce3Net, ce3SubPlan]; split_ifs <;> norm_num
  · intro i t _
    rw [ce3Net_outReachable i, Fin.sum_univ_two]
    change ((_ : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ)
    rw [WithTop.coe_le_coe]
    by_cases ht1 : t = 1 <;> fin_cases i <;> simp [ce3SubPlan, ht1]
  · intro l t _; dsimp [ce3Net, ce3SubPlan]; simp
  · intro i j r _ _ t _
    dsimp [ce3SubPlan]
    by_cases ht1 : t = 1 <;> fin_cases i <;> fin_cases j <;> fin_cases r <;> simp [ht1]
  · intro ω _ i t ht
    rcases fin2_cases i with rfl | rfl
    · exact le_top
    · have hS1 : cumStock ce3Net 1 (ce3SubPlan 0) 1 t = 0 := by
        rw [cumStock_def]; simp [ce3Net, ce3SubPlan]
      have hR1 : cumReceived ce3Net 1 (ce3SubPlan 0) 1 t = 0 := by
        rw [cumReceived_def, ce3Net_inReachable]
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t' ht' ↦ ?_
        have hm := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp ht'
        have hmem12 := Finset.mem_Icc.mp hm.1
        have htl2 : t ≤ 2 := (Finset.mem_Icc.mp ht).2
        rcases fin2_cases j with rfl | rfl
        · exfalso
          have ht1 : (1 : ℝ) ≤ t' := Nat.one_le_cast.mpr hmem12.1
          have hle_t : (t : ℝ) ≤ 2 := Nat.cast_le.mpr htl2
          have hle := hm.2
          rw [ce3Net_spl_01] at hle
          linarith
        · simp [ce3SubPlan]
      rw [ce3Net_storageCap_one, WithTop.coe_le_coe, excess_le_iff]
      refine ⟨zero_le_one, ?_⟩
      rw [preDemandStock_def, hS1, hR1]
      have hd0 : ce3Scen.demand 1 t ω = 0 := rfl
      linarith [prevDelivered_nonneg ce3Net 1 (ce3SubPlan 0) 1 t]

private lemma ce3_subPlan1_feasible
    (hs1 : ∀ i : Fin 2, 0 ≤ markovInitStock ce3Net ce2Breaks ce3SubPlan 1 i) :
    IsFeasiblePlan (ce3Net.withInitStock _ hs1) ce3Scen.demand Finset.univ 2 3 (ce3SubPlan 1) := by
  have hnr : (ce3SubPlan 1).IsNoRedistribution := AllocationPlan.isNoRedistribution_zero
  have hQ1 : ∀ i : Fin 2, (0 : WithTop ℝ) ≤ (ce3Net.withInitStock _ hs1).maxLoads i :=
    fun _ ↦ WithTop.coe_le_coe.mpr zero_le_one
  rw [isFeasiblePlan_of_isNoRedistribution _ _ _ _ _ hnr hQ1]
  refine ⟨fun l t _ ↦ by simp [ce3Net, ce3SubPlan], fun _ _ i t _ ↦ ?_⟩
  rcases fin2_cases i with rfl | rfl
  · exact le_top
  · have hS0 : cumStock (ce3Net.withInitStock _ hs1) 2 (ce3SubPlan 1) 1 t = 0 := by
      rw [cumStock_withInitStock, cumStock_def, ce3_markovInitStock_one 1]
      simp [ce3Net, ce3SubPlan]
    have hR0 := cumReceived_eq_zero_of_isNoRedistribution (ce3Net.withInitStock _ hs1) 2 hnr 1 t
    have hP0 := prevDelivered_eq_zero_of_isNoRedistribution (ce3Net.withInitStock _ hs1) 2 hnr 1 t
    rw [SupplyNetwork.withInitStock_storageCap, ce3Net_storageCap_one,
      WithTop.coe_le_coe, excess_le_iff]
    refine ⟨zero_le_one, ?_⟩
    rw [preDemandStock_def, hS0, hR0, hP0]
    simp [ce3Scen]

private lemma ce3_inTransitArrivals_eq :
    inTransitArrivals ce3Net ce2Breaks 1 (gluePlans ce2Breaks 2 ce3SubPlan) 1 3 = 2 := by
  rw [inTransitArrivals_def, ce3Net_inReachable, Fin.sum_univ_two,
    show ce2Breaks 1 = 2 from rfl, show Finset.Icc 1 (2 - 1) = {1} by decide]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · have hfil : @Finset.filter ℕ
        (fun t' ↦ ((2 : ℕ) : ℝ) < (t' : ℝ) + ce3Net.shortestPathLength 0 1 ∧
          (t' : ℝ) + ce3Net.shortestPathLength 0 1 ≤ ((3 : ℕ) : ℝ))
        (fun _ ↦ Classical.propDecidable _) {1} = {1} := by
      ext x
      rw [@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _, Finset.mem_singleton]
      constructor
      · intro hx; exact hx.1
      · rintro rfl; refine ⟨rfl, ?_⟩; rw [ce3Net_spl_01]; norm_num
    rw [hfil, Finset.sum_singleton,
      gluePlans_ship_of_mem ce2Breaks_valid ce3SubPlan (k := 0) (t := 1) (by decide)
        (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)]
    simp [ce3SubPlan]
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx1 : x = 1 := Finset.mem_singleton.mp
      ((@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hx).1
    subst hx1
    rw [gluePlans_ship_of_mem ce2Breaks_valid ce3SubPlan (k := 0) (t := 1) (by decide)
      (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)]
    simp [ce3SubPlan]

private lemma ce3_glued_not_globallyFeasible :
    ¬ IsGloballyFeasible ce3Net ce3Scen 3 (gluePlans ce2Breaks 2 ce3SubPlan) := by
  intro hglob
  have hc6 := hglob.c6 0 (Finset.mem_univ 0) 1 3 (by decide)
  have hpre := preDemandStock_gluePlans ce2Breaks_valid ce3Net ce3SubPlan
    (markovInitStock ce3Net ce2Breaks ce3SubPlan 1)
    (ce3_markovInitStock_nonneg 1 (by decide)) (k := 1) (by decide) 1
    (t := 3) (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
  have hhist1 : historyCarryOver ce3Net ce2Breaks 1 (gluePlans ce2Breaks 2 ce3SubPlan) 1 = 0 := by
    rw [historyCarryOver_def, show ce2Breaks 1 - 1 = 1 from rfl, show ce2Breaks 1 = 2 from rfl]
    have hS1 : cumStock ce3Net 1 (gluePlans ce2Breaks 2 ce3SubPlan) 1 1 = 0 := by
      rw [cumStock_def]
      have hsh1 : ∀ l : Fin 1, (gluePlans ce2Breaks 2 ce3SubPlan).share 1 l 1 = 0 := fun l ↦ by
        rw [gluePlans_share_of_mem ce2Breaks_valid ce3SubPlan (k := 0) (t := 1) (by decide)
          (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)]
        rfl
      have hsum : (∑ k ∈ @Finset.filter (Fin 1) (fun l ↦ (1 : Fin 2) ∈ ce3Net.groupNodes l)
          (fun _ ↦ Classical.propDecidable _) Finset.univ,
          ∑ t' ∈ Finset.Icc 1 1,
            ((gluePlans ce2Breaks 2 ce3SubPlan).share 1 k t' : ℝ)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [Finset.Icc_self, Finset.sum_singleton, hsh1 l, Nat.cast_zero]
      rw [hsum]; simp [ce3Net]
    have hR1 : receivedFromInterval ce3Net 1 1 (gluePlans ce2Breaks 2 ce3SubPlan) 1 2 = 0 := by
      rw [receivedFromInterval_def, ce3Net_inReachable, Finset.Icc_self]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t' ht' ↦ ?_
      have hm := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp ht'
      have ht1 : t' = 1 := Finset.mem_singleton.mp hm.1
      subst ht1
      rw [gluePlans_ship_of_mem ce2Breaks_valid ce3SubPlan (k := 0) (t := 1) (by decide)
        (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)]
      rcases fin2_cases j with rfl | rfl
      · exfalso; have hle := hm.2; rw [ce3Net_spl_01] at hle; norm_num at hle
      · simp [ce3SubPlan]
    have hD1 : cumDelivered ce3Net 1 (gluePlans ce2Breaks 2 ce3SubPlan) 1 1 = 0 := by
      rw [cumDelivered_def, ce3Net_outReachable]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Finset.Icc_self, Finset.sum_singleton,
        gluePlans_ship_of_mem ce2Breaks_valid ce3SubPlan (k := 0) (t := 1) (by decide)
          (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)]
      simp [ce3SubPlan]
    rw [hS1, hR1, hD1]; norm_num
  have hS0 : cumStock (ce3Net.withInitStock _ (ce3_markovInitStock_nonneg 1 (by decide))) 2
      (ce3SubPlan 1) 1 3 = 0 := by
    rw [cumStock_withInitStock, cumStock_def, ce3_markovInitStock_one 1]
    simp [ce3Net, ce3SubPlan]
  have hnr1 : (ce3SubPlan 1).IsNoRedistribution := AllocationPlan.isNoRedistribution_zero
  have hR0 := cumReceived_eq_zero_of_isNoRedistribution
    (ce3Net.withInitStock _ (ce3_markovInitStock_nonneg 1 (by decide))) 2 hnr1 1 3
  have hP0 := prevDelivered_eq_zero_of_isNoRedistribution
    (ce3Net.withInitStock _ (ce3_markovInitStock_nonneg 1 (by decide))) 2 hnr1 1 3
  have hpre_val : preDemandStock ce3Net 1 (gluePlans ce2Breaks 2 ce3SubPlan) 1 3 = 2 := by
    rw [hpre, show ce2Breaks 1 = 2 from rfl, hhist1, ce3_markovInitStock_one 1,
      ce3_inTransitArrivals_eq, preDemandStock_def, hS0, hR0, hP0]
    norm_num
  rw [ce3Net_storageCap_one, WithTop.coe_le_coe, excess_def, hpre_val] at hc6
  norm_num [ce3Scen] at hc6

/-- **Cross-boundary in-transit shipment counterexample (`ℓ_{01} = 2`)**:
on `finTwoCompleteGraph`, `ce3SubPlan 0` and `ce3SubPlan 1` are both feasible for their
respective Markovian subproblems `(StochP(T_k^+))`, yet `gluePlans ce2Breaks 2 ce3SubPlan` violates
global `(C₆)` at `(i = 1, t = 3)` (`excess = 2 > 1 = storageCap 1`) because `ce3SubPlan 0`'s
departure at `t' = 1` arrives at `t = 3` (`inTransitArrivals = 2 > 0`), which is excluded from
`subPlan 1`'s subproblem trajectory `R_1^3(2)`. -/
theorem inTransit_crossBoundary_omitted_counterexample :
    (∃ hs0 : ∀ k < 2, ∀ i : Fin 2, 0 ≤ markovInitStock ce3Net ce2Breaks ce3SubPlan k i,
      ∀ (k : ℕ) (hk : k < 2),
        IsFeasiblePlan (ce3Net.withInitStock _ (hs0 k hk)) ce3Scen.demand Finset.univ
          (ce2Breaks k) (lookaheadEnd ce2Breaks 2 k) (ce3SubPlan k)) ∧
      inTransitArrivals ce3Net ce2Breaks 1 (gluePlans ce2Breaks 2 ce3SubPlan) 1 3 = 2 ∧
      ¬ IsGloballyFeasible ce3Net ce3Scen 3 (gluePlans ce2Breaks 2 ce3SubPlan) := by
  refine ⟨⟨ce3_markovInitStock_nonneg, fun k hk ↦ ?_⟩, ce3_inTransitArrivals_eq,
    ce3_glued_not_globallyFeasible⟩
  interval_cases k
  · have hnet : ce3Net.withInitStock _ (ce3_markovInitStock_nonneg 0 hk) = ce3Net := by
      ext i <;> rfl
    rw [hnet, lookaheadEnd_eq_breaks_succ hk, show ce2Breaks 0 = 1 from rfl,
      show ce2Breaks 1 = 2 from rfl]
    exact ce3_subPlan0_feasible
  · rw [lookaheadEnd_eq_breaks_succ hk, show ce2Breaks 1 = 2 from rfl,
      show ce2Breaks 2 = 3 from rfl]
    exact ce3_subPlan1_feasible (ce3_markovInitStock_nonneg 1 hk)

end Erratum3InTransitOmitted

/-! ### Erratum 4: Finite Storage Capacity Invalidates Theorem 1 Even for `ℓ_{ji} ≤ 1` -/

section Erratum4BoundedStorage

/-- Unit-delay network on `finTwoUnitGraph` (`ℓ_{01} = ℓ_{10} = 1`, `q = 3`, `K = 2`,
`breaks = [1, 2, 3]`, `initStock = (5, 0)`, `storageCap = (5, 2)`). -/
noncomputable def ce4Net : SupplyNetwork (Fin 2) (Fin 1) where
  toWeightedDigraph := finTwoUnitGraph
  groupNodes _ := Finset.univ
  initStock i := if i = 0 then 5 else 0
  initStock_nonneg i := by fin_cases i <;> norm_num
  extraStock _ _ := 0
  maxLoads _ := (1 : ℝ)
  shareProp i := if i = 0 then 1 else 0.5
  shareProp_nonneg i := by fin_cases i <;> norm_num
  shareProp_le_one i := by fin_cases i <;> norm_num
  maxDeliveryQty _ := 5
  maxDeliveryQty_nonneg _ := by norm_num
  storageCap i := if i = 0 then (5 : ℝ) else (2 : ℝ)

private lemma ce4Net_outReachable (i : Fin 2) : ce4Net.outReachable i = Finset.univ :=
  finTwoUnitGraph_outReachable i

private lemma ce4Net_inReachable (i : Fin 2) : ce4Net.inReachable i = Finset.univ :=
  finTwoUnitGraph_inReachable i

private lemma ce4Net_spl_01 : ce4Net.shortestPathLength 0 1 = 1 := by
  change finTwoUnitGraph.shortestPathLength 0 1 = 1
  rw [finTwoUnitGraph_spl]; simp

private lemma ce4Net_spl_10 : ce4Net.shortestPathLength 1 0 = 1 := by
  change finTwoUnitGraph.shortestPathLength 1 0 = 1
  rw [finTwoUnitGraph_spl]; simp

private lemma ce4Net_storageCap_zero : ce4Net.storageCap 0 = ((5 : ℝ) : WithTop ℝ) := rfl

private lemma ce4Net_storageCap_one : ce4Net.storageCap 1 = ((2 : ℝ) : WithTop ℝ) := rfl

/-- Deterministic demand profile where node `1` requires `5` units at period `2`, zero
elsewhere. -/
def ce4Demand (i : Fin 2) (t : ℕ) : ℝ :=
  if i = 1 ∧ t = 2 then 5 else 0

/-- Deterministic scenario distribution built from `ce4Demand`. -/
noncomputable def ce4Scen : ScenarioDistribution (Fin 2) (Fin 1) :=
  detScenario ce4Demand fun _ _ ↦ by dsimp [ce4Demand]; split_ifs <;> norm_num

@[simp]
private lemma ce4Scen_demand (i : Fin 2) (t : ℕ) (ω : Fin 1) :
    ce4Scen.demand i t ω = ce4Demand i t := rfl

@[simp]
private lemma ce4Scen_prob (ω : Fin 1) : ce4Scen.prob ω = 1 := rfl

/-- First-stage plan shipping all `5` units from node `0` to node `1` at `t = 1` (achieving
`objPhi4 = 0` on `T_1^+ = [1, 2]`). -/
def ce4OptSub1 : AllocationPlan (Fin 2) (Fin 1) where
  share _ _ _ := 0
  ship i j t := if i = 0 ∧ j = 1 ∧ t = 1 then 5 else 0
  load i j t := if i = 0 ∧ j = 1 ∧ t = 1 then 1 else 0

private lemma ce4_cumReceived_1_2 (p : AllocationPlan (Fin 2) (Fin 1))
    (hself : ∀ t ∈ Finset.Icc 1 2, p.ship 1 1 t = 0) :
    cumReceived ce4Net 1 p 1 2 = (p.ship 0 1 1 : ℝ) := by
  rw [cumReceived_def, ce4Net_inReachable, Fin.sum_univ_two]
  simp only [Nat.cast_ofNat]
  have h0 : (∑ t' ∈ @Finset.filter ℕ
      (fun t' ↦ (t' : ℝ) + ce4Net.shortestPathLength 0 1 ≤ (2 : ℝ))
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 2), (p.ship 0 1 t' : ℝ)) =
      (p.ship 0 1 1 : ℝ) := by
    have hfil : @Finset.filter ℕ
        (fun t' ↦ (t' : ℝ) + ce4Net.shortestPathLength 0 1 ≤ (2 : ℝ))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 2) = {1} := by
      ext x
      rw [@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _, Finset.mem_Icc,
        Finset.mem_singleton, ce4Net_spl_01]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hle⟩
        have : x ≤ 1 := by exact_mod_cast (by linarith : (x : ℝ) ≤ 1)
        omega
      · rintro rfl; refine ⟨⟨le_rfl, by decide⟩, by norm_num⟩
    rw [hfil, Finset.sum_singleton]
  have h11 : (∑ t' ∈ @Finset.filter ℕ
      (fun t' ↦ (t' : ℝ) + ce4Net.shortestPathLength 1 1 ≤ (2 : ℝ))
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 2), (p.ship 1 1 t' : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hm := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hx
    rw [hself x hm.1, Nat.cast_zero]
  rw [h0, h11, add_zero]

private lemma ce4_cumReceived_1_1 (p : AllocationPlan (Fin 2) (Fin 1))
    (hc2 : ConstraintC2 ce4Net 1 2 p) (hc5 : ConstraintC5 ce4Net 1 2 p) :
    cumReceived ce4Net 1 p 1 1 = 0 := by
  rw [cumReceived_def, ce4Net_inReachable, Fin.sum_univ_two, Finset.Icc_self]
  simp only [Nat.cast_one]
  have h01 : (∑ t' ∈ @Finset.filter ℕ
      (fun t' ↦ (t' : ℝ) + ce4Net.shortestPathLength 0 1 ≤ (1 : ℝ))
      (fun _ ↦ Classical.propDecidable _) {1}, (p.ship 0 1 t' : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hm := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hx
    have hx1 : x = 1 := Finset.mem_singleton.mp hm.1
    subst hx1
    exfalso
    have hle := hm.2
    rw [ce4Net_spl_01] at hle
    norm_num at hle
  have h11 : (∑ t' ∈ @Finset.filter ℕ
      (fun t' ↦ (t' : ℝ) + ce4Net.shortestPathLength 1 1 ≤ (1 : ℝ))
      (fun _ ↦ Classical.propDecidable _) {1}, (p.ship 1 1 t' : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx1 := Finset.mem_singleton.mp
      ((@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hx).1
    subst hx1
    rw [self_ship_eq_zero hc2 hc5 1 (by decide), Nat.cast_zero]
  rw [h01, h11, add_zero]

private lemma ce4Zero_globallyFeasible :
    IsGloballyFeasible ce4Net ce4Scen 3 AllocationPlan.zero := by
  have hQ4 : ∀ i : Fin 2, (0 : WithTop ℝ) ≤ ce4Net.maxLoads i :=
    fun _ ↦ WithTop.coe_le_coe.mpr zero_le_one
  rw [isGloballyFeasible_def, isFeasiblePlan_of_isNoRedistribution _ _ _ _ _
    AllocationPlan.isNoRedistribution_zero hQ4]
  refine ⟨fun _ _ _ ↦ by simp [ce4Net], fun _ _ i t _ ↦ ?_⟩
  have hS : cumStock ce4Net 1 AllocationPlan.zero i t = ce4Net.initStock i := by
    rw [cumStock_def]; simp
  have hR := cumReceived_eq_zero_of_isNoRedistribution ce4Net 1
    AllocationPlan.isNoRedistribution_zero i t
  have hP := prevDelivered_eq_zero_of_isNoRedistribution ce4Net 1
    AllocationPlan.isNoRedistribution_zero i t
  rcases fin2_cases i with rfl | rfl
  · rw [ce4Net_storageCap_zero, WithTop.coe_le_coe, excess_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [preDemandStock_def, hS, hR, hP]
    have hd := ce4Scen.demand_nonneg 0 t 0
    simp [ce4Net] at *; linarith
  · rw [ce4Net_storageCap_one, WithTop.coe_le_coe, excess_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [preDemandStock_def, hS, hR, hP]
    have hd := ce4Scen.demand_nonneg 1 t 0
    simp [ce4Net] at *; linarith

private lemma ce4OptSub1_feasible :
    IsFeasiblePlan ce4Net ce4Scen.demand Finset.univ 1 2 ce4OptSub1 := by
  rw [isFeasiblePlan_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j _ t _; dsimp [ce4OptSub1]; split_ifs <;> decide
  · intro ω _ i t ht
    rw [ce4Net_outReachable i, Fin.sum_univ_two]
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    interval_cases t <;> rcases fin2_cases i with rfl | rfl
    · have hS0 : cumStock ce4Net 1 ce4OptSub1 0 1 = 5 := by
        rw [cumStock_def]; simp [ce4Net, ce4OptSub1]
      have hR0 : cumReceived ce4Net 1 ce4OptSub1 0 1 = 0 := by
        rw [cumReceived_def]; simp [ce4OptSub1]
      rw [excess_def, preDemandStock_def, prevDelivered_start ce4Net le_rfl, hS0, hR0]
      simp [ce4Net, ce4OptSub1, ce4Demand]
    · simp [ce4OptSub1, mul_nonneg (ce4Net.shareProp_nonneg 1) (excess_nonneg ..)]
    · simp [ce4OptSub1, mul_nonneg (ce4Net.shareProp_nonneg 0) (excess_nonneg ..)]
    · simp [ce4OptSub1, mul_nonneg (ce4Net.shareProp_nonneg 1) (excess_nonneg ..)]
  · intro i j _ t _; dsimp [ce4Net, ce4OptSub1]; split_ifs <;> norm_num
  · intro i t _
    rw [ce4Net_outReachable i, Fin.sum_univ_two]
    change ((_ : ℝ) : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ)
    rw [WithTop.coe_le_coe]
    by_cases ht1 : t = 1 <;> fin_cases i <;> simp [ce4OptSub1, ht1]
  · intro l t _; dsimp [ce4Net, ce4OptSub1]; simp
  · intro i j r _ _ t _
    dsimp [ce4OptSub1]
    by_cases ht1 : t = 1 <;> fin_cases i <;> fin_cases j <;> fin_cases r <;> simp [ht1]
  · intro ω _ i t ht
    have hc2_opt : ConstraintC2 ce4Net 1 2 ce4OptSub1 := by
      intro i j _ t _; dsimp [ce4Net, ce4OptSub1]; split_ifs <;> norm_num
    have hc5_opt : ConstraintC5 ce4Net 1 2 ce4OptSub1 := by
      intro i j r _ _ t _
      dsimp [ce4OptSub1]
      by_cases ht1 : t = 1 <;> fin_cases i <;> fin_cases j <;> fin_cases r <;> simp [ht1]
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    interval_cases t <;> rcases fin2_cases i with rfl | rfl
    · have hS0 : cumStock ce4Net 1 ce4OptSub1 0 1 = 5 := by
        rw [cumStock_def]; simp [ce4Net, ce4OptSub1]
      have hR0 : cumReceived ce4Net 1 ce4OptSub1 0 1 = 0 := by
        rw [cumReceived_def]; simp [ce4OptSub1]
      rw [ce4Net_storageCap_zero, WithTop.coe_le_coe, excess_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [preDemandStock_def, prevDelivered_start ce4Net le_rfl, hS0, hR0]
      simp [ce4Demand]
    · have hS1 : cumStock ce4Net 1 ce4OptSub1 1 1 = 0 := by
        rw [cumStock_def]; simp [ce4Net, ce4OptSub1]
      have hR1 := ce4_cumReceived_1_1 ce4OptSub1 hc2_opt hc5_opt
      rw [ce4Net_storageCap_one, WithTop.coe_le_coe, excess_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [preDemandStock_def, prevDelivered_start ce4Net le_rfl, hS1, hR1]
      simp [ce4Demand]
    · have hS0 : cumStock ce4Net 1 ce4OptSub1 0 2 = 5 := by
        rw [cumStock_def]; simp [ce4Net, ce4OptSub1]
      have hR0 : cumReceived ce4Net 1 ce4OptSub1 0 2 = 0 := by
        rw [cumReceived_def]; simp [ce4OptSub1]
      have hP0 : prevDelivered ce4Net 1 ce4OptSub1 0 2 = 5 := by
        rw [prevDelivered_def, ce4Net_outReachable 0, Fin.sum_univ_two,
          show Finset.Icc 1 (2 - 1) = {1} by decide]
        simp [ce4OptSub1]
      rw [ce4Net_storageCap_zero, WithTop.coe_le_coe, excess_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [preDemandStock_def, hS0, hR0, hP0]
      simp [ce4Demand]
    · have hS1 : cumStock ce4Net 1 ce4OptSub1 1 2 = 0 := by
        rw [cumStock_def]; simp [ce4Net, ce4OptSub1]
      have hR1 : cumReceived ce4Net 1 ce4OptSub1 1 2 = 5 := by
        rw [ce4_cumReceived_1_2 ce4OptSub1 (fun _ _ ↦ rfl)]; simp [ce4OptSub1]
      have hP1 : prevDelivered ce4Net 1 ce4OptSub1 1 2 = 0 := by
        rw [prevDelivered_def]; simp [ce4OptSub1]
      rw [ce4Net_storageCap_one, WithTop.coe_le_coe, excess_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [preDemandStock_def, hS1, hR1, hP1]
      simp [ce4Demand]

private lemma ce4OptSub1_objPhi4_zero : objPhi4 ce4Net ce4Scen 1 2 ce4OptSub1 = 0 := by
  rw [objPhi4_def, Fin.sum_univ_one, Fin.sum_univ_two, show Finset.Icc 1 2 = {1, 2} by decide]
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton]
  rw [ce4Scen_prob, one_mul]
  have hp01 : posNonCoveredDemand ce4Net ce4Scen.demand 1 ce4OptSub1 0 1 0 = 0 := by
    rw [posNonCoveredDemand_def, nonCoveredDemand_def,
      show cumStock ce4Net 1 ce4OptSub1 0 1 = 5 by rw [cumStock_def]; simp [ce4Net, ce4OptSub1],
      show cumReceived ce4Net 1 ce4OptSub1 0 1 = 0 by rw [cumReceived_def]; simp [ce4OptSub1],
      show cumDelivered ce4Net 1 ce4OptSub1 0 1 = 5 by
        rw [cumDelivered_def, ce4Net_outReachable, Fin.sum_univ_two, Finset.Icc_self]
        simp [ce4OptSub1]]
    simp [ce4Demand]
  have hp02 : posNonCoveredDemand ce4Net ce4Scen.demand 1 ce4OptSub1 0 2 0 = 0 := by
    rw [posNonCoveredDemand_def, nonCoveredDemand_def,
      show cumStock ce4Net 1 ce4OptSub1 0 2 = 5 by rw [cumStock_def]; simp [ce4Net, ce4OptSub1],
      show cumReceived ce4Net 1 ce4OptSub1 0 2 = 0 by rw [cumReceived_def]; simp [ce4OptSub1],
      show cumDelivered ce4Net 1 ce4OptSub1 0 2 = 5 by
        rw [cumDelivered_def, ce4Net_outReachable, Fin.sum_univ_two,
          show Finset.Icc 1 2 = {1, 2} by decide]
        simp [ce4OptSub1]]
    simp [ce4Demand]
  have hp11 : posNonCoveredDemand ce4Net ce4Scen.demand 1 ce4OptSub1 1 1 0 = 0 := by
    rw [posNonCoveredDemand_def, nonCoveredDemand_def,
      show cumStock ce4Net 1 ce4OptSub1 1 1 = 0 by rw [cumStock_def]; simp [ce4Net, ce4OptSub1],
      show cumDelivered ce4Net 1 ce4OptSub1 1 1 = 0 by rw [cumDelivered_def]; simp [ce4OptSub1]]
    have hR := cumReceived_nonneg ce4Net 1 ce4OptSub1 1 1
    simp only [Fin.isValue, ce4Scen_demand, add_zero, sub_zero, sup_eq_left,
      tsub_le_iff_right, zero_add, ge_iff_le]
    exact hR
  have hp12 : posNonCoveredDemand ce4Net ce4Scen.demand 1 ce4OptSub1 1 2 0 = 0 := by
    rw [posNonCoveredDemand_def, nonCoveredDemand_def,
      show cumStock ce4Net 1 ce4OptSub1 1 2 = 0 by rw [cumStock_def]; simp [ce4Net, ce4OptSub1],
      show cumDelivered ce4Net 1 ce4OptSub1 1 2 = 0 by rw [cumDelivered_def]; simp [ce4OptSub1],
      ce4_cumReceived_1_2 ce4OptSub1 (fun _ _ ↦ rfl)]
    simp [ce4OptSub1, ce4Demand]
  rw [hp01, hp02, hp11, hp12]; norm_num

private lemma ce4_cumStock_eq_init (p₁ : AllocationPlan (Fin 2) (Fin 1))
    (hp₁ : IsFeasiblePlan ce4Net ce4Scen.demand Finset.univ 1 2 p₁)
    (i : Fin 2) {t : ℕ} (ht : t ∈ Finset.Icc 1 2) :
    cumStock ce4Net 1 p₁ i t = ce4Net.initStock i := by
  have hsh0 : ∀ l t', t' ∈ Finset.Icc 1 2 → p₁.share 0 l t' = 0 ∧ p₁.share 1 l t' = 0 := by
    intro l t' ht'
    have hc4 := hp₁.c4 l t' ht'
    have hext : ce4Net.extraStock l t' = 0 := rfl
    have hfin : ∑ i' : Fin 2, p₁.share i' l t' = 0 := by simpa [ce4Net, hext] using hc4
    rw [Fin.sum_univ_two] at hfin
    omega
  rw [cumStock_def]
  have hsum : (∑ k ∈ @Finset.filter (Fin 1) (fun l ↦ i ∈ ce4Net.groupNodes l)
      (fun _ ↦ Classical.propDecidable _) Finset.univ,
      ∑ t' ∈ Finset.Icc 1 t, (p₁.share i k t' : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun t' ht' ↦ ?_
    have ht'm : t' ∈ Finset.Icc 1 2 := Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp ht).2 ht'
    have hs := hsh0 l t' ht'm
    fin_cases i <;> simp [hs]
  rw [hsum, add_zero]

private lemma ce4_firstStage_ship01_eq_five (p₁ : AllocationPlan (Fin 2) (Fin 1))
    (hp₁ : IsFeasiblePlan ce4Net ce4Scen.demand Finset.univ 1 2 p₁)
    (hphi : objPhi4 ce4Net ce4Scen 1 2 p₁ = 0) : p₁.ship 0 1 1 = 5 := by
  have hncd_zero : posNonCoveredDemand ce4Net ce4Scen.demand 1 p₁ 1 2 0 = 0 := by
    rw [objPhi4_def, Fin.sum_univ_one, Fin.sum_univ_two, show Finset.Icc 1 2 = {1, 2} by decide]
      at hphi
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton] at hphi
    rw [ce4Scen_prob, one_mul] at hphi
    have hn01 := posNonCoveredDemand_nonneg ce4Net ce4Scen.demand 1 p₁ 0 1 0
    have hn02 := posNonCoveredDemand_nonneg ce4Net ce4Scen.demand 1 p₁ 0 2 0
    have hn11 := posNonCoveredDemand_nonneg ce4Net ce4Scen.demand 1 p₁ 1 1 0
    have hn12 := posNonCoveredDemand_nonneg ce4Net ce4Scen.demand 1 p₁ 1 2 0
    linarith
  have hR12_ge : 5 ≤ cumReceived ce4Net 1 p₁ 1 2 := by
    have hle := (posNonCoveredDemand_le_iff ce4Net ce4Scen.demand 1 p₁ 1 2 0 0).mp hncd_zero.le
    have hNCD := hle.1
    rw [nonCoveredDemand_def, ce4_cumStock_eq_init p₁ hp₁ 1 (by decide)] at hNCD
    have hD_nn := cumDelivered_nonneg ce4Net 1 p₁ 1 2
    have hi1 : ce4Net.initStock 1 = 0 := rfl
    have hd12 : ce4Scen.demand 1 2 0 = 5 := by simp [ce4Demand]
    linarith
  have hR12_eq := ce4_cumReceived_1_2 p₁ fun t ht ↦ self_ship_eq_zero hp₁.c2 hp₁.c5 1 ht
  have hge5 : 5 ≤ p₁.ship 0 1 1 := by exact_mod_cast (hR12_eq ▸ hR12_ge)
  have hc1 := hp₁.c1 0 (Finset.mem_univ 0) 0 1 (by decide)
  have hpre01 : preDemandStock ce4Net 1 p₁ 0 1 = 5 := by
    have hR01 : cumReceived ce4Net 1 p₁ 0 1 = 0 := by
      rw [cumReceived_def, ce4Net_inReachable, Fin.sum_univ_two, Finset.Icc_self]
      simp only [Nat.cast_one]
      have h00 : (∑ t' ∈ @Finset.filter ℕ
          (fun t' ↦ (t' : ℝ) + ce4Net.shortestPathLength 0 0 ≤ (1 : ℝ))
          (fun _ ↦ Classical.propDecidable _) {1}, (p₁.ship 0 0 t' : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx1 := Finset.mem_singleton.mp
          ((@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hx).1
        subst hx1
        rw [self_ship_eq_zero hp₁.c2 hp₁.c5 0 (by decide), Nat.cast_zero]
      have h10 : (∑ t' ∈ @Finset.filter ℕ
          (fun t' ↦ (t' : ℝ) + ce4Net.shortestPathLength 1 0 ≤ (1 : ℝ))
          (fun _ ↦ Classical.propDecidable _) {1}, (p₁.ship 1 0 t' : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hm := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hx
        have hx1 := Finset.mem_singleton.mp hm.1
        subst hx1
        exfalso
        have hle := hm.2
        rw [ce4Net_spl_10] at hle
        norm_num at hle
      rw [h00, h10, add_zero]
    rw [preDemandStock_def, prevDelivered_start ce4Net le_rfl,
      ce4_cumStock_eq_init p₁ hp₁ 0 (by decide), hR01]
    simp [ce4Net]
  have hex01 : excess ce4Net ce4Scen.demand 1 p₁ 0 1 0 = 5 := by
    rw [excess_def, hpre01]; simp [ce4Demand]
  rw [hex01, show ce4Net.shareProp 0 = 1 from rfl, one_mul, ce4Net_outReachable 0,
    Fin.sum_univ_two] at hc1
  have h01_le : (p₁.ship 0 1 1 : ℝ) ≤ 5 := by
    have h00_nn : (0 : ℝ) ≤ (p₁.ship 0 0 1 : ℝ) := Nat.cast_nonneg _
    linarith
  have h01_le' : p₁.ship 0 1 1 ≤ 5 := by exact_mod_cast h01_le
  omega

private lemma ce4_markovInitStock1_spec (p₁ : AllocationPlan (Fin 2) (Fin 1))
    (hp₁ : IsFeasiblePlan ce4Net ce4Scen.demand Finset.univ 1 2 p₁)
    (hship110 : p₁.ship 0 1 1 = 5) :
    (∀ i : Fin 2, 0 ≤ markovInitStock ce4Net ce2Breaks (fun _ ↦ p₁) 1 i) ∧
      markovInitStock ce4Net ce2Breaks (fun _ ↦ p₁) 1 1 = 5 := by
  have hp₁_restr : IsFeasiblePlan ce4Net ce4Scen.demand Finset.univ 1 1 (p₁.restrict ce4Net 1 1) :=
    (isFeasiblePlan_restrict_iff ce4Net ce4Scen.demand Finset.univ 1 1 p₁).mpr <| by
      have hsub : Finset.Icc 1 1 ⊆ Finset.Icc 1 2 := Finset.Icc_subset_Icc_right (by decide)
      exact ⟨fun i j hij t ht ↦ hp₁.binaryLoad i j hij t (hsub ht),
        fun ω hω i t ht ↦ hp₁.c1 ω hω i t (hsub ht),
        fun i j hij t ht ↦ hp₁.c2 i j hij t (hsub ht),
        fun i t ht ↦ hp₁.c3 i t (hsub ht),
        fun l t ht ↦ hp₁.c4 l t (hsub ht),
        fun i j r hij hjr t ht ↦ hp₁.c5 i j r hij hjr t (hsub ht),
        fun ω hω i t ht ↦ hp₁.c6 ω hω i t (hsub ht)⟩
  have hs0_ge : ∀ i : Fin 2, 0 ≤ markovInitStock ce4Net ce2Breaks (fun _ ↦ p₁) 1 i := fun i ↦ by
    have hs := carryOverStock_nonneg_of_feasible (by decide) ⟨0, Finset.mem_univ 0⟩
      (fun _ _ j t ↦ ce4Scen.demand_nonneg j t _) hp₁_restr i
    have hco : markovInitStock ce4Net ce2Breaks (fun _ ↦ p₁) 1 i =
        cumStock ce4Net 1 (p₁.restrict ce4Net 1 1) i 1 +
          cumReceived ce4Net 1 (p₁.restrict ce4Net 1 1) i (1 + 1) -
          cumDelivered ce4Net 1 (p₁.restrict ce4Net 1 1) i 1 := by
      have hres := markovInitStock_succ_eq_carryOver ce4Net ce2Breaks_valid (fun _ ↦ p₁)
        (k := 0) (by decide) ce4Net.initStock ce4Net.initStock_nonneg rfl i
      have hnet : ce4Net.withInitStock ce4Net.initStock ce4Net.initStock_nonneg = ce4Net := by
        ext <;> rfl
      rw [hnet, show ce2Breaks 0 = 1 from rfl, show ce2Breaks 1 = 2 from rfl,
        show (2 - 1 : ℕ) = 1 from rfl] at hres
      exact hres
    rwa [hco]
  have hmk1 : markovInitStock ce4Net ce2Breaks (fun _ ↦ p₁) 1 1 = 5 := by
    rw [markovInitStock_succ, markovInitStock_zero, show ce2Breaks 0 = 1 from rfl,
      show ce2Breaks 1 = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl,
      ce4_cumStock_eq_init p₁ hp₁ 1 (by decide)]
    have hR : receivedFromInterval ce4Net 1 1 p₁ 1 2 = 5 := by
      have hself_restr : ∀ t ∈ Finset.Icc 1 2, (p₁.restrict ce4Net 1 1).ship 1 1 t = 0 := by
        intro t ht
        rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
        interval_cases t
        · rw [AllocationPlan.restrict_ship_of_mem (finTwoUnitGraph_reachable 1 1) (by decide)]
          exact self_ship_eq_zero hp₁.c2 hp₁.c5 1 (by decide)
        · exact AllocationPlan.restrict_ship_of_not_mem
            fun h ↦ by have := Finset.mem_Icc.mp h.2; omega
      rw [← receivedFromInterval_eq_cumReceived_restrict ce4Net (a := 1) (b := 1) le_rfl p₁ 1,
        ce4_cumReceived_1_2 (p₁.restrict ce4Net 1 1) hself_restr,
        AllocationPlan.restrict_ship_of_mem (finTwoUnitGraph_reachable 0 1)
          (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩), hship110]
      norm_num
    have hD : cumDelivered ce4Net 1 p₁ 1 1 = 0 := by
      have hc1 := hp₁.c1 0 (Finset.mem_univ 0) 1 1 (by decide)
      have hpre11 : preDemandStock ce4Net 1 p₁ 1 1 = 0 := by
        have hR11 := ce4_cumReceived_1_1 p₁ hp₁.c2 hp₁.c5
        rw [preDemandStock_def, prevDelivered_start ce4Net le_rfl,
          ce4_cumStock_eq_init p₁ hp₁ 1 (by decide), hR11]
        simp [ce4Net]
      have hex11 : excess ce4Net ce4Scen.demand 1 p₁ 1 1 0 = 0 := by
        rw [excess_def, hpre11]; simp [ce4Demand]
      rw [hex11, mul_zero] at hc1
      rw [cumDelivered_def]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.Icc_self, Finset.sum_singleton]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.cast_nonneg _).mp
        (le_antisymm hc1 (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) j hj
    rw [hR, hD]; simp [ce4Net]
  exact ⟨hs0_ge, hmk1⟩

private lemma ce4_stage2_infeasible_of_markov (p₁ : AllocationPlan (Fin 2) (Fin 1))
    (hs0_ge : ∀ i : Fin 2, 0 ≤ markovInitStock ce4Net ce2Breaks (fun _ ↦ p₁) 1 i)
    (hmk1 : markovInitStock ce4Net ce2Breaks (fun _ ↦ p₁) 1 1 = 5) :
    ¬ ∃ p₂, IsFeasiblePlan (ce4Net.withInitStock _ hs0_ge) ce4Scen.demand Finset.univ 2 3 p₂ := by
  rintro ⟨p₂, hp₂⟩
  have hc1_12 := hp₂.c1 0 (Finset.mem_univ 0) 1 2 (by decide)
  have hpre12 : preDemandStock (ce4Net.withInitStock _ hs0_ge) 2 p₂ 1 2 = 5 := by
    have hS12 : cumStock (ce4Net.withInitStock _ hs0_ge) 2 p₂ 1 2 = 5 := by
      rw [cumStock_withInitStock, cumStock_def, hmk1]
      have hsh : p₂.share 1 0 2 = 0 := by
        have hc4 := hp₂.c4 0 2 (by decide)
        change ∑ i : Fin 2, p₂.share i 0 2 = 0 at hc4
        rw [Fin.sum_univ_two] at hc4
        omega
      have hfil : @Finset.filter (Fin 1) (fun l ↦ (1 : Fin 2) ∈ ce4Net.groupNodes l)
          (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ := by
        ext l; simp [ce4Net]
      rw [hfil, Fin.sum_univ_one, Finset.Icc_self, Finset.sum_singleton, hsh]
      simp [ce4Net]
    have hR12 : cumReceived (ce4Net.withInitStock _ hs0_ge) 2 p₂ 1 2 = 0 := by
      rw [cumReceived_withInitStock, cumReceived_def, ce4Net_inReachable,
        Fin.sum_univ_two, Finset.Icc_self]
      simp only [Nat.cast_ofNat]
      have h0 : (∑ t' ∈ @Finset.filter ℕ
          (fun t' ↦ (t' : ℝ) + ce4Net.shortestPathLength 0 1 ≤ (2 : ℝ))
          (fun _ ↦ Classical.propDecidable _) {2}, (p₂.ship 0 1 t' : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hm := (@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hx
        have hx2 := Finset.mem_singleton.mp hm.1
        subst hx2
        exfalso
        have hle := hm.2
        rw [ce4Net_spl_01] at hle
        norm_num at hle
      have h11 : (∑ t' ∈ @Finset.filter ℕ
          (fun t' ↦ (t' : ℝ) + ce4Net.shortestPathLength 1 1 ≤ (2 : ℝ))
          (fun _ ↦ Classical.propDecidable _) {2}, (p₂.ship 1 1 t' : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx2 := Finset.mem_singleton.mp
          ((@Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _).mp hx).1
        subst hx2
        rw [self_ship_eq_zero hp₂.c2 hp₂.c5 1 (by decide), Nat.cast_zero]
      rw [h0, h11, add_zero]
    rw [preDemandStock_def, prevDelivered_start _ (by decide), hS12, hR12]
    norm_num
  have hex12 : excess (ce4Net.withInitStock _ hs0_ge) ce4Scen.demand 2 p₂ 1 2 0 = 0 := by
    rw [excess_def, hpre12]; simp [ce4Demand]
  rw [hex12, mul_zero] at hc1_12
  have hP13 : prevDelivered (ce4Net.withInitStock _ hs0_ge) 2 p₂ 1 3 = 0 := by
    rw [prevDelivered_def, show Finset.Icc 2 (3 - 1) = {2} by decide]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.sum_singleton]
    have hj_reach : j ∈ ce4Net.outReachable 1 := by simpa using hj
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.cast_nonneg _).mp
      (le_antisymm hc1_12 (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) j hj_reach
  have hS13 : 5 ≤ cumStock (ce4Net.withInitStock _ hs0_ge) 2 p₂ 1 3 := by
    rw [cumStock_withInitStock, cumStock_def, hmk1]
    have hnn : 0 ≤ ∑ k ∈ @Finset.filter (Fin 1) (fun l ↦ (1 : Fin 2) ∈ ce4Net.groupNodes l)
        (fun _ ↦ Classical.propDecidable _) Finset.univ,
        ∑ t' ∈ Finset.Icc 2 3, (p₂.share 1 k t' : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have hR13_nn : 0 ≤ cumReceived (ce4Net.withInitStock _ hs0_ge) 2 p₂ 1 3 :=
    cumReceived_nonneg _ 2 p₂ 1 3
  have hc6_13 := hp₂.c6 0 (Finset.mem_univ 0) 1 3 (by decide)
  rw [SupplyNetwork.withInitStock_storageCap, ce4Net_storageCap_one,
    WithTop.coe_le_coe, excess_le_iff] at hc6_13
  have hpre13_ge : 5 ≤ preDemandStock (ce4Net.withInitStock _ hs0_ge) 2 p₂ 1 3 := by
    rw [preDemandStock_def, hP13]; linarith
  have hd13 : ce4Scen.demand 1 3 0 = 0 := by simp [ce4Demand]
  linarith [hc6_13.2]

/-- **Bounded-storage counterexample for rolling-horizon feasibility under `ℓ_{ji} ≤ 1`**: on the
unit-delay network `ce4Net` (`ℓ_{01} = ℓ_{10} = 1`, `storageCap = (5, 2)`, `initStock = (5, 0)`,
`d_1^2 = 5`, `d_1^1 = d_1^3 = 0`):
1. `(StochP)` is globally feasible (`AllocationPlan.zero` satisfies `(C₁)`–`(C₆)` on `[1, 3]`).
2. `ce4OptSub1` attains optimal `objPhi4 = 0` on the first subproblem `(StochP(T_1^+))`.
3. For **every** `objPhi4`-optimal plan `p₁` solving `(StochP(T_1^+))` (at `objPhi4 = 0`), the
   resulting Markovian carry-over stock `markovInitStock ... 1 1 = 5` makes the second-stage
   subproblem `(StochP(T_2^+))` strictly infeasible (no feasible plan `p₂` exists). -/
theorem boundedStorage_theorem1_counterexample :
    IsGloballyFeasible ce4Net ce4Scen 3 AllocationPlan.zero ∧
      IsFeasiblePlan ce4Net ce4Scen.demand Finset.univ 1 2 ce4OptSub1 ∧
      objPhi4 ce4Net ce4Scen 1 2 ce4OptSub1 = 0 ∧
      ∀ p₁ : AllocationPlan (Fin 2) (Fin 1),
        IsFeasiblePlan ce4Net ce4Scen.demand Finset.univ 1 2 p₁ →
        objPhi4 ce4Net ce4Scen 1 2 p₁ = 0 →
        ∃ (hs0 : ∀ i : Fin 2, 0 ≤ markovInitStock ce4Net ce2Breaks (fun _ ↦ p₁) 1 i),
          markovInitStock ce4Net ce2Breaks (fun _ ↦ p₁) 1 1 = 5 ∧
          ¬ ∃ p₂, IsFeasiblePlan (ce4Net.withInitStock _ hs0) ce4Scen.demand Finset.univ
            2 3 p₂ := by
  refine ⟨ce4Zero_globallyFeasible, ce4OptSub1_feasible, ce4OptSub1_objPhi4_zero, ?_⟩
  intro p₁ hp₁ hphi
  have hship := ce4_firstStage_ship01_eq_five p₁ hp₁ hphi
  obtain ⟨hs0_ge, hmk1⟩ := ce4_markovInitStock1_spec p₁ hp₁ hship
  exact ⟨hs0_ge, hmk1, ce4_stage2_infeasible_of_markov p₁ hs0_ge hmk1⟩

end Erratum4BoundedStorage

end Papers.arxiv_2012_02062
