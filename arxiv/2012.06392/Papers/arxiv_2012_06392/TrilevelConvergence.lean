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

public import Papers.arxiv_2012_06392.Beckmann
public import Papers.arxiv_2012_06392.MitsosAbstract
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Equilibrium Response Continuity and Trilevel Algorithm Convergence

This module establishes the Berge maximum-theorem continuity of the lower-level Wardrop
equilibrium arc-flow and CSO hub charging-need maps as functions of the CSO price multiplier `α`,
constructs the reduced CSO and ENO equilibrium objectives together with the optimal CSO value
function on compact positive multiplier intervals `[αMin, ᾱ]`, proves existence of optimistic
relaxed and exact trilevel solutions, and instantiates the finite-termination and optimality
guarantees of the iterative bounding algorithm on `CoupledModel`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_06392

open Filter Topology

private theorem continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {S : Set α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section EquilibriumMaps

variable {Arc Hub OD Path : Type*} {T : ℕ}
variable [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD]

/-- Selected Wardrop equilibrium flow vector `x*(α)` for a nonnegative price multiplier `α ≥ 0`,
and `0` outside the nonnegative domain. -/
noncomputable def CoupledModel.eqFlow [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ) : EuclideanSpace ℝ (FlowKey Path) := by
  classical
  exact if hα : 0 ≤ α then Classical.choose (M.exists_wardropEquilibrium hα) else 0

/-- For every nonnegative price multiplier `α ≥ 0`, the selected flow `M.eqFlow α` is a Wardrop
equilibrium. -/
theorem CoupledModel.eqFlow_isWardropEquilibrium [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α) :
    IsWardropEquilibrium M α (M.eqFlow α) := by
  classical
  change IsWardropEquilibrium M α
    (if h : 0 ≤ α then Classical.choose (M.exists_wardropEquilibrium h) else 0)
  split_ifs
  exact Classical.choose_spec (M.exists_wardropEquilibrium hα)

/-- For every nonnegative price multiplier `α ≥ 0`, the selected equilibrium flow lies in the
feasible flow polytope `M.feasibleFlows`. -/
theorem CoupledModel.eqFlow_mem_feasibleFlows [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α) :
    M.eqFlow α ∈ M.feasibleFlows :=
  ((isWardropEquilibrium_iff M α (M.eqFlow α)).mp (M.eqFlow_isWardropEquilibrium hα)).1

/-- Equilibrium charging need `L_i*(α)` at hub `i` induced by the selected Wardrop equilibrium
`M.eqFlow α`. -/
noncomputable def CoupledModel.eqChargingNeed [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ) (i : Hub) : ℝ :=
  M.hubChargingNeed (M.eqFlow α) i

/-- Unfolding identity for `CoupledModel.eqChargingNeed`. -/
theorem CoupledModel.eqChargingNeed_def [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ) (i : Hub) :
    M.eqChargingNeed α i = M.hubChargingNeed (M.eqFlow α) i := by rfl

/-- Equilibrium hub charging needs are nonnegative for every nonnegative price multiplier
`α ≥ 0`. -/
theorem CoupledModel.eqChargingNeed_nonneg [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α) (i : Hub) :
    0 ≤ M.eqChargingNeed α i := by
  rw [M.eqChargingNeed_def]
  exact M.hubChargingNeed_nonneg
    ((M.mem_feasibleFlows (M.eqFlow α)).mp (M.eqFlow_mem_feasibleFlows hα)).1 i

/-- For every strictly positive price multiplier `α > 0` and every CSO hub `i ∈ M.csoHubs`, the
equilibrium charging need `M.eqChargingNeed α i` agrees with `M.hubChargingNeed x i` for any
Wardrop equilibrium `x`. -/
theorem CoupledModel.eqChargingNeed_eq_of_isWardropEquilibrium
    [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (FlowKey Path)} (hx : IsWardropEquilibrium M α x)
    {i : Hub} (hi : i ∈ M.csoHubs) :
    M.eqChargingNeed α i = M.hubChargingNeed x i := by
  rw [M.eqChargingNeed_def]
  exact (M.wardropEquilibrium_hubChargingNeed_unique hα
    (M.eqFlow_isWardropEquilibrium hα.le) hx).2 i hi

/-- Equilibrium total vehicle flow `x_a*(α)` on road arc `a` induced by `M.eqFlow α`. -/
noncomputable def CoupledModel.eqArcFlow [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ) (a : Arc) : ℝ :=
  M.arcFlow (M.eqFlow α) a

/-- Unfolding identity for `CoupledModel.eqArcFlow`. -/
theorem CoupledModel.eqArcFlow_def [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ) (a : Arc) :
    M.eqArcFlow α a = M.arcFlow (M.eqFlow α) a := by rfl

/-- Equilibrium arc flows are nonnegative for every nonnegative price multiplier `α ≥ 0`. -/
theorem CoupledModel.eqArcFlow_nonneg [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α) (a : Arc) :
    0 ≤ M.eqArcFlow α a := by
  rw [M.eqArcFlow_def]
  exact M.arcFlow_nonneg
    ((M.mem_feasibleFlows (M.eqFlow α)).mp (M.eqFlow_mem_feasibleFlows hα)).1 a

/-- For every nonnegative price multiplier `α ≥ 0` and every road arc `a`, the equilibrium arc
flow `M.eqArcFlow α a` agrees with `M.arcFlow x a` for any Wardrop equilibrium `x`. -/
theorem CoupledModel.eqArcFlow_eq_of_isWardropEquilibrium
    [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {α : ℝ} (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (FlowKey Path)} (hx : IsWardropEquilibrium M α x) (a : Arc) :
    M.eqArcFlow α a = M.arcFlow x a := by
  rw [M.eqArcFlow_def]
  exact M.wardropEquilibrium_arcFlow_unique hα (M.eqFlow_isWardropEquilibrium hα) hx a

end EquilibriumMaps

section BergeContinuity

variable {Arc Hub OD Path : Type*} {T : ℕ}
variable [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD]

private theorem CoupledModel.continuousOn_eqFlow_comp [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {S : Set ℝ} (hS : ∀ α ∈ S, 0 ≤ α)
    {g : EuclideanSpace ℝ (FlowKey Path) → ℝ} (hg : Continuous g)
    (huniq : ∀ α ∈ S, ∀ x, IsWardropEquilibrium M α x → g (M.eqFlow α) = g x) :
    ContinuousOn (fun α ↦ g (M.eqFlow α)) S := by
  classical
  have : Fintype Arc := Fintype.ofFinite Arc
  intro α₀ hα₀
  by_contra hnc
  rw [Metric.continuousWithinAt_iff] at hnc
  push Not at hnc
  obtain ⟨ε, hε, hbad⟩ := hnc
  have hex : ∀ n : ℕ, ∃ α ∈ S,
      dist α α₀ < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (g (M.eqFlow α)) (g (M.eqFlow α₀)) :=
    fun n ↦ hbad (1 / ((n : ℝ) + 1)) (by positivity)
  choose α hαS hα_dist hα_far using hex
  have hα_tend : Tendsto α atTop (nhds α₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ lt_trans (hα_dist n) ?_⟩
    have hle : ((N : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle) hN
  have hx_mem : ∀ n, M.eqFlow (α n) ∈ M.feasibleFlows :=
    fun n ↦ M.eqFlow_mem_feasibleFlows (hS (α n) (hαS n))
  obtain ⟨xLim, hxLim, u, hu_mono, hu_tend⟩ := M.feasibleFlows_isCompact.tendsto_subseq hx_mem
  have hαu_tend : Tendsto (fun n ↦ α (u n)) atTop (nhds α₀) :=
    hα_tend.comp hu_mono.tendsto_atTop
  have hweLim : IsWardropEquilibrium M α₀ xLim := by
    rw [← M.isMinOn_beckmann_iff_isWardropEquilibrium (hS α₀ hα₀) hxLim]
    intro y hy
    have hmin_n : ∀ n, M.beckmann (α (u n)) (M.eqFlow (α (u n))) ≤ M.beckmann (α (u n)) y := by
      intro n
      have hwe_n := M.eqFlow_isWardropEquilibrium (hS (α (u n)) (hαS (u n)))
      have hmin := (M.isMinOn_beckmann_iff_isWardropEquilibrium
        (hS (α (u n)) (hαS (u n))) (hx_mem (u n))).mpr hwe_n
      exact hmin hy
    have hpair1 : Tendsto (fun n ↦ (α (u n), M.eqFlow (α (u n)))) atTop
        (nhdsWithin (α₀, xLim) (Set.univ ×ˢ M.feasibleFlows)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hαu_tend.prodMk_nhds hu_tend)
        (Filter.Eventually.of_forall fun n ↦ ⟨trivial, hx_mem (u n)⟩)
    have hpair2 : Tendsto (fun n ↦ (α (u n), y)) atTop
        (nhdsWithin (α₀, y) (Set.univ ×ˢ M.feasibleFlows)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hαu_tend.prodMk_nhds tendsto_const_nhds)
        (Filter.Eventually.of_forall fun _ ↦ ⟨trivial, hy⟩)
    have hlim1 : Tendsto (fun n ↦ M.beckmann (α (u n)) (M.eqFlow (α (u n)))) atTop
        (nhds (M.beckmann α₀ xLim)) :=
      (M.continuousOn_beckmann (α₀, xLim) ⟨trivial, hxLim⟩).tendsto.comp hpair1
    have hlim2 : Tendsto (fun n ↦ M.beckmann (α (u n)) y) atTop (nhds (M.beckmann α₀ y)) :=
      (M.continuousOn_beckmann (α₀, y) ⟨trivial, hy⟩).tendsto.comp hpair2
    exact le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.Eventually.of_forall hmin_n)
  have hgx_eq : g (M.eqFlow α₀) = g xLim := huniq α₀ hα₀ xLim hweLim
  have hgtend : Tendsto (fun n ↦ g (M.eqFlow (α (u n)))) atTop (nhds (g (M.eqFlow α₀))) := by
    rw [hgx_eq]
    exact (hg.tendsto xLim).comp hu_tend
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgtend ε hε
  linarith [hN N le_rfl, hα_far (u N)]

/-- Continuity of the equilibrium charging need `α ↦ M.eqChargingNeed α i` on `(0, ∞)` for every
CSO hub `i ∈ M.csoHubs`, established by the Berge maximum argument from joint continuity of the
Beckmann potential, compactness of `M.feasibleFlows`, and uniqueness of CSO hub charging needs at
strictly positive price multipliers. -/
theorem CoupledModel.continuousOn_eqChargingNeed [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {i : Hub} (hi : i ∈ M.csoHubs) :
    ContinuousOn (fun α ↦ M.eqChargingNeed α i) (Set.Ioi 0) :=
  M.continuousOn_eqFlow_comp (fun _ hα ↦ le_of_lt hα) (M.continuous_hubChargingNeed i)
    (fun _ hα _ hx ↦ M.eqChargingNeed_eq_of_isWardropEquilibrium hα hx hi)

/-- Continuity of the equilibrium arc flow `α ↦ M.eqArcFlow α a` on `[0, ∞)` for every road arc
`a`, established by the Berge maximum argument from joint continuity of the Beckmann potential,
compactness of `M.feasibleFlows`, and arc-flow uniqueness at all nonnegative multipliers. -/
theorem CoupledModel.continuousOn_eqArcFlow [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (a : Arc) :
    ContinuousOn (fun α ↦ M.eqArcFlow α a) (Set.Ici 0) :=
  M.continuousOn_eqFlow_comp (fun _ hα ↦ hα) (M.continuous_arcFlow a)
    (fun _ hα _ hx ↦ M.eqArcFlow_eq_of_isWardropEquilibrium hα hx a)

end BergeContinuity

section OperatorObjectives

variable {Arc Hub OD Path : Type*} {T : ℕ}
variable [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD]

/-- Reduced CSO objective `Φ(α, P, L*(α))` evaluated at the lower-level Wardrop equilibrium. -/
noncomputable def CoupledModel.csoObjEq [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α P : ℝ) : ℝ :=
  M.csoObj α P (M.eqChargingNeed α)

/-- Unfolding identity for `CoupledModel.csoObjEq`. -/
theorem CoupledModel.csoObjEq_def [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α P : ℝ) :
    M.csoObjEq α P = M.csoObj α P (M.eqChargingNeed α) := by rfl

/-- Joint continuity of the reduced CSO objective `(α, P) ↦ M.csoObjEq α P` on
`[αMin, ᾱ] × [0, P̄]` for any strictly positive lower bound `αMin > 0`. -/
theorem CoupledModel.continuousOn_csoObjEq [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {αMin : ℝ} (hαMin : 0 < αMin) :
    ContinuousOn (fun q : ℝ × ℝ ↦ M.csoObjEq q.1 q.2)
      (Set.Icc αMin M.alphaMax ×ˢ M.enoStrategySet) := by
  have hfun : (fun q : ℝ × ℝ ↦ M.csoObjEq q.1 q.2) =
      fun q ↦ ∑ i ∈ M.csoHubs,
        (M.csoHubRevenue i q.1 (M.eqChargingNeed q.1 i) -
          ∑ t : Fin T, M.chargingSupplyCost i t (M.eqChargingNeed q.1 i) q.2) :=
    funext fun q ↦ by rw [M.csoObjEq_def, M.csoObj_def]
  rw [hfun]
  refine continuousOn_finset_sum_real M.csoHubs fun i hi ↦ ContinuousOn.sub ?_ ?_
  · have hL : ContinuousOn (fun q : ℝ × ℝ ↦ M.eqChargingNeed q.1 i)
        (Set.Icc αMin M.alphaMax ×ˢ M.enoStrategySet) :=
      (M.continuousOn_eqChargingNeed hi).comp continuousOn_fst
        fun q hq ↦ lt_of_lt_of_le hαMin hq.1.1
    exact (M.continuousOn_csoHubRevenue i).comp (continuousOn_fst.prodMk hL)
      fun q hq ↦ ⟨trivial, M.eqChargingNeed_nonneg (le_trans hαMin.le hq.1.1) i⟩
  · refine continuousOn_finset_sum_real Finset.univ fun t _ ↦ ?_
    have hL : ContinuousOn (fun q : ℝ × ℝ ↦ M.eqChargingNeed q.1 i)
        (Set.Icc αMin M.alphaMax ×ˢ M.enoStrategySet) :=
      (M.continuousOn_eqChargingNeed hi).comp continuousOn_fst
        fun q hq ↦ lt_of_lt_of_le hαMin hq.1.1
    exact (M.continuousOn_chargingSupplyCost i t).comp (hL.prodMk continuousOn_snd)
      fun q hq ↦ ⟨M.eqChargingNeed_nonneg (le_trans hαMin.le hq.1.1) i, trivial⟩

/-- Continuity of the reduced CSO objective `α ↦ M.csoObjEq α P` on `[αMin, ᾱ]` for any fixed ENO
strategy `P ∈ M.enoStrategySet` and any `αMin > 0`. -/
theorem CoupledModel.continuousOn_csoObjEq_alpha [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {αMin P : ℝ}
    (hαMin : 0 < αMin) (hP : P ∈ M.enoStrategySet) :
    ContinuousOn (fun α ↦ M.csoObjEq α P) (Set.Icc αMin M.alphaMax) :=
  (M.continuousOn_csoObjEq hαMin).comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hα ↦ ⟨hα, hP⟩

/-- Optimal CSO value function `P ↦ sup_{α ∈ [αMin, ᾱ]} M.csoObjEq α P` on a positive multiplier
interval `[αMin, ᾱ]`. -/
noncomputable def CoupledModel.csoOptVal [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (αMin P : ℝ) : ℝ :=
  optMidVal (Set.Icc αMin M.alphaMax) M.csoObjEq P

/-- Unfolding identity for `CoupledModel.csoOptVal`. -/
theorem CoupledModel.csoOptVal_def [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (αMin P : ℝ) :
    M.csoOptVal αMin P = optMidVal (Set.Icc αMin M.alphaMax) M.csoObjEq P := by rfl

/-- Continuity of the optimal CSO value function `M.csoOptVal αMin` on `M.enoStrategySet` for any
nonempty positive compact multiplier interval `[αMin, ᾱ]`. -/
theorem CoupledModel.continuousOn_csoOptVal [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {αMin : ℝ}
    (hαMin : 0 < αMin) (hαLe : αMin ≤ M.alphaMax) :
    ContinuousOn (M.csoOptVal αMin) M.enoStrategySet := by
  have heq : M.csoOptVal αMin = optMidVal (Set.Icc αMin M.alphaMax) M.csoObjEq :=
    funext fun P ↦ M.csoOptVal_def αMin P
  rw [heq]
  exact continuousOn_optMidVal (Set.nonempty_Icc.mpr hαLe) isCompact_Icc
    (M.continuousOn_csoObjEq hαMin)

/-- Existence of a CSO best-response multiplier `α ∈ [αMin, ᾱ]` maximizing `M.csoObjEq · P` and
attaining `M.csoOptVal αMin P` for every `P ∈ M.enoStrategySet`. -/
theorem CoupledModel.exists_csoBestResponse [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {αMin P : ℝ}
    (hαMin : 0 < αMin) (hαLe : αMin ≤ M.alphaMax) (hP : P ∈ M.enoStrategySet) :
    ∃ α ∈ Set.Icc αMin M.alphaMax,
      IsMaxOn (fun a ↦ M.csoObjEq a P) (Set.Icc αMin M.alphaMax) α ∧
        M.csoObjEq α P = M.csoOptVal αMin P := by
  simpa only [M.csoOptVal_def] using
    exists_isMaxOn_mid (Set.nonempty_Icc.mpr hαLe) isCompact_Icc
      (M.continuousOn_csoObjEq_alpha hαMin hP)

/-- Reduced ENO objective `Ψ(P, L*(α))` evaluated at the lower-level Wardrop equilibrium. -/
noncomputable def CoupledModel.enoObjEq [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T)
    (gridCost : Fin T → (Hub → ℝ) → ℝ) (P α : ℝ) : ℝ :=
  M.enoObj gridCost P (M.eqChargingNeed α)

/-- Unfolding identity for `CoupledModel.enoObjEq`. -/
theorem CoupledModel.enoObjEq_def [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T)
    (gridCost : Fin T → (Hub → ℝ) → ℝ) (P α : ℝ) :
    M.enoObjEq gridCost P α = M.enoObj gridCost P (M.eqChargingNeed α) := by rfl

/-- Joint continuity of the reduced ENO objective `(P, α) ↦ M.enoObjEq gridCost P α` on
`M.enoStrategySet ×ˢ [αMin, ᾱ]` whenever `αMin > 0` and each time slot's marginal grid cost is
continuous along the equilibrium hub charging profile on `[αMin, ᾱ]`. -/
theorem CoupledModel.continuousOn_enoObjEq [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T)
    {gridCost : Fin T → (Hub → ℝ) → ℝ} {αMin : ℝ} (hαMin : 0 < αMin)
    (hgrid : ∀ t : Fin T,
      ContinuousOn
        (fun α ↦ gridCost t (fun i ↦ M.hubChargingProfile i (M.eqChargingNeed α i) t))
        (Set.Icc αMin M.alphaMax)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ M.enoObjEq gridCost q.1 q.2)
      (M.enoStrategySet ×ˢ Set.Icc αMin M.alphaMax) := by
  have hfun : (fun q : ℝ × ℝ ↦ M.enoObjEq gridCost q.1 q.2) =
      fun q ↦ ∑ t : Fin T,
        ((∑ i ∈ M.csoHubs, M.chargingSupplyCost i t (M.eqChargingNeed q.2 i) q.1) -
          M.gridCostWeight *
            gridCost t (fun i ↦ M.hubChargingProfile i (M.eqChargingNeed q.2 i) t)) :=
    funext fun q ↦ by rw [M.enoObjEq_def, M.enoObj_def]
  rw [hfun]
  refine continuousOn_finset_sum_real Finset.univ fun t _ ↦ ContinuousOn.sub ?_ ?_
  · refine continuousOn_finset_sum_real M.csoHubs fun i hi ↦ ?_
    have hL : ContinuousOn (fun q : ℝ × ℝ ↦ M.eqChargingNeed q.2 i)
        (M.enoStrategySet ×ˢ Set.Icc αMin M.alphaMax) :=
      (M.continuousOn_eqChargingNeed hi).comp continuousOn_snd
        fun q hq ↦ lt_of_lt_of_le hαMin hq.2.1
    exact (M.continuousOn_chargingSupplyCost i t).comp (hL.prodMk continuousOn_fst)
      fun q hq ↦ ⟨M.eqChargingNeed_nonneg (le_trans hαMin.le hq.2.1) i, trivial⟩
  · exact continuousOn_const.mul ((hgrid t).comp continuousOn_snd fun _ hq ↦ hq.2)

end OperatorObjectives

section TrilevelConvergence

variable {Arc Hub OD Path : Type*} {T : ℕ}
variable [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD]

/-- Existence of a global optimal solution to the `εmid`-relaxed (and, for `εmid = 0`, exact)
optimistic trilevel optimization problem over `M.enoStrategySet ×ˢ [αMin, ᾱ]`. -/
theorem CoupledModel.exists_trilevel_epsSol [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {αMin εmid : ℝ} {upObj : ℝ → ℝ → ℝ}
    (hαMin : 0 < αMin) (hαLe : αMin ≤ M.alphaMax) (hε : 0 ≤ εmid)
    (hcontUp : ContinuousOn (fun q : ℝ × ℝ ↦ upObj q.1 q.2)
      (M.enoStrategySet ×ˢ Set.Icc αMin M.alphaMax)) :
    ∃ P α,
      IsBilevelEpsSol M.enoStrategySet (Set.Icc αMin M.alphaMax) upObj M.csoObjEq εmid P α := by
  let F : Set (ℝ × ℝ) :=
    {q | IsBilevelEpsFeasible M.enoStrategySet (Set.Icc αMin M.alphaMax) M.csoObjEq εmid q.1 q.2}
  have hsub : F ⊆ M.enoStrategySet ×ˢ Set.Icc αMin M.alphaMax := by
    intro q hq
    rw [Set.mem_ofPred_eq, isBilevelEpsFeasible_iff] at hq
    exact ⟨hq.1, hq.2.1⟩
  have hprod : IsCompact (M.enoStrategySet ×ˢ Set.Icc αMin M.alphaMax) :=
    M.enoStrategySet_isCompact.prod isCompact_Icc
  have hFne : F.Nonempty := by
    obtain ⟨P, hP⟩ := M.enoStrategySet_nonempty
    obtain ⟨α, hα, _, hopt⟩ := M.exists_csoBestResponse hαMin hαLe hP
    refine ⟨(P, α), ?_⟩
    rw [Set.mem_ofPred_eq, isBilevelEpsFeasible_iff, ← M.csoOptVal_def]
    exact ⟨hP, hα, by linarith⟩
  have hFcmp : IsCompact F := by
    refine hprod.of_isClosed_subset ?_ hsub
    have hcontMid : ContinuousOn (fun q : ℝ × ℝ ↦ M.csoObjEq q.2 q.1)
        (M.enoStrategySet ×ˢ Set.Icc αMin M.alphaMax) :=
      (M.continuousOn_csoObjEq hαMin).comp continuous_swap.continuousOn
        fun _ hq ↦ ⟨hq.2, hq.1⟩
    have hcontOpt : ContinuousOn (fun q : ℝ × ℝ ↦ optMidVal (Set.Icc αMin M.alphaMax)
          M.csoObjEq q.1 - εmid)
        (M.enoStrategySet ×ˢ Set.Icc αMin M.alphaMax) := by
      have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ M.csoOptVal αMin q.1)
          (M.enoStrategySet ×ˢ Set.Icc αMin M.alphaMax) :=
        (M.continuousOn_csoOptVal hαMin hαLe).comp continuousOn_fst fun _ hq ↦ hq.1
      exact (h1.congr fun q _ ↦ (M.csoOptVal_def αMin q.1).symm).sub continuousOn_const
    have hdiff : ContinuousOn
        (fun q : ℝ × ℝ ↦ M.csoObjEq q.2 q.1 -
          (optMidVal (Set.Icc αMin M.alphaMax) M.csoObjEq q.1 - εmid))
        (M.enoStrategySet ×ˢ Set.Icc αMin M.alphaMax) := hcontMid.sub hcontOpt
    have hFeq : F = (M.enoStrategySet ×ˢ Set.Icc αMin M.alphaMax) ∩
        (fun q : ℝ × ℝ ↦ M.csoObjEq q.2 q.1 -
          (optMidVal (Set.Icc αMin M.alphaMax) M.csoObjEq q.1 - εmid)) ⁻¹' Set.Ici 0 := by
      ext q
      simp only [F, Set.mem_ofPred_eq, isBilevelEpsFeasible_iff, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_preimage, Set.mem_Ici, sub_nonneg]
      tauto
    rw [hFeq]
    exact hdiff.preimage_isClosed_of_isClosed hprod.isClosed isClosed_Ici
  obtain ⟨q, hqF, hqmax⟩ := hFcmp.exists_isMaxOn hFne (hcontUp.mono hsub)
  refine ⟨q.1, q.2, ?_⟩
  rw [isBilevelEpsSol_iff]
  exact ⟨hqF, fun P' α' hfeas' ↦ hqmax (show (P', α') ∈ F from hfeas')⟩

/-- Existence of a valid execution trace of the iterative bounding algorithm on `CoupledModel`
starting from any feasible initial pair `(P₀, α₀) ∈ M.enoStrategySet ×ˢ [αMin, ᾱ]`. -/
theorem CoupledModel.trilevel_exists_mitsosRun [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {αMin εmid P₀ α₀ : ℝ} {upObj : ℝ → ℝ → ℝ}
    (hαMin : 0 < αMin) (hαLe : αMin ≤ M.alphaMax)
    (hP₀ : P₀ ∈ M.enoStrategySet) (hα₀ : α₀ ∈ Set.Icc αMin M.alphaMax)
    (hε : 0 ≤ εmid)
    (hcontUp : ContinuousOn (fun q : ℝ × ℝ ↦ upObj q.1 q.2)
      (M.enoStrategySet ×ˢ Set.Icc αMin M.alphaMax)) :
    ∃ run : MitsosRun M.enoStrategySet (Set.Icc αMin M.alphaMax) upObj M.csoObjEq εmid,
      run.P 0 = P₀ ∧ run.α 0 = α₀ :=
  exists_mitsosRun M.enoStrategySet_isCompact isCompact_Icc (Set.nonempty_Icc.mpr hαLe)
    hP₀ hα₀ hε (M.continuousOn_csoObjEq hαMin) hcontUp

/-- Specialization of `CoupledModel.trilevel_exists_mitsosRun` to the coupled ENO equilibrium
objective `M.enoObjEq gridCost`. -/
theorem CoupledModel.trilevel_exists_mitsosRun_eno [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {gridCost : Fin T → (Hub → ℝ) → ℝ}
    {αMin εmid P₀ α₀ : ℝ}
    (hαMin : 0 < αMin) (hαLe : αMin ≤ M.alphaMax)
    (hP₀ : P₀ ∈ M.enoStrategySet) (hα₀ : α₀ ∈ Set.Icc αMin M.alphaMax)
    (hε : 0 ≤ εmid)
    (hgrid : ∀ t : Fin T,
      ContinuousOn
        (fun α ↦ gridCost t (fun i ↦ M.hubChargingProfile i (M.eqChargingNeed α i) t))
        (Set.Icc αMin M.alphaMax)) :
    ∃ run : MitsosRun M.enoStrategySet (Set.Icc αMin M.alphaMax)
        (M.enoObjEq gridCost) M.csoObjEq εmid,
      run.P 0 = P₀ ∧ run.α 0 = α₀ :=
  M.trilevel_exists_mitsosRun hαMin hαLe hP₀ hα₀ hε (M.continuousOn_enoObjEq hαMin hgrid)

/-- Feasibility and optimality guarantees at any positive stopping iteration `K ≥ 1` of the
iterative bounding algorithm on `CoupledModel`. -/
theorem CoupledModel.trilevel_mitsos_output_at_stop [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {αMin εmid : ℝ} {upObj : ℝ → ℝ → ℝ}
    {run : MitsosRun M.enoStrategySet (Set.Icc αMin M.alphaMax) upObj M.csoObjEq εmid} {K : ℕ}
    (hαMin : 0 < αMin) (hstop : MitsosStopsAt run K) (hK : 1 ≤ K) (hε : 0 ≤ εmid) :
    IsBilevelEpsFeasible M.enoStrategySet (Set.Icc αMin M.alphaMax) M.csoObjEq εmid
        (run.P K) (run.α K) ∧
      (∀ P' α', IsBilevelEpsFeasible M.enoStrategySet (Set.Icc αMin M.alphaMax) M.csoObjEq
          (εmid / 3) P' α' → upObj P' α' ≤ upObj (run.P K) (run.α K)) ∧
      (∀ P' α', IsBilevelEpsFeasible M.enoStrategySet (Set.Icc αMin M.alphaMax) M.csoObjEq
          0 P' α' → upObj P' α' ≤ upObj (run.P K) (run.α K)) :=
  mitsos_output_feasible_and_dominates hstop hK hε fun _ hP' ↦
    bddAbove_mid_of_isCompact isCompact_Icc (M.continuousOn_csoObjEq_alpha hαMin hP')

/-- Finite-step convergence and optimality of the iterative bounding algorithm on `CoupledModel`:
for any positive lower bound `0 < αMin ≤ ᾱ` and any tolerance `εmid > 0`, every execution trace
reaches a positive stopping step `K ≥ 1` whose output `(run.P K, run.α K)` is `εmid`-feasible
and dominates both every `(εmid / 3)`-feasible point and every exact trilevel-feasible point. -/
theorem CoupledModel.trilevel_mitsos_convergence [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {αMin εmid : ℝ} {upObj : ℝ → ℝ → ℝ}
    (hαMin : 0 < αMin) (hαLe : αMin ≤ M.alphaMax) (hε : 0 < εmid)
    (run : MitsosRun M.enoStrategySet (Set.Icc αMin M.alphaMax) upObj M.csoObjEq εmid) :
    ∃ K : ℕ, 1 ≤ K ∧ MitsosStopsAt run K ∧
      IsBilevelEpsFeasible M.enoStrategySet (Set.Icc αMin M.alphaMax) M.csoObjEq εmid
        (run.P K) (run.α K) ∧
      (∀ P' α', IsBilevelEpsFeasible M.enoStrategySet (Set.Icc αMin M.alphaMax) M.csoObjEq
          (εmid / 3) P' α' → upObj P' α' ≤ upObj (run.P K) (run.α K)) ∧
      (∀ P' α', IsBilevelEpsFeasible M.enoStrategySet (Set.Icc αMin M.alphaMax) M.csoObjEq
          0 P' α' → upObj P' α' ≤ upObj (run.P K) (run.α K)) := by
  obtain ⟨K, hK, hstop⟩ := mitsos_finite_termination M.enoStrategySet_isCompact isCompact_Icc
    (Set.nonempty_Icc.mpr hαLe) hε (M.continuousOn_csoObjEq hαMin) run
  obtain ⟨hfeas, hdom3, hdom0⟩ := M.trilevel_mitsos_output_at_stop hαMin hstop hK hε.le
  exact ⟨K, hK, hstop, hfeas, hdom3, hdom0⟩

/-- Existence of the unique earliest stopping step `K` for any execution trace of the iterative
bounding algorithm on `CoupledModel`. -/
theorem CoupledModel.trilevel_mitsos_first_stop [Finite Arc] [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {αMin εmid : ℝ} {upObj : ℝ → ℝ → ℝ}
    (hαMin : 0 < αMin) (hαLe : αMin ≤ M.alphaMax) (hε : 0 < εmid)
    (run : MitsosRun M.enoStrategySet (Set.Icc αMin M.alphaMax) upObj M.csoObjEq εmid) :
    ∃ K : ℕ, MitsosStopsAt run K ∧ ∀ j < K, ¬ MitsosStopsAt run j :=
  mitsos_exists_first_stop M.enoStrategySet_isCompact isCompact_Icc (Set.nonempty_Icc.mpr hαLe)
    hε (M.continuousOn_csoObjEq hαMin) run

end TrilevelConvergence

end Papers.arxiv_2012_06392

end
