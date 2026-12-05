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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2012_02062.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Robust and Minimax-Regret Objectives for Equipment Redistribution

Formalizes the four multiperiod stochastic non-covered demand objective functions `Φ₁`–`Φ₄`, their
single-scenario optimal values `Φ^*(ω)`, the minimax regret formulations `(RegretP₀)` and
`(RegretP)`, cross-objective ordering inequalities, attainment, `(RegretP₀)`–`(RegretP)`
equivalence, demand-perturbation monotonicity, and strict separation over without-redistribution
plans for Blanco, Gázquez, and Leal, *Reallocating and Sharing Health Equipments in Sanitary
Emergency Situations: The COVID-19 Case in Spain*.

## Main declarations

* `Papers.arxiv_2012_02062.finsetMax`: safe real-valued maximum over a `Finset` (returning `0` on
  `∅` and `Finset.sup'` on nonempty finite sets).
* `Papers.arxiv_2012_02062.IsRegionPartition`: disjoint covering partition of units `V` into
  regional subsets `regions : R → Finset V`.
* `Papers.arxiv_2012_02062.expectedPosNCD`, `unitExpectedNCD`, `objPhi1`, `objPhi2`, `objPhi3`,
  `objPhi4`: expected non-covered demand objectives `Φ₁` (max across units), `Φ₂` (max across units
  and periods), `Φ₃` (max across regions), and `Φ₄` (total expected non-covered demand).
* `Papers.arxiv_2012_02062.objPhi2_le_objPhi1`, `objPhi1_le_objPhi3`, `objPhi3_le_objPhi4`,
  `objPhi1_le_objPhi4`, `objPhi2_le_objPhi4`, `objPhi3_eq_objPhi4_of_unique`,
  `objPhi_mono_demand`, `objPhi3_mono_demand`: objective hierarchy, specializations, and
  demand monotonicity.
* `Papers.arxiv_2012_02062.exists_isLeast_objPhi1`–`exists_isLeast_objPhi4`: attainment of optimal
  feasible plans for `(StochP)` under `Φ₁`–`Φ₄`.
* `Papers.arxiv_2012_02062.ScenarioDistribution.nonempty`, `singleScenarioOpt`,
  `singleScenarioOpt_isLeast`, `regret`, `maxRegret`, `IsRegretEpigraphFeasible`,
  `exists_isLeast_maxRegret`, `regretEpigraph_isLeast_iff`,
  `exists_isLeast_regretEpigraph_objPhi1`–`exists_isLeast_regretEpigraph_objPhi4`: single-scenario
  optima `Φ^*(ω)`, regret `Φ^Regret`, attainment of `(RegretP₀)` and `(RegretP)` for `Φ₁`–`Φ₄`,
  and exact `(RegretP₀)`–`(RegretP)` equivalence.
* `Papers.arxiv_2012_02062.noRedist_le_global_opt`, `twoHospital_obj_strict_lt_noRedist`,
  `twoHospital_opt_and_regret_nonempty`: global-versus-no-redistribution optimality comparison,
  strict multi-scenario separation witness, and joint attainment inhabitation.

## Source correspondence

* `Redistribution_Arxiv.tex`, Section 3.3 (lines 271–345, `(StochP)`, `(RegretP₀)`, `(RegretP)`):
  `(StochP)`, `Φ₁`–`Φ₄`, `Φ^*(ω)`, `Φ^{Regret}`, `(RegretP₀)`, and `(RegretP)`.
* `Redistribution_Arxiv.tex`, Section 5 (lines 460–462, 504–514, 532–545, 603–615): regional
  partitions, scenario demand monotonicity, and without-redistribution baseline comparisons.
-/

@[expose] public section

namespace Papers.arxiv_2012_02062

/-! ### Finite Maximum and Regional Partitions -/

section Helpers

/-- Safe finite maximum of `f : α → ℝ` over `S : Finset α`, returning `Finset.sup' h f` when `S` is
nonempty and `0` when `S = ∅`. -/
noncomputable def finsetMax {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h f else 0

/-- Definitional formula for `finsetMax`. -/
lemma finsetMax_def {α : Type*} (S : Finset α) (f : α → ℝ) :
    finsetMax S f = if h : S.Nonempty then S.sup' h f else 0 := rfl

@[simp, grind =]
theorem finsetMax_empty {α : Type*} (f : α → ℝ) : finsetMax (∅ : Finset α) f = 0 := by
  rw [finsetMax_def, dite_eq_right_iff]
  intro h
  exact False.elim (Finset.not_nonempty_empty h)

@[simp]
theorem finsetMax_of_nonempty {α : Type*} {S : Finset α} (h : S.Nonempty) (f : α → ℝ) :
    finsetMax S f = S.sup' h f := by
  rw [finsetMax_def]
  simp [h]

/-- Every element `a ∈ S` bounds `f a ≤ finsetMax S f`. -/
theorem le_finsetMax {α : Type*} {S : Finset α} (f : α → ℝ) {a : α} (ha : a ∈ S) :
    f a ≤ finsetMax S f := by
  rw [finsetMax_of_nonempty ⟨a, ha⟩]
  exact Finset.le_sup' f ha

/-- When `S` is nonempty, `finsetMax S f ≤ c` holds iff `f a ≤ c` for all `a ∈ S`. -/
theorem finsetMax_le_iff_of_nonempty {α : Type*} {S : Finset α} (h : S.Nonempty) (f : α → ℝ)
    {c : ℝ} : finsetMax S f ≤ c ↔ ∀ a ∈ S, f a ≤ c := by
  rw [finsetMax_of_nonempty h, Finset.sup'_le_iff]

/-- If `∀ a ∈ S, f a ≤ c` and `0 ≤ c`, then `finsetMax S f ≤ c`. -/
theorem finsetMax_le {α : Type*} {S : Finset α} {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ a ∈ S, f a ≤ c) : finsetMax S f ≤ c := by
  by_cases h : S.Nonempty
  · exact (finsetMax_le_iff_of_nonempty h f).mpr hf
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, hc]

/-- Nonnegativity of `finsetMax` for nonnegative functions on `S`. -/
theorem finsetMax_nonneg {α : Type*} {S : Finset α} {f : α → ℝ} (hf : ∀ a ∈ S, 0 ≤ f a) :
    0 ≤ finsetMax S f := by
  by_cases h : S.Nonempty
  · obtain ⟨a, ha⟩ := h
    exact (hf a ha).trans (le_finsetMax f ha)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Monotonicity of `finsetMax` under subset inclusion and pointwise domination (with
nonnegativity of `g` on `T`). -/
theorem finsetMax_le_finsetMax {α : Type*} {S T : Finset α} {f g : α → ℝ}
    (hST : S ⊆ T) (hfg : ∀ a ∈ S, f a ≤ g a) (hg : ∀ b ∈ T, 0 ≤ g b) :
    finsetMax S f ≤ finsetMax T g :=
  finsetMax_le (finsetMax_nonneg hg) fun a ha ↦ (hfg a ha).trans (le_finsetMax g (hST ha))

/-- Pointwise inequality for `finsetMax` over the same finite set. -/
theorem finsetMax_le_of_le {α : Type*} (S : Finset α) {f g : α → ℝ}
    (hfg : ∀ a ∈ S, f a ≤ g a) : finsetMax S f ≤ finsetMax S g := by
  by_cases h : S.Nonempty
  · exact (finsetMax_le_iff_of_nonempty h f).mpr fun a ha ↦ (hfg a ha).trans (le_finsetMax g ha)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Congruence of `finsetMax` for functions agreeing on `S`. -/
theorem finsetMax_congr {α : Type*} {S : Finset α} {f g : α → ℝ}
    (hfg : ∀ a ∈ S, f a = g a) : finsetMax S f = finsetMax S g :=
  le_antisymm (finsetMax_le_of_le S fun a ha ↦ (hfg a ha).le)
    (finsetMax_le_of_le S fun a ha ↦ (hfg a ha).ge)

/-- Any nonnegative finite maximum is bounded above by the finite sum. -/
theorem finsetMax_le_sum {α : Type*} {S : Finset α} {f : α → ℝ} (hf : ∀ a ∈ S, 0 ≤ f a) :
    finsetMax S f ≤ ∑ a ∈ S, f a :=
  finsetMax_le (Finset.sum_nonneg hf) fun _ ha ↦ Finset.single_le_sum hf ha

/-- On any `ScenarioDistribution`, the scenario index type `Ω` is necessarily nonempty because
probabilities sum to `1`. -/
theorem ScenarioDistribution.nonempty {V Ω : Type*} [Fintype Ω]
    (scen : ScenarioDistribution V Ω) : Nonempty Ω := by
  by_contra h
  have hempty : (Finset.univ : Finset Ω) = ∅ := Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
  have h0 : ∑ ω : Ω, scen.prob ω = 0 := by rw [hempty, Finset.sum_empty]
  linarith [scen.sum_prob]

/-- Predicate expressing that `regions : R → Finset V` is a disjoint covering partition of `V`. -/
def IsRegionPartition {V R : Type*} (regions : R → Finset V) : Prop :=
  (∀ i : V, ∃ k : R, i ∈ regions k) ∧
    (∀ k₁ k₂ : R, k₁ ≠ k₂ → Disjoint (regions k₁) (regions k₂))

/-- Definitional characterization of `IsRegionPartition`. -/
lemma isRegionPartition_def {V R : Type*} (regions : R → Finset V) :
    IsRegionPartition regions =
      ((∀ i : V, ∃ k : R, i ∈ regions k) ∧
        (∀ k₁ k₂ : R, k₁ ≠ k₂ → Disjoint (regions k₁) (regions k₂))) := rfl

/-- Summing a function over each region of a partition equals summing over all units in `V`. -/
theorem sum_regions_eq_univ {V R : Type*} [Fintype V] [Fintype R]
    {regions : R → Finset V} (hpart : IsRegionPartition regions) (f : V → ℝ) :
    ∑ k : R, ∑ i ∈ regions k, f i = ∑ i : V, f i := by
  classical
  have huniv : (Finset.univ : Finset R).biUnion regions = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hpart.1 i
  rw [← huniv]
  exact (Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ hpart.2 k₁ k₂ hne).symm

end Helpers

/-! ### Robust Non-Covered Demand Objective Functions `Φ₁`–`Φ₄` -/

section Objectives

variable {V P Ω R : Type*}

/-- Expected nonnegative non-covered demand `∑ ω, p^ω * NCD⁺_i^{tω}` at unit `i` and period `t`.
-/
noncomputable def expectedPosNCD [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart : ℕ)
    (plan : AllocationPlan V P) (i : V) (t : ℕ) : ℝ :=
  ∑ ω : Ω, scen.prob ω * posNonCoveredDemand net scen.demand tStart plan i t ω

/-- Definitional formula for `expectedPosNCD`. -/
lemma expectedPosNCD_def [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart : ℕ)
    (plan : AllocationPlan V P) (i : V) (t : ℕ) :
    expectedPosNCD net scen tStart plan i t =
      ∑ ω : Ω, scen.prob ω * posNonCoveredDemand net scen.demand tStart plan i t ω := rfl

/-- Nonnegativity of `expectedPosNCD`. -/
theorem expectedPosNCD_nonneg [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart : ℕ)
    (plan : AllocationPlan V P) (i : V) (t : ℕ) :
    0 ≤ expectedPosNCD net scen tStart plan i t :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg (scen.prob_nonneg ω)
    (posNonCoveredDemand_nonneg net scen.demand tStart plan i t ω)

/-- Total expected nonnegative non-covered demand at unit `i` over `[tStart, tEnd]`. -/
noncomputable def unitExpectedNCD [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) (i : V) : ℝ :=
  ∑ ω : Ω, scen.prob ω * ∑ t ∈ Finset.Icc tStart tEnd,
    posNonCoveredDemand net scen.demand tStart plan i t ω

/-- Definitional formula for `unitExpectedNCD`. -/
lemma unitExpectedNCD_def [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) (i : V) :
    unitExpectedNCD net scen tStart tEnd plan i =
      ∑ ω : Ω, scen.prob ω * ∑ t ∈ Finset.Icc tStart tEnd,
        posNonCoveredDemand net scen.demand tStart plan i t ω := rfl

/-- Exchanging expectation and time sum in `unitExpectedNCD`. -/
theorem unitExpectedNCD_eq_sum_expectedPosNCD [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) (i : V) :
    unitExpectedNCD net scen tStart tEnd plan i =
      ∑ t ∈ Finset.Icc tStart tEnd, expectedPosNCD net scen tStart plan i t := by
  rw [unitExpectedNCD_def]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

/-- Nonnegativity of `unitExpectedNCD`. -/
theorem unitExpectedNCD_nonneg [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) (i : V) :
    0 ≤ unitExpectedNCD net scen tStart tEnd plan i :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg (scen.prob_nonneg ω)
    (Finset.sum_nonneg fun t _ ↦ posNonCoveredDemand_nonneg net scen.demand tStart plan i t ω)

/-- Pointwise bound between `expectedPosNCD` and `unitExpectedNCD`. -/
theorem expectedPosNCD_le_unitExpectedNCD [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) (i : V) {t : ℕ} (ht : t ∈ Finset.Icc tStart tEnd) :
    expectedPosNCD net scen tStart plan i t ≤ unitExpectedNCD net scen tStart tEnd plan i := by
  rw [unitExpectedNCD_eq_sum_expectedPosNCD]
  exact Finset.single_le_sum (fun t' _ ↦ expectedPosNCD_nonneg net scen tStart plan i t') ht

/-- Objective `Φ₁`: maximum over all units `i ∈ N` of total expected nonnegative non-covered
demand `∑ ω, p^ω ∑ t, \overline{NCD}_i^{tω}`. -/
noncomputable def objPhi1 [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) : ℝ :=
  finsetMax Finset.univ (unitExpectedNCD net scen tStart tEnd plan)

/-- Definitional formula for `objPhi1`. -/
lemma objPhi1_def [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) :
    objPhi1 net scen tStart tEnd plan =
      finsetMax Finset.univ (unitExpectedNCD net scen tStart tEnd plan) := rfl

/-- Objective `Φ₂`: maximum over all units `i ∈ N` and periods `t ∈ [tStart, tEnd]` of expected
nonnegative non-covered demand `∑ ω, p^ω \overline{NCD}_i^{tω}`. -/
noncomputable def objPhi2 [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) : ℝ :=
  finsetMax Finset.univ fun i : V ↦
    finsetMax (Finset.Icc tStart tEnd) (expectedPosNCD net scen tStart plan i)

/-- Definitional formula for `objPhi2`. -/
lemma objPhi2_def [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) :
    objPhi2 net scen tStart tEnd plan = finsetMax Finset.univ fun i : V ↦
      finsetMax (Finset.Icc tStart tEnd) (expectedPosNCD net scen tStart plan i) := rfl

/-- Objective `Φ₃`: maximum over regions `M_k` (`k : R`) of total expected nonnegative non-covered
demand `∑ ω, p^ω ∑ i ∈ M_k, ∑ t, \overline{NCD}_i^{tω}`. -/
noncomputable def objPhi3 [Fintype V] [Fintype P] [Fintype Ω] [Fintype R]
    (regions : R → Finset V) (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (plan : AllocationPlan V P) : ℝ :=
  finsetMax Finset.univ fun k : R ↦ ∑ ω : Ω, scen.prob ω * ∑ i ∈ regions k,
    ∑ t ∈ Finset.Icc tStart tEnd, posNonCoveredDemand net scen.demand tStart plan i t ω

/-- Definitional formula for `objPhi3`. -/
lemma objPhi3_def [Fintype V] [Fintype P] [Fintype Ω] [Fintype R]
    (regions : R → Finset V) (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (plan : AllocationPlan V P) :
    objPhi3 regions net scen tStart tEnd plan =
      finsetMax Finset.univ fun k : R ↦ ∑ ω : Ω, scen.prob ω * ∑ i ∈ regions k,
        ∑ t ∈ Finset.Icc tStart tEnd, posNonCoveredDemand net scen.demand tStart plan i t ω := rfl

/-- Objective `Φ₄`: total expected nonnegative non-covered demand over all units and periods
`∑ ω, p^ω ∑ i ∈ N, ∑ t, \overline{NCD}_i^{tω}`. -/
noncomputable def objPhi4 [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) : ℝ :=
  ∑ ω : Ω, scen.prob ω * ∑ i : V, ∑ t ∈ Finset.Icc tStart tEnd,
    posNonCoveredDemand net scen.demand tStart plan i t ω

/-- Definitional formula for `objPhi4`. -/
lemma objPhi4_def [Fintype V] [Fintype P] [Fintype Ω]
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) :
    objPhi4 net scen tStart tEnd plan = ∑ ω : Ω, scen.prob ω * ∑ i : V,
      ∑ t ∈ Finset.Icc tStart tEnd, posNonCoveredDemand net scen.demand tStart plan i t ω := rfl

section NonnegAndSumForms

variable [Fintype V] [Fintype P] [Fintype Ω]

/-- `objPhi3` written as regional sum of `unitExpectedNCD`. -/
theorem objPhi3_eq_max_sum_unitExpectedNCD [Fintype R] (regions : R → Finset V)
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) :
    objPhi3 regions net scen tStart tEnd plan =
      finsetMax Finset.univ fun k : R ↦
        ∑ i ∈ regions k, unitExpectedNCD net scen tStart tEnd plan i := by
  rw [objPhi3_def]
  refine finsetMax_congr fun k _ ↦ ?_
  simp_rw [unitExpectedNCD_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- `objPhi4` written as total sum of `unitExpectedNCD`. -/
theorem objPhi4_eq_sum_unitExpectedNCD (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (plan : AllocationPlan V P) :
    objPhi4 net scen tStart tEnd plan = ∑ i : V, unitExpectedNCD net scen tStart tEnd plan i := by
  rw [objPhi4_def]
  simp_rw [unitExpectedNCD_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Nonnegativity of `objPhi1`. -/
theorem objPhi1_nonneg (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (plan : AllocationPlan V P) : 0 ≤ objPhi1 net scen tStart tEnd plan :=
  finsetMax_nonneg fun i _ ↦ unitExpectedNCD_nonneg net scen tStart tEnd plan i

/-- Nonnegativity of `objPhi2`. -/
theorem objPhi2_nonneg (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (plan : AllocationPlan V P) : 0 ≤ objPhi2 net scen tStart tEnd plan :=
  finsetMax_nonneg fun i _ ↦
    finsetMax_nonneg fun t _ ↦ expectedPosNCD_nonneg net scen tStart plan i t

/-- Nonnegativity of `objPhi3`. -/
theorem objPhi3_nonneg [Fintype R] (regions : R → Finset V) (net : SupplyNetwork V P)
    (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ) (plan : AllocationPlan V P) :
    0 ≤ objPhi3 regions net scen tStart tEnd plan := by
  rw [objPhi3_eq_max_sum_unitExpectedNCD]
  exact finsetMax_nonneg fun k _ ↦
    Finset.sum_nonneg fun i _ ↦ unitExpectedNCD_nonneg net scen tStart tEnd plan i

/-- Nonnegativity of `objPhi4`. -/
theorem objPhi4_nonneg (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (plan : AllocationPlan V P) : 0 ≤ objPhi4 net scen tStart tEnd plan := by
  rw [objPhi4_eq_sum_unitExpectedNCD]
  exact Finset.sum_nonneg fun i _ ↦ unitExpectedNCD_nonneg net scen tStart tEnd plan i

end NonnegAndSumForms

/-! ### Restrict Invariance and Optimal Attainment for `(StochP)` -/

section RestrictAndAttainment

variable [Fintype V] [Fintype P] [Fintype Ω] (net : SupplyNetwork V P)
  (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ) (plan : AllocationPlan V P)

/-- Truncating a plan outside `[tStart, tEnd]` preserves `expectedPosNCD`. -/
theorem expectedPosNCD_restrict (i : V) {t : ℕ} (ht : t ≤ tEnd) :
    expectedPosNCD net scen tStart (plan.restrict net tStart tEnd) i t =
      expectedPosNCD net scen tStart plan i t := by
  rw [expectedPosNCD_def, expectedPosNCD_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [posNonCoveredDemand_restrict net scen.demand tStart tEnd plan i ht ω]

/-- Truncating a plan outside `[tStart, tEnd]` preserves `unitExpectedNCD`. -/
theorem unitExpectedNCD_restrict (i : V) :
    unitExpectedNCD net scen tStart tEnd (plan.restrict net tStart tEnd) i =
      unitExpectedNCD net scen tStart tEnd plan i := by
  rw [unitExpectedNCD_def, unitExpectedNCD_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  exact posNonCoveredDemand_restrict net scen.demand tStart tEnd plan i (Finset.mem_Icc.mp ht).2 ω

/-- Truncating a plan outside `[tStart, tEnd]` preserves `objPhi1`. -/
theorem objPhi1_restrict :
    objPhi1 net scen tStart tEnd (plan.restrict net tStart tEnd) =
      objPhi1 net scen tStart tEnd plan := by
  rw [objPhi1_def, objPhi1_def]
  exact finsetMax_congr fun i _ ↦ unitExpectedNCD_restrict net scen tStart tEnd plan i

/-- Truncating a plan outside `[tStart, tEnd]` preserves `objPhi2`. -/
theorem objPhi2_restrict :
    objPhi2 net scen tStart tEnd (plan.restrict net tStart tEnd) =
      objPhi2 net scen tStart tEnd plan := by
  rw [objPhi2_def, objPhi2_def]
  refine finsetMax_congr fun i _ ↦ finsetMax_congr fun t ht ↦ ?_
  exact expectedPosNCD_restrict net scen tStart tEnd plan i (Finset.mem_Icc.mp ht).2

/-- Truncating a plan outside `[tStart, tEnd]` preserves `objPhi3`. -/
theorem objPhi3_restrict [Fintype R] (regions : R → Finset V) :
    objPhi3 regions net scen tStart tEnd (plan.restrict net tStart tEnd) =
      objPhi3 regions net scen tStart tEnd plan := by
  rw [objPhi3_eq_max_sum_unitExpectedNCD, objPhi3_eq_max_sum_unitExpectedNCD]
  exact finsetMax_congr fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    unitExpectedNCD_restrict net scen tStart tEnd plan i

/-- Truncating a plan outside `[tStart, tEnd]` preserves `objPhi4`. -/
theorem objPhi4_restrict :
    objPhi4 net scen tStart tEnd (plan.restrict net tStart tEnd) =
      objPhi4 net scen tStart tEnd plan := by
  rw [objPhi4_eq_sum_unitExpectedNCD, objPhi4_eq_sum_unitExpectedNCD]
  exact Finset.sum_congr rfl fun i _ ↦ unitExpectedNCD_restrict net scen tStart tEnd plan i

/-- **Existence of optimal plan for `Φ₁`**: every nonempty feasible set on `[tStart, tEnd]` attains
the minimum of `objPhi1`. -/
theorem exists_isLeast_objPhi1 (Ωset : Finset Ω)
    (h_nonempty : ∃ p, IsFeasiblePlan net scen.demand Ωset tStart tEnd p) :
    ∃ pStar, IsFeasiblePlan net scen.demand Ωset tStart tEnd pStar ∧
      IsLeast {y : ℝ | ∃ p, IsFeasiblePlan net scen.demand Ωset tStart tEnd p ∧
        objPhi1 net scen tStart tEnd p = y} (objPhi1 net scen tStart tEnd pStar) :=
  exists_isLeast_of_feasible net scen.demand Ωset tStart tEnd (objPhi1 net scen tStart tEnd)
    (fun p ↦ objPhi1_restrict net scen tStart tEnd p) h_nonempty

/-- **Existence of optimal plan for `Φ₂`**: every nonempty feasible set on `[tStart, tEnd]` attains
the minimum of `objPhi2`. -/
theorem exists_isLeast_objPhi2 (Ωset : Finset Ω)
    (h_nonempty : ∃ p, IsFeasiblePlan net scen.demand Ωset tStart tEnd p) :
    ∃ pStar, IsFeasiblePlan net scen.demand Ωset tStart tEnd pStar ∧
      IsLeast {y : ℝ | ∃ p, IsFeasiblePlan net scen.demand Ωset tStart tEnd p ∧
        objPhi2 net scen tStart tEnd p = y} (objPhi2 net scen tStart tEnd pStar) :=
  exists_isLeast_of_feasible net scen.demand Ωset tStart tEnd (objPhi2 net scen tStart tEnd)
    (fun p ↦ objPhi2_restrict net scen tStart tEnd p) h_nonempty

/-- **Existence of optimal plan for `Φ₃`**: every nonempty feasible set on `[tStart, tEnd]` attains
the minimum of `objPhi3`. -/
theorem exists_isLeast_objPhi3 [Fintype R] (regions : R → Finset V) (Ωset : Finset Ω)
    (h_nonempty : ∃ p, IsFeasiblePlan net scen.demand Ωset tStart tEnd p) :
    ∃ pStar, IsFeasiblePlan net scen.demand Ωset tStart tEnd pStar ∧
      IsLeast {y : ℝ | ∃ p, IsFeasiblePlan net scen.demand Ωset tStart tEnd p ∧
        objPhi3 regions net scen tStart tEnd p = y}
        (objPhi3 regions net scen tStart tEnd pStar) :=
  exists_isLeast_of_feasible net scen.demand Ωset tStart tEnd
    (objPhi3 regions net scen tStart tEnd)
    (fun p ↦ objPhi3_restrict net scen tStart tEnd p regions) h_nonempty

/-- **Existence of optimal plan for `Φ₄`**: every nonempty feasible set on `[tStart, tEnd]` attains
the minimum of `objPhi4`. -/
theorem exists_isLeast_objPhi4 (Ωset : Finset Ω)
    (h_nonempty : ∃ p, IsFeasiblePlan net scen.demand Ωset tStart tEnd p) :
    ∃ pStar, IsFeasiblePlan net scen.demand Ωset tStart tEnd pStar ∧
      IsLeast {y : ℝ | ∃ p, IsFeasiblePlan net scen.demand Ωset tStart tEnd p ∧
        objPhi4 net scen tStart tEnd p = y} (objPhi4 net scen tStart tEnd pStar) :=
  exists_isLeast_of_feasible net scen.demand Ωset tStart tEnd (objPhi4 net scen tStart tEnd)
    (fun p ↦ objPhi4_restrict net scen tStart tEnd p) h_nonempty

end RestrictAndAttainment

/-! ### Single-Scenario Evaluation, Cross-Objective Hierarchy, and Demand Monotonicity -/

section SingleScenarioAndHierarchy

variable [Fintype V] [Fintype P] [Fintype Ω]

section SingleEval
variable [DecidableEq Ω] (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
  (tStart tEnd : ℕ) (plan : AllocationPlan V P) (ω₀ : Ω)

@[simp]
theorem expectedPosNCD_single (i : V) (t : ℕ) :
    expectedPosNCD net (ScenarioDistribution.single scen.demand scen.demand_nonneg ω₀)
        tStart plan i t =
      posNonCoveredDemand net scen.demand tStart plan i t ω₀ := by
  simp [expectedPosNCD]

@[simp]
theorem unitExpectedNCD_single (i : V) :
    unitExpectedNCD net (ScenarioDistribution.single scen.demand scen.demand_nonneg ω₀)
        tStart tEnd plan i =
      ∑ t ∈ Finset.Icc tStart tEnd, posNonCoveredDemand net scen.demand tStart plan i t ω₀ := by
  simp [unitExpectedNCD]

/-- Single-scenario evaluation of `objPhi1` at `ω₀`. -/
theorem objPhi1_single :
    objPhi1 net (ScenarioDistribution.single scen.demand scen.demand_nonneg ω₀)
        tStart tEnd plan =
      finsetMax Finset.univ fun i : V ↦
        ∑ t ∈ Finset.Icc tStart tEnd, posNonCoveredDemand net scen.demand tStart plan i t ω₀ := by
  rw [objPhi1_def]
  exact finsetMax_congr fun i _ ↦ unitExpectedNCD_single net scen tStart tEnd plan ω₀ i

/-- Single-scenario evaluation of `objPhi2` at `ω₀`. -/
theorem objPhi2_single :
    objPhi2 net (ScenarioDistribution.single scen.demand scen.demand_nonneg ω₀)
        tStart tEnd plan =
      finsetMax Finset.univ fun i : V ↦ finsetMax (Finset.Icc tStart tEnd) fun t ↦
        posNonCoveredDemand net scen.demand tStart plan i t ω₀ := by
  rw [objPhi2_def]
  refine finsetMax_congr fun i _ ↦ finsetMax_congr fun t _ ↦ ?_
  exact expectedPosNCD_single net scen tStart plan ω₀ i t

/-- Single-scenario evaluation of `objPhi3` at `ω₀`. -/
theorem objPhi3_single [Fintype R] (regions : R → Finset V) :
    objPhi3 regions net (ScenarioDistribution.single scen.demand scen.demand_nonneg ω₀)
        tStart tEnd plan =
      finsetMax Finset.univ fun k : R ↦ ∑ i ∈ regions k, ∑ t ∈ Finset.Icc tStart tEnd,
        posNonCoveredDemand net scen.demand tStart plan i t ω₀ := by
  rw [objPhi3_eq_max_sum_unitExpectedNCD]
  exact finsetMax_congr fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    unitExpectedNCD_single net scen tStart tEnd plan ω₀ i

/-- Single-scenario evaluation of `objPhi4` at `ω₀`. -/
theorem objPhi4_single :
    objPhi4 net (ScenarioDistribution.single scen.demand scen.demand_nonneg ω₀)
        tStart tEnd plan =
      ∑ i : V, ∑ t ∈ Finset.Icc tStart tEnd,
        posNonCoveredDemand net scen.demand tStart plan i t ω₀ := by
  simp [objPhi4]

end SingleEval

section Hierarchy

variable (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
  (plan : AllocationPlan V P)

/-- **Objective hierarchy (`Φ₂ ≤ Φ₁`)**: the worst unit-period expected non-covered demand never
exceeds the worst total unit expected non-covered demand. -/
theorem objPhi2_le_objPhi1 :
    objPhi2 net scen tStart tEnd plan ≤ objPhi1 net scen tStart tEnd plan := by
  rw [objPhi2_def, objPhi1_def]
  refine finsetMax_le_of_le Finset.univ fun i _ ↦ ?_
  exact finsetMax_le (unitExpectedNCD_nonneg net scen tStart tEnd plan i) fun t ht ↦
    expectedPosNCD_le_unitExpectedNCD net scen tStart tEnd plan i ht

/-- **Objective hierarchy (`Φ₁ ≤ Φ₃`)** when the regions cover every unit `i : V`. -/
theorem objPhi1_le_objPhi3 [Fintype R] (regions : R → Finset V)
    (hcov : ∀ i : V, ∃ k : R, i ∈ regions k) :
    objPhi1 net scen tStart tEnd plan ≤ objPhi3 regions net scen tStart tEnd plan := by
  rw [objPhi1_def, objPhi3_eq_max_sum_unitExpectedNCD]
  refine finsetMax_le (finsetMax_nonneg fun k _ ↦
    Finset.sum_nonneg fun i _ ↦ unitExpectedNCD_nonneg net scen tStart tEnd plan i) fun i _ ↦ ?_
  obtain ⟨k, hk⟩ := hcov i
  have hsingle : unitExpectedNCD net scen tStart tEnd plan i ≤
      ∑ i' ∈ regions k, unitExpectedNCD net scen tStart tEnd plan i' :=
    Finset.single_le_sum (fun i' _ ↦ unitExpectedNCD_nonneg net scen tStart tEnd plan i') hk
  exact hsingle.trans (le_finsetMax (fun k' ↦
    ∑ i' ∈ regions k', unitExpectedNCD net scen tStart tEnd plan i') (Finset.mem_univ k))

/-- **Objective hierarchy (`Φ₁ ≤ Φ₃` for a partition)** under `IsRegionPartition regions`. -/
theorem objPhi1_le_objPhi3_of_isRegionPartition [Fintype R] {regions : R → Finset V}
    (hpart : IsRegionPartition regions) :
    objPhi1 net scen tStart tEnd plan ≤ objPhi3 regions net scen tStart tEnd plan :=
  objPhi1_le_objPhi3 net scen tStart tEnd plan regions hpart.1

/-- **Objective hierarchy (`Φ₃ ≤ Φ₄`)**: every regional sum of nonnegative expected non-covered
demand is bounded above by the overall network total. -/
theorem objPhi3_le_objPhi4 [Fintype R] (regions : R → Finset V) :
    objPhi3 regions net scen tStart tEnd plan ≤ objPhi4 net scen tStart tEnd plan := by
  rw [objPhi3_eq_max_sum_unitExpectedNCD, objPhi4_eq_sum_unitExpectedNCD]
  refine finsetMax_le (Finset.sum_nonneg fun i _ ↦
    unitExpectedNCD_nonneg net scen tStart tEnd plan i) fun k _ ↦ ?_
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦
    unitExpectedNCD_nonneg net scen tStart tEnd plan i

/-- **Objective hierarchy (`Φ₁ ≤ Φ₄`)**: the worst unit expected non-covered demand is bounded
above by the total expected non-covered demand. -/
theorem objPhi1_le_objPhi4 :
    objPhi1 net scen tStart tEnd plan ≤ objPhi4 net scen tStart tEnd plan := by
  rw [objPhi1_def, objPhi4_eq_sum_unitExpectedNCD]
  exact finsetMax_le_sum fun i _ ↦ unitExpectedNCD_nonneg net scen tStart tEnd plan i

/-- **Objective hierarchy (`Φ₂ ≤ Φ₄`)**: transitivity of `Φ₂ ≤ Φ₁ ≤ Φ₄`. -/
theorem objPhi2_le_objPhi4 :
    objPhi2 net scen tStart tEnd plan ≤ objPhi4 net scen tStart tEnd plan :=
  (objPhi2_le_objPhi1 net scen tStart tEnd plan).trans
    (objPhi1_le_objPhi4 net scen tStart tEnd plan)

/-- When a single region covers all of `V` (as in Madrid's single regional group `N₁`), `Φ₃`
coincides with `Φ₄`. -/
theorem objPhi3_eq_objPhi4_of_unique [Fintype R] [Unique R] {regions : R → Finset V}
    (hpart : IsRegionPartition regions) :
    objPhi3 regions net scen tStart tEnd plan = objPhi4 net scen tStart tEnd plan := by
  rw [objPhi3_eq_max_sum_unitExpectedNCD, objPhi4_eq_sum_unitExpectedNCD,
    finsetMax_of_nonempty Finset.univ_nonempty]
  have hmax : Finset.univ.sup' Finset.univ_nonempty
      (fun k : R ↦ ∑ i ∈ regions k, unitExpectedNCD net scen tStart tEnd plan i) =
      ∑ i ∈ regions default, unitExpectedNCD net scen tStart tEnd plan i := by
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
      (Finset.le_sup' (fun k : R ↦ ∑ i ∈ regions k, unitExpectedNCD net scen tStart tEnd plan i)
        (Finset.mem_univ default))
    rw [Unique.eq_default k]
  rw [hmax]
  have hsum := sum_regions_eq_univ hpart (unitExpectedNCD net scen tStart tEnd plan)
  simpa [Fintype.sum_unique] using hsum

/-- On a single-period horizon (`tStart = tEnd`), `Φ₂` coincides with `Φ₁`. -/
theorem objPhi2_eq_objPhi1_of_single_period (t : ℕ) :
    objPhi2 net scen t t plan = objPhi1 net scen t t plan := by
  rw [objPhi2_def, objPhi1_def]
  refine finsetMax_congr fun i _ ↦ ?_
  have hmax : finsetMax (Finset.Icc t t) (expectedPosNCD net scen t plan i) =
      expectedPosNCD net scen t plan i t := by
    rw [finsetMax_of_nonempty ⟨t, Finset.left_mem_Icc.mpr le_rfl⟩]
    refine le_antisymm (Finset.sup'_le _ _ fun t' ht' ↦ ?_)
      (Finset.le_sup' (expectedPosNCD net scen t plan i) (Finset.left_mem_Icc.mpr le_rfl))
    rcases Finset.mem_Icc.mp ht' with ⟨h1, h2⟩
    rw [le_antisymm h2 h1]
  rw [hmax, unitExpectedNCD_eq_sum_expectedPosNCD, Finset.Icc_self, Finset.sum_singleton]

end Hierarchy

section DemandMonotonicity

variable (net : SupplyNetwork V P) {scen₁ scen₂ : ScenarioDistribution V Ω}
  (tStart tEnd : ℕ) (plan : AllocationPlan V P)

/-- Increasing demands pointwise increases `posNonCoveredDemand` for a fixed plan. -/
theorem posNonCoveredDemand_mono_demand
    (hd : ∀ i t ω, scen₁.demand i t ω ≤ scen₂.demand i t ω) (i : V) (t : ℕ) (ω : Ω) :
    posNonCoveredDemand net scen₁.demand tStart plan i t ω ≤
      posNonCoveredDemand net scen₂.demand tStart plan i t ω := by
  rw [posNonCoveredDemand_def, posNonCoveredDemand_def, nonCoveredDemand_def,
    nonCoveredDemand_def]
  exact max_le_max_left 0 (by linarith [hd i t ω])

private lemma unitExpectedNCD_mono_demand (hp : scen₁.prob = scen₂.prob)
    (hd : ∀ i t ω, scen₁.demand i t ω ≤ scen₂.demand i t ω) (i : V) :
    unitExpectedNCD net scen₁ tStart tEnd plan i ≤
      unitExpectedNCD net scen₂ tStart tEnd plan i := by
  rw [unitExpectedNCD_def, unitExpectedNCD_def]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  rw [hp]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦
    posNonCoveredDemand_mono_demand net tStart plan hd i t ω) (scen₂.prob_nonneg ω)

/-- Increasing demands pointwise (preserving scenario probabilities) increases `objPhi1`,
`objPhi2`, and `objPhi4` for any fixed plan. -/
theorem objPhi_mono_demand (hp : scen₁.prob = scen₂.prob)
    (hd : ∀ i t ω, scen₁.demand i t ω ≤ scen₂.demand i t ω) :
    objPhi1 net scen₁ tStart tEnd plan ≤ objPhi1 net scen₂ tStart tEnd plan ∧
      objPhi2 net scen₁ tStart tEnd plan ≤ objPhi2 net scen₂ tStart tEnd plan ∧
      objPhi4 net scen₁ tStart tEnd plan ≤ objPhi4 net scen₂ tStart tEnd plan := by
  have hexp : ∀ i t, expectedPosNCD net scen₁ tStart plan i t ≤
      expectedPosNCD net scen₂ tStart plan i t := by
    intro i t; rw [expectedPosNCD_def, expectedPosNCD_def]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    rw [hp]
    exact mul_le_mul_of_nonneg_left (posNonCoveredDemand_mono_demand net tStart plan hd i t ω)
      (scen₂.prob_nonneg ω)
  refine ⟨?_, ?_, ?_⟩
  · rw [objPhi1_def, objPhi1_def]
    exact finsetMax_le_of_le Finset.univ fun i _ ↦
      unitExpectedNCD_mono_demand net tStart tEnd plan hp hd i
  · rw [objPhi2_def, objPhi2_def]
    exact finsetMax_le_of_le Finset.univ fun i _ ↦
      finsetMax_le_of_le (Finset.Icc tStart tEnd) fun t _ ↦ hexp i t
  · rw [objPhi4_eq_sum_unitExpectedNCD, objPhi4_eq_sum_unitExpectedNCD]
    exact Finset.sum_le_sum fun i _ ↦ unitExpectedNCD_mono_demand net tStart tEnd plan hp hd i

/-- Increasing demands pointwise (preserving scenario probabilities) increases `objPhi3` for any
fixed plan and regional family. -/
theorem objPhi3_mono_demand [Fintype R] (regions : R → Finset V) (hp : scen₁.prob = scen₂.prob)
    (hd : ∀ i t ω, scen₁.demand i t ω ≤ scen₂.demand i t ω) :
    objPhi3 regions net scen₁ tStart tEnd plan ≤ objPhi3 regions net scen₂ tStart tEnd plan := by
  rw [objPhi3_eq_max_sum_unitExpectedNCD, objPhi3_eq_max_sum_unitExpectedNCD]
  exact finsetMax_le_of_le Finset.univ fun k _ ↦
    Finset.sum_le_sum fun i _ ↦ unitExpectedNCD_mono_demand net tStart tEnd plan hp hd i

end DemandMonotonicity

end SingleScenarioAndHierarchy

end Objectives

/-! ### Minimax Regret Formulations `(RegretP₀)` and `(RegretP)` -/

section Regret

variable {V P Ω : Type*} [Fintype V] [Fintype P] [Fintype Ω] [DecidableEq Ω]

/-- Single-scenario optimal objective value `Φ^*(ω)` over plans feasible for `{ω}` on
`[tStart, tEnd]`. -/
noncomputable def singleScenarioOpt (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (ω : Ω) : ℝ :=
  sInf {y : ℝ | ∃ p, IsFeasiblePlan net scen.demand {ω} tStart tEnd p ∧
    Φ (ScenarioDistribution.single scen.demand scen.demand_nonneg ω) tStart tEnd p = y}

/-- Definitional formula for `singleScenarioOpt`. -/
lemma singleScenarioOpt_def (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (ω : Ω) :
    singleScenarioOpt net scen tStart tEnd Φ ω =
      sInf {y : ℝ | ∃ p, IsFeasiblePlan net scen.demand {ω} tStart tEnd p ∧
        Φ (ScenarioDistribution.single scen.demand scen.demand_nonneg ω) tStart tEnd p = y} := rfl

/-- When scenario `{ω}` is feasible and `Φ` is truncation-invariant, `singleScenarioOpt` is the
exact attained minimum `IsLeast`. -/
theorem singleScenarioOpt_isLeast (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (hΦ : ∀ s p, Φ s tStart tEnd (p.restrict net tStart tEnd) = Φ s tStart tEnd p)
    {ω : Ω} (h_nonempty : ∃ p, IsFeasiblePlan net scen.demand {ω} tStart tEnd p) :
    IsLeast {y : ℝ | ∃ p, IsFeasiblePlan net scen.demand {ω} tStart tEnd p ∧
      Φ (ScenarioDistribution.single scen.demand scen.demand_nonneg ω) tStart tEnd p = y}
      (singleScenarioOpt net scen tStart tEnd Φ ω) := by
  let sω := ScenarioDistribution.single scen.demand scen.demand_nonneg ω
  obtain ⟨pStar, hpStar, hleast⟩ := exists_isLeast_of_feasible net scen.demand {ω} tStart tEnd
    (fun p ↦ Φ sω tStart tEnd p) (hΦ sω) h_nonempty
  have hsInf : singleScenarioOpt net scen tStart tEnd Φ ω = Φ sω tStart tEnd pStar :=
    hleast.csInf_eq
  rw [singleScenarioOpt_def, show sInf _ = Φ sω tStart tEnd pStar from hsInf]
  exact hleast

/-- Single-scenario optimality lower bound: `Φ^*(ω) ≤ Φ(p; {ω})` for every `{ω}`-feasible plan.
-/
theorem singleScenarioOpt_le_of_feasible (net : SupplyNetwork V P)
    (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (hΦ : ∀ s p, Φ s tStart tEnd (p.restrict net tStart tEnd) = Φ s tStart tEnd p)
    {ω : Ω} {plan : AllocationPlan V P}
    (hp : IsFeasiblePlan net scen.demand {ω} tStart tEnd plan) :
    singleScenarioOpt net scen tStart tEnd Φ ω ≤
      Φ (ScenarioDistribution.single scen.demand scen.demand_nonneg ω) tStart tEnd plan :=
  (singleScenarioOpt_isLeast net scen tStart tEnd Φ hΦ ⟨plan, hp⟩).2 ⟨plan, hp, rfl⟩

/-- Scenario regret `Φ^{Regret}(s, x, y; ω) = Φ(s, x, y; {ω}, [tStart, tEnd]) - Φ^*(ω)`. -/
noncomputable def regret (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (plan : AllocationPlan V P) (ω : Ω) : ℝ :=
  Φ (ScenarioDistribution.single scen.demand scen.demand_nonneg ω) tStart tEnd plan -
    singleScenarioOpt net scen tStart tEnd Φ ω

/-- Definitional formula for `regret`. -/
lemma regret_def (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (plan : AllocationPlan V P) (ω : Ω) :
    regret net scen tStart tEnd Φ plan ω =
      Φ (ScenarioDistribution.single scen.demand scen.demand_nonneg ω) tStart tEnd plan -
        singleScenarioOpt net scen tStart tEnd Φ ω := rfl

/-- Regret of a `{ω}`-feasible plan under a truncation-invariant objective is nonnegative. -/
theorem regret_nonneg_of_feasible (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (hΦ : ∀ s p, Φ s tStart tEnd (p.restrict net tStart tEnd) = Φ s tStart tEnd p)
    {ω : Ω} {plan : AllocationPlan V P}
    (hp : IsFeasiblePlan net scen.demand {ω} tStart tEnd plan) :
    0 ≤ regret net scen tStart tEnd Φ plan ω :=
  sub_nonneg.mpr (singleScenarioOpt_le_of_feasible net scen tStart tEnd Φ hΦ hp)

/-- Truncation invariance of `regret`. -/
theorem regret_restrict (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (hΦ : ∀ s p, Φ s tStart tEnd (p.restrict net tStart tEnd) = Φ s tStart tEnd p)
    (plan : AllocationPlan V P) (ω : Ω) :
    regret net scen tStart tEnd Φ (plan.restrict net tStart tEnd) ω =
      regret net scen tStart tEnd Φ plan ω := by
  rw [regret_def, regret_def, hΦ _ plan]

/-- Maximum regret `max_{ω ∈ Ω} Φ^{Regret}(s, x, y; ω)` minimized in `(RegretP₀)`. -/
noncomputable def maxRegret (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (plan : AllocationPlan V P) : ℝ :=
  finsetMax Finset.univ (regret net scen tStart tEnd Φ plan)

/-- Definitional formula for `maxRegret`. -/
lemma maxRegret_def (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (plan : AllocationPlan V P) :
    maxRegret net scen tStart tEnd Φ plan =
      finsetMax Finset.univ (regret net scen tStart tEnd Φ plan) := rfl

/-- Nonnegativity of `maxRegret` for any plan feasible across all scenarios in `scen`. -/
theorem maxRegret_nonneg_of_feasible (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (hΦ : ∀ s p, Φ s tStart tEnd (p.restrict net tStart tEnd) = Φ s tStart tEnd p)
    {plan : AllocationPlan V P} (hp : IsFeasiblePlan net scen.demand Finset.univ tStart tEnd plan) :
    0 ≤ maxRegret net scen tStart tEnd Φ plan := by
  rw [maxRegret_def]
  exact finsetMax_nonneg fun ω _ ↦
    regret_nonneg_of_feasible net scen tStart tEnd Φ hΦ (hp.mono_scenarios (Finset.subset_univ {ω}))

/-- Truncation invariance of `maxRegret`. -/
theorem maxRegret_restrict (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (hΦ : ∀ s p, Φ s tStart tEnd (p.restrict net tStart tEnd) = Φ s tStart tEnd p)
    (plan : AllocationPlan V P) :
    maxRegret net scen tStart tEnd Φ (plan.restrict net tStart tEnd) =
      maxRegret net scen tStart tEnd Φ plan := by
  rw [maxRegret_def, maxRegret_def]
  exact finsetMax_congr fun ω _ ↦ regret_restrict net scen tStart tEnd Φ hΦ plan ω

/-- **Attainment of `(RegretP₀)`**: any nonempty feasible set attains the minimax regret minimum.
-/
theorem exists_isLeast_maxRegret (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (hΦ : ∀ s p, Φ s tStart tEnd (p.restrict net tStart tEnd) = Φ s tStart tEnd p)
    (h_nonempty : ∃ p, IsFeasiblePlan net scen.demand Finset.univ tStart tEnd p) :
    ∃ pStar, IsFeasiblePlan net scen.demand Finset.univ tStart tEnd pStar ∧
      IsLeast {y : ℝ | ∃ p, IsFeasiblePlan net scen.demand Finset.univ tStart tEnd p ∧
        maxRegret net scen tStart tEnd Φ p = y}
        (maxRegret net scen tStart tEnd Φ pStar) :=
  exists_isLeast_of_feasible net scen.demand Finset.univ tStart tEnd
    (maxRegret net scen tStart tEnd Φ)
    (fun p ↦ maxRegret_restrict net scen tStart tEnd Φ hΦ p) h_nonempty

/-- Epigraph feasibility predicate for `(RegretP)`: `plan` is globally feasible on `[tStart, tEnd]`
and `α ≥ Φ(plan; {ω}) - Φ^*(ω)` for every `ω ∈ Ω`. -/
def IsRegretEpigraphFeasible (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (α : ℝ) (plan : AllocationPlan V P) : Prop :=
  IsFeasiblePlan net scen.demand Finset.univ tStart tEnd plan ∧
    ∀ ω : Ω, regret net scen tStart tEnd Φ plan ω ≤ α

/-- Definitional formula for `IsRegretEpigraphFeasible`. -/
lemma isRegretEpigraphFeasible_def (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (α : ℝ) (plan : AllocationPlan V P) :
    IsRegretEpigraphFeasible net scen tStart tEnd Φ α plan =
      (IsFeasiblePlan net scen.demand Finset.univ tStart tEnd plan ∧
        ∀ ω : Ω, regret net scen tStart tEnd Φ plan ω ≤ α) := rfl

/-- Pointwise equivalence relating `(RegretP)` epigraph constraints and `maxRegret`. -/
theorem isRegretEpigraphFeasible_iff (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (α : ℝ) (plan : AllocationPlan V P) :
    IsRegretEpigraphFeasible net scen tStart tEnd Φ α plan ↔
      IsFeasiblePlan net scen.demand Finset.univ tStart tEnd plan ∧
        maxRegret net scen tStart tEnd Φ plan ≤ α := by
  have : Nonempty Ω := scen.nonempty
  rw [isRegretEpigraphFeasible_def, maxRegret_def,
    finsetMax_le_iff_of_nonempty Finset.univ_nonempty]
  simp

/-- **Exact equivalence between `(RegretP₀)` and `(RegretP)`**: `(αStar, pStar)` is an optimal
solution of `(RegretP)` if and only if `pStar` is an optimal solution of `(RegretP₀)` and
`αStar = maxRegret net scen tStart tEnd Φ pStar`. -/
theorem regretEpigraph_isLeast_iff (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (αStar : ℝ) (pStar : AllocationPlan V P) :
    (IsRegretEpigraphFeasible net scen tStart tEnd Φ αStar pStar ∧
      IsLeast {α : ℝ | ∃ p, IsRegretEpigraphFeasible net scen tStart tEnd Φ α p} αStar) ↔
    (IsFeasiblePlan net scen.demand Finset.univ tStart tEnd pStar ∧
      αStar = maxRegret net scen tStart tEnd Φ pStar ∧
      IsLeast {y : ℝ | ∃ p, IsFeasiblePlan net scen.demand Finset.univ tStart tEnd p ∧
        maxRegret net scen tStart tEnd Φ p = y}
        (maxRegret net scen tStart tEnd Φ pStar)) := by
  let S0 := {y : ℝ | ∃ p, IsFeasiblePlan net scen.demand Finset.univ tStart tEnd p ∧
    maxRegret net scen tStart tEnd Φ p = y}
  let Sep := {α : ℝ | ∃ p, IsRegretEpigraphFeasible net scen tStart tEnd Φ α p}
  have hmem : ∀ {p α}, IsRegretEpigraphFeasible net scen tStart tEnd Φ α p ↔
      IsFeasiblePlan net scen.demand Finset.univ tStart tEnd p ∧
        maxRegret net scen tStart tEnd Φ p ≤ α := fun {p α} ↦
    isRegretEpigraphFeasible_iff net scen tStart tEnd Φ α p
  constructor
  · rintro ⟨hep, hα_mem, hα_lb⟩
    rw [hmem] at hep
    rcases hep with ⟨hp_feas, hmr_le⟩
    have hmr_in_ep : maxRegret net scen tStart tEnd Φ pStar ∈ Sep :=
      ⟨pStar, (hmem).mpr ⟨hp_feas, le_rfl⟩⟩
    have hα_le_mr : αStar ≤ maxRegret net scen tStart tEnd Φ pStar := hα_lb hmr_in_ep
    have hα_eq : αStar = maxRegret net scen tStart tEnd Φ pStar := le_antisymm hα_le_mr hmr_le
    refine ⟨hp_feas, hα_eq, ⟨pStar, hp_feas, rfl⟩, ?_⟩
    rintro y ⟨p, hp, rfl⟩
    have hp_ep : maxRegret net scen tStart tEnd Φ p ∈ Sep := ⟨p, (hmem).mpr ⟨hp, le_rfl⟩⟩
    exact hα_eq ▸ hα_lb hp_ep
  · rintro ⟨hp_feas, rfl, _, hm_lb⟩
    have hep : IsRegretEpigraphFeasible net scen tStart tEnd Φ
        (maxRegret net scen tStart tEnd Φ pStar) pStar :=
      (hmem).mpr ⟨hp_feas, le_rfl⟩
    refine ⟨hep, ⟨pStar, hep⟩, ?_⟩
    rintro α ⟨p, hp⟩
    rw [hmem] at hp
    exact (hm_lb ⟨p, hp.1, rfl⟩).trans hp.2

/-- **Existence of optimal epigraph solution for `(RegretP)`**: whenever `(StochP)` is feasible,
`(RegretP)` attains the exact minimax regret value. -/
theorem exists_isLeast_regretEpigraph (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (tStart tEnd : ℕ) (Φ : ScenarioDistribution V Ω → ℕ → ℕ → AllocationPlan V P → ℝ)
    (hΦ : ∀ s p, Φ s tStart tEnd (p.restrict net tStart tEnd) = Φ s tStart tEnd p)
    (h_nonempty : ∃ p, IsFeasiblePlan net scen.demand Finset.univ tStart tEnd p) :
    ∃ pStar, IsRegretEpigraphFeasible net scen tStart tEnd Φ
        (maxRegret net scen tStart tEnd Φ pStar) pStar ∧
      IsLeast {α : ℝ | ∃ p, IsRegretEpigraphFeasible net scen tStart tEnd Φ α p}
        (maxRegret net scen tStart tEnd Φ pStar) := by
  obtain ⟨pStar, hpStar, hleast⟩ := exists_isLeast_maxRegret net scen tStart tEnd Φ hΦ h_nonempty
  exact ⟨pStar, (regretEpigraph_isLeast_iff net scen tStart tEnd Φ _ pStar).mpr
    ⟨hpStar, rfl, hleast⟩⟩

/-- **Minimax-regret attainment (`(RegretP)` and `(RegretP₀)`) for `Φ₁`**. -/
theorem exists_isLeast_regretEpigraph_objPhi1 (net : SupplyNetwork V P)
    (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (h_nonempty : ∃ p, IsFeasiblePlan net scen.demand Finset.univ tStart tEnd p) :
    ∃ pStar, IsRegretEpigraphFeasible net scen tStart tEnd (objPhi1 net)
        (maxRegret net scen tStart tEnd (objPhi1 net) pStar) pStar ∧
      IsLeast {α : ℝ | ∃ p, IsRegretEpigraphFeasible net scen tStart tEnd (objPhi1 net) α p}
        (maxRegret net scen tStart tEnd (objPhi1 net) pStar) :=
  exists_isLeast_regretEpigraph net scen tStart tEnd (objPhi1 net)
    (fun s p ↦ objPhi1_restrict net s tStart tEnd p) h_nonempty

/-- **Minimax-regret attainment (`(RegretP)` and `(RegretP₀)`) for `Φ₂`**. -/
theorem exists_isLeast_regretEpigraph_objPhi2 (net : SupplyNetwork V P)
    (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (h_nonempty : ∃ p, IsFeasiblePlan net scen.demand Finset.univ tStart tEnd p) :
    ∃ pStar, IsRegretEpigraphFeasible net scen tStart tEnd (objPhi2 net)
        (maxRegret net scen tStart tEnd (objPhi2 net) pStar) pStar ∧
      IsLeast {α : ℝ | ∃ p, IsRegretEpigraphFeasible net scen tStart tEnd (objPhi2 net) α p}
        (maxRegret net scen tStart tEnd (objPhi2 net) pStar) :=
  exists_isLeast_regretEpigraph net scen tStart tEnd (objPhi2 net)
    (fun s p ↦ objPhi2_restrict net s tStart tEnd p) h_nonempty

/-- **Minimax-regret attainment (`(RegretP)` and `(RegretP₀)`) for `Φ₃`**. -/
theorem exists_isLeast_regretEpigraph_objPhi3 {R : Type*} [Fintype R] (regions : R → Finset V)
    (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (h_nonempty : ∃ p, IsFeasiblePlan net scen.demand Finset.univ tStart tEnd p) :
    ∃ pStar, IsRegretEpigraphFeasible net scen tStart tEnd (objPhi3 regions net)
        (maxRegret net scen tStart tEnd (objPhi3 regions net) pStar) pStar ∧
      IsLeast {α : ℝ |
          ∃ p, IsRegretEpigraphFeasible net scen tStart tEnd (objPhi3 regions net) α p}
        (maxRegret net scen tStart tEnd (objPhi3 regions net) pStar) :=
  exists_isLeast_regretEpigraph net scen tStart tEnd (objPhi3 regions net)
    (fun s p ↦ objPhi3_restrict net s tStart tEnd p regions) h_nonempty

/-- **Minimax-regret attainment (`(RegretP)` and `(RegretP₀)`) for `Φ₄`**. -/
theorem exists_isLeast_regretEpigraph_objPhi4 (net : SupplyNetwork V P)
    (scen : ScenarioDistribution V Ω) (tStart tEnd : ℕ)
    (h_nonempty : ∃ p, IsFeasiblePlan net scen.demand Finset.univ tStart tEnd p) :
    ∃ pStar, IsRegretEpigraphFeasible net scen tStart tEnd (objPhi4 net)
        (maxRegret net scen tStart tEnd (objPhi4 net) pStar) pStar ∧
      IsLeast {α : ℝ | ∃ p, IsRegretEpigraphFeasible net scen tStart tEnd (objPhi4 net) α p}
        (maxRegret net scen tStart tEnd (objPhi4 net) pStar) :=
  exists_isLeast_regretEpigraph net scen tStart tEnd (objPhi4 net)
    (fun s p ↦ objPhi4_restrict net s tStart tEnd p) h_nonempty

end Regret

/-! ### Redistribution vs. No-Redistribution Bounds and Witness Separation -/

section NoRedistributionComparison

variable {V P Ω R : Type*} [Fintype V] [Fintype P] [Fintype Ω]

/-- **General redistribution advantage**: for any truncation-invariant objective `F`, the minimum
over all globally feasible plans is at most the minimum over globally feasible plans without
redistribution (`x = 0, y = 0`). -/
theorem noRedist_le_global_opt (net : SupplyNetwork V P) (scen : ScenarioDistribution V Ω)
    (q : ℕ) (F : AllocationPlan V P → ℝ)
    (hF : ∀ p, F (p.restrict net 1 q) = F p)
    (h_nr_nonempty : ∃ p, p.IsNoRedistribution ∧ IsGloballyFeasible net scen q p) :
    (∃ pOpt, IsGloballyFeasible net scen q pOpt ∧
      IsLeast {y : ℝ | ∃ p, IsGloballyFeasible net scen q p ∧ F p = y} (F pOpt)) ∧
    (∀ pNR, pNR.IsNoRedistribution → IsGloballyFeasible net scen q pNR →
      sInf {y : ℝ | ∃ p, IsGloballyFeasible net scen q p ∧ F p = y} ≤ F pNR) := by
  obtain ⟨p0, _, hp0⟩ := h_nr_nonempty
  obtain ⟨pOpt, hpOpt, hleast⟩ :=
    exists_isLeast_of_feasible net scen.demand Finset.univ 1 q F hF ⟨p0, hp0⟩
  simp_rw [isGloballyFeasible_def] at hpOpt ⊢
  refine ⟨⟨pOpt, hpOpt, hleast⟩, fun pNR _ hpNR ↦ ?_⟩
  rw [hleast.csInf_eq]
  exact hleast.2 ⟨pNR, hpNR, rfl⟩

private lemma twoHospital_share_bound (plan : AllocationPlan (Fin 2) (Fin 1))
    (hc4 : ConstraintC4 twoHospitalNetwork 1 3 plan) {t : ℕ} (ht : t ∈ Finset.Icc 1 3) :
    plan.share 1 0 t ≤ twoHospitalNetwork.extraStock 0 t := by
  have h := hc4 0 t ht
  change ∑ i ∈ Finset.univ, plan.share i 0 t = _ at h
  rw [Fin.sum_univ_two] at h
  omega

private lemma twoHospital_noRedist_cumStock_le (plan : AllocationPlan (Fin 2) (Fin 1))
    (hc4 : ConstraintC4 twoHospitalNetwork 1 3 plan) :
    cumStock twoHospitalNetwork 1 plan 1 3 ≤ 4 := by
  rw [cumStock_def]
  have hfil : (@Finset.filter (Fin 1) (fun k ↦ (1 : Fin 2) ∈ twoHospitalNetwork.groupNodes k)
      (fun _ ↦ Classical.propDecidable _) Finset.univ) = Finset.univ := by
    ext k; simp
  rw [hfil, Fin.sum_univ_one]
  have hs1 := twoHospital_share_bound plan hc4 (by decide : 1 ∈ Finset.Icc 1 3)
  have hs2 := twoHospital_share_bound plan hc4 (by decide : 2 ∈ Finset.Icc 1 3)
  have hs3 := twoHospital_share_bound plan hc4 (by decide : 3 ∈ Finset.Icc 1 3)
  have hsum : (∑ t' ∈ Finset.Icc 1 3, (plan.share 1 0 t' : ℝ)) ≤ 3 := by
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    have hs1' : (plan.share 1 0 1 : ℝ) ≤ 2 := by exact_mod_cast hs1.trans (by simp)
    have hs2' : (plan.share 1 0 2 : ℝ) ≤ 1 := by exact_mod_cast hs2.trans (by simp)
    have hs3' : (plan.share 1 0 3 : ℝ) ≤ 0 := by exact_mod_cast hs3.trans (by simp)
    linarith
  have hinit : twoHospitalNetwork.initStock 1 = 1 := by simp
  linarith

private lemma twoHospital_plan_posNCD (i : Fin 2) {t : ℕ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3)
    (ω : Fin 3) :
    posNonCoveredDemand twoHospitalNetwork twoHospitalScenario.demand 1 twoHospitalPlan i t ω =
      if i = 1 ∧ t = 3 ∧ ω = 1 then 2 else 0 := by
  have hstock := twoHospital_cumStock_plan_aux i ht1 ht3
  have hrecv := twoHospital_cumReceived_plan_aux i ht1 ht3
  have hdeliv := twoHospital_cumDelivered_plan_aux i ht1 ht3
  rw [posNonCoveredDemand_def, nonCoveredDemand_def, hstock, hrecv, hdeliv]
  fin_cases i <;> interval_cases t <;> fin_cases ω <;>
    simp [pessimisticDemand_def, optimisticDemand_def, twoHospitalRealDemand_def] <;>
    norm_num
where
  twoHospital_cumStock_plan_aux (i : Fin 2) {t : ℕ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
      cumStock twoHospitalNetwork 1 twoHospitalPlan i t =
        if i = 0 then 10 else if t = 1 then 3 else 4 := by
    rw [cumStock_def, show @Finset.filter (Fin 1)
      (fun k ↦ i ∈ twoHospitalNetwork.groupNodes k)
      (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ from
        Finset.ext fun _ ↦ by simp, Fin.sum_univ_one]
    fin_cases i <;> dsimp
    · simp
    · have hcast := congrArg (Nat.cast : ℕ → ℝ) (show (∑ t' ∈ Finset.Icc 1 t,
        twoHospitalPlan.share 1 0 t') = if t = 1 then 2 else 3 by
        simp only [twoHospitalPlan_share, ↓reduceIte]; interval_cases t <;> decide)
      push_cast at hcast; simp only [twoHospitalPlan_share, ↓reduceIte] at hcast
      rw [hcast]; split_ifs <;> norm_num
  twoHospital_cumReceived_plan_aux (i : Fin 2) {t : ℕ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
      cumReceived twoHospitalNetwork 1 twoHospitalPlan i t =
        if i = 1 ∧ t = 3 then 3 else 0 := by
    have h1 : (∑ t' ∈ @Finset.filter ℕ
        (fun t' ↦ (t' : ℝ) + twoHospitalNetwork.shortestPathLength 1 i ≤ (t : ℝ))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 t),
        (twoHospitalPlan.ship 1 i t' : ℝ)) = 0 :=
      Finset.sum_eq_zero fun t' _ ↦ by simp
    have hreach : twoHospitalNetwork.inReachable i = Finset.univ := by
      ext j; simp only [WeightedDigraph.mem_inReachable, Finset.mem_univ, iff_true]
      exact completeWeightedDigraph_reachable _ _ j i
    rw [cumReceived_def, hreach, Fin.sum_univ_two, h1, add_zero]
    fin_cases i <;> dsimp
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
  twoHospital_cumDelivered_plan_aux (i : Fin 2) {t : ℕ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
      cumDelivered twoHospitalNetwork 1 twoHospitalPlan i t = if i = 0 then 3 else 0 := by
    have hreach : twoHospitalNetwork.outReachable i = Finset.univ := by
      ext j; simp only [WeightedDigraph.mem_outReachable, Finset.mem_univ, iff_true]
      exact completeWeightedDigraph_reachable _ _ i j
    rw [cumDelivered_def, hreach, Fin.sum_univ_two]
    fin_cases i <;> dsimp
    · have hcast : (∑ t' ∈ Finset.Icc 1 t,
          ((if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 ∧ t' = 1 then 3 else 0 : ℕ) : ℝ)) = 3 := by
        exact_mod_cast show (∑ t' ∈ Finset.Icc 1 t,
          if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 ∧ t' = 1 then 3 else 0) = 3 by
          interval_cases t <;> decide
      rw [hcast]; simp
    · simp

private lemma twoHospital_plan_objPhi4 :
    objPhi4 twoHospitalNetwork twoHospitalScenario 1 3 twoHospitalPlan = 1 / 2 := by
  rw [objPhi4_def, Fin.sum_univ_three]
  have hsum : ∀ ω : Fin 3, (∑ i : Fin 2, ∑ t ∈ Finset.Icc 1 3,
      posNonCoveredDemand twoHospitalNetwork twoHospitalScenario.demand 1 twoHospitalPlan i t ω) =
      if ω = 1 then 2 else 0 := by
    intro ω
    rw [Fin.sum_univ_two, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    rw [twoHospital_plan_posNCD 0 (by decide) (by decide) ω,
      twoHospital_plan_posNCD 0 (by decide) (by decide) ω,
      twoHospital_plan_posNCD 0 (by decide) (by decide) ω,
      twoHospital_plan_posNCD 1 (by decide) (by decide) ω,
      twoHospital_plan_posNCD 1 (by decide) (by decide) ω,
      twoHospital_plan_posNCD 1 (by decide) (by decide) ω]
    fin_cases ω <;> norm_num
  rw [hsum 0, hsum 1, hsum 2]
  simp
  norm_num

private lemma twoHospital_noRedist_expected_ge {nr : AllocationPlan (Fin 2) (Fin 1)}
    (hnr : nr.IsNoRedistribution)
    (hfeas : IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 nr) :
    9 / 4 ≤ expectedPosNCD twoHospitalNetwork twoHospitalScenario 1 nr 1 3 := by
  have hS := twoHospital_noRedist_cumStock_le nr hfeas.c4
  have hD : cumDelivered twoHospitalNetwork 1 nr 1 3 = 0 :=
    cumDelivered_eq_zero_of_isNoRedistribution twoHospitalNetwork 1 hnr 1 3
  have hR : cumReceived twoHospitalNetwork 1 nr 1 3 = 0 :=
    cumReceived_eq_zero_of_isNoRedistribution twoHospitalNetwork 1 hnr 1 3
  have hpos0 :
      2 ≤ posNonCoveredDemand twoHospitalNetwork twoHospitalScenario.demand 1 nr 1 3 0 := by
    rw [posNonCoveredDemand_def]
    refine le_max_of_le_right ?_
    rw [nonCoveredDemand_def, hD, hR]
    have hd0 : twoHospitalScenario.demand 1 3 0 = 6 := by
      simp [twoHospitalRealDemand_def]
    linarith
  have hpos1 :
      5 ≤ posNonCoveredDemand twoHospitalNetwork twoHospitalScenario.demand 1 nr 1 3 1 := by
    rw [posNonCoveredDemand_def]
    refine le_max_of_le_right ?_
    rw [nonCoveredDemand_def, hD, hR]
    have hd1 : twoHospitalScenario.demand 1 3 1 = 9 := by
      simp [twoHospitalRealDemand_def, pessimisticDemand_def]; norm_num
    linarith
  have hpos2 :
      0 ≤ posNonCoveredDemand twoHospitalNetwork twoHospitalScenario.demand 1 nr 1 3 2 :=
    posNonCoveredDemand_nonneg _ _ _ _ _ _ _
  rw [expectedPosNCD_def, Fin.sum_univ_three]
  have hp0 : twoHospitalScenario.prob 0 = 1 / 2 := by simp
  have hp1 : twoHospitalScenario.prob 1 = 1 / 4 := by simp
  have hp2 : twoHospitalScenario.prob 2 = 1 / 4 := by simp
  rw [hp0, hp1, hp2]
  linarith

/-- **Strict separation on `twoHospitalNetwork`**: redistribution yields `Φ₁, Φ₂, Φ₄ = 1 / 2`
while every feasible without-redistribution plan incurs at least `9 / 4` on `Φ₁`, `Φ₂`, `Φ₄` (and
on `Φ₃` whenever hospital `1` lies in some region). Moreover, both `(StochP)` and `(RegretP)`
attain finite optima under `Φ₁`–`Φ₄`. -/
theorem twoHospital_obj_strict_lt_noRedist [Fintype R] (regions : R → Finset (Fin 2))
    (hk1 : ∃ k : R, (1 : Fin 2) ∈ regions k)
    {nr : AllocationPlan (Fin 2) (Fin 1)} (hnr : nr.IsNoRedistribution)
    (hfeas : IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 nr) :
    objPhi1 twoHospitalNetwork twoHospitalScenario 1 3 twoHospitalPlan = 1 / 2 ∧
      objPhi2 twoHospitalNetwork twoHospitalScenario 1 3 twoHospitalPlan = 1 / 2 ∧
      objPhi3 regions twoHospitalNetwork twoHospitalScenario 1 3 twoHospitalPlan ≤ 1 / 2 ∧
      objPhi4 twoHospitalNetwork twoHospitalScenario 1 3 twoHospitalPlan = 1 / 2 ∧
      9 / 4 ≤ objPhi2 twoHospitalNetwork twoHospitalScenario 1 3 nr ∧
      9 / 4 ≤ objPhi1 twoHospitalNetwork twoHospitalScenario 1 3 nr ∧
      9 / 4 ≤ objPhi3 regions twoHospitalNetwork twoHospitalScenario 1 3 nr ∧
      9 / 4 ≤ objPhi4 twoHospitalNetwork twoHospitalScenario 1 3 nr := by
  have h4 := twoHospital_plan_objPhi4
  have h2_ge : 1 / 2 ≤ objPhi2 twoHospitalNetwork twoHospitalScenario 1 3 twoHospitalPlan := by
    have hinner : expectedPosNCD twoHospitalNetwork twoHospitalScenario 1 twoHospitalPlan 1 3 ≤
        finsetMax (Finset.Icc 1 3)
          (expectedPosNCD twoHospitalNetwork twoHospitalScenario 1 twoHospitalPlan 1) :=
      le_finsetMax _ (by decide)
    have houter := hinner.trans (le_finsetMax (fun i ↦ finsetMax (Finset.Icc 1 3)
      (expectedPosNCD twoHospitalNetwork twoHospitalScenario 1 twoHospitalPlan i))
      (Finset.mem_univ (1 : Fin 2)))
    have hexp13 :
        expectedPosNCD twoHospitalNetwork twoHospitalScenario 1 twoHospitalPlan 1 3 = 1 / 2 := by
      rw [expectedPosNCD_def, Fin.sum_univ_three]
      rw [twoHospital_plan_posNCD 1 (by decide) (by decide) 0,
        twoHospital_plan_posNCD 1 (by decide) (by decide) 1,
        twoHospital_plan_posNCD 1 (by decide) (by decide) 2]
      simp
      norm_num
    rw [objPhi2_def]; linarith
  have h1_le_4 := objPhi1_le_objPhi4 twoHospitalNetwork twoHospitalScenario 1 3 twoHospitalPlan
  have h2_le_1 := objPhi2_le_objPhi1 twoHospitalNetwork twoHospitalScenario 1 3 twoHospitalPlan
  have h3_le_4 := objPhi3_le_objPhi4 twoHospitalNetwork twoHospitalScenario 1 3 twoHospitalPlan
    regions
  have h1_eq : objPhi1 twoHospitalNetwork twoHospitalScenario 1 3 twoHospitalPlan = 1 / 2 := by
    linarith
  have h2_eq : objPhi2 twoHospitalNetwork twoHospitalScenario 1 3 twoHospitalPlan = 1 / 2 := by
    linarith
  have h3_le : objPhi3 regions twoHospitalNetwork twoHospitalScenario 1 3 twoHospitalPlan ≤ 1 / 2 :=
    h4 ▸ h3_le_4
  have hnr_exp := twoHospital_noRedist_expected_ge hnr hfeas
  have hnr2 : 9 / 4 ≤ objPhi2 twoHospitalNetwork twoHospitalScenario 1 3 nr := by
    rw [objPhi2_def]
    exact hnr_exp.trans ((le_finsetMax
      (expectedPosNCD twoHospitalNetwork twoHospitalScenario 1 nr 1)
      (by decide : 3 ∈ Finset.Icc 1 3)).trans (le_finsetMax (fun i ↦ finsetMax (Finset.Icc 1 3)
        (expectedPosNCD twoHospitalNetwork twoHospitalScenario 1 nr i))
        (Finset.mem_univ (1 : Fin 2))))
  have hnr1 : 9 / 4 ≤ objPhi1 twoHospitalNetwork twoHospitalScenario 1 3 nr :=
    hnr2.trans (objPhi2_le_objPhi1 twoHospitalNetwork twoHospitalScenario 1 3 nr)
  have hnr4 : 9 / 4 ≤ objPhi4 twoHospitalNetwork twoHospitalScenario 1 3 nr :=
    hnr1.trans (objPhi1_le_objPhi4 twoHospitalNetwork twoHospitalScenario 1 3 nr)
  have hnr3 : 9 / 4 ≤ objPhi3 regions twoHospitalNetwork twoHospitalScenario 1 3 nr := by
    obtain ⟨k, hk⟩ := hk1
    rw [objPhi3_eq_max_sum_unitExpectedNCD]
    have hle1 : 9 / 4 ≤ unitExpectedNCD twoHospitalNetwork twoHospitalScenario 1 3 nr 1 :=
      hnr_exp.trans (expectedPosNCD_le_unitExpectedNCD twoHospitalNetwork twoHospitalScenario 1 3 nr
        1 (by decide))
    have hle2 : unitExpectedNCD twoHospitalNetwork twoHospitalScenario 1 3 nr 1 ≤
        ∑ i ∈ regions k, unitExpectedNCD twoHospitalNetwork twoHospitalScenario 1 3 nr i :=
      Finset.single_le_sum (fun i _ ↦
        unitExpectedNCD_nonneg twoHospitalNetwork twoHospitalScenario 1 3 nr i) hk
    exact (hle1.trans hle2).trans (le_finsetMax (fun k' ↦ ∑ i ∈ regions k',
      unitExpectedNCD twoHospitalNetwork twoHospitalScenario 1 3 nr i) (Finset.mem_univ k))
  exact ⟨h1_eq, h2_eq, h3_le, h4, hnr2, hnr1, hnr3, hnr4⟩

/-- Non-vacuous attainment of global `(StochP)` and `(RegretP)` optima on `twoHospitalNetwork` for
all four objectives `Φ₁`–`Φ₄`. -/
theorem twoHospital_opt_and_regret_nonempty [Fintype R] (regions : R → Finset (Fin 2)) :
    (∃ p1, IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 p1 ∧
      IsLeast {y : ℝ | ∃ p, IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 p ∧
        objPhi1 twoHospitalNetwork twoHospitalScenario 1 3 p = y}
        (objPhi1 twoHospitalNetwork twoHospitalScenario 1 3 p1)) ∧
    (∃ p2, IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 p2 ∧
      IsLeast {y : ℝ | ∃ p, IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 p ∧
        objPhi2 twoHospitalNetwork twoHospitalScenario 1 3 p = y}
        (objPhi2 twoHospitalNetwork twoHospitalScenario 1 3 p2)) ∧
    (∃ p3, IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 p3 ∧
      IsLeast {y : ℝ | ∃ p, IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 p ∧
        objPhi3 regions twoHospitalNetwork twoHospitalScenario 1 3 p = y}
        (objPhi3 regions twoHospitalNetwork twoHospitalScenario 1 3 p3)) ∧
    (∃ p4, IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 p4 ∧
      IsLeast {y : ℝ | ∃ p, IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 p ∧
        objPhi4 twoHospitalNetwork twoHospitalScenario 1 3 p = y}
        (objPhi4 twoHospitalNetwork twoHospitalScenario 1 3 p4)) ∧
    (∃ r1, IsRegretEpigraphFeasible twoHospitalNetwork twoHospitalScenario 1 3
        (objPhi1 twoHospitalNetwork)
        (maxRegret twoHospitalNetwork twoHospitalScenario 1 3 (objPhi1 twoHospitalNetwork) r1) r1) ∧
    (∃ r4, IsRegretEpigraphFeasible twoHospitalNetwork twoHospitalScenario 1 3
        (objPhi4 twoHospitalNetwork)
        (maxRegret twoHospitalNetwork twoHospitalScenario 1 3
          (objPhi4 twoHospitalNetwork) r4) r4) := by
  have hne : ∃ p, IsFeasiblePlan twoHospitalNetwork twoHospitalScenario.demand Finset.univ 1 3 p :=
    ⟨twoHospitalPlan, twoHospital_spec.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [isGloballyFeasible_def] using
      exists_isLeast_objPhi1 twoHospitalNetwork twoHospitalScenario 1 3 Finset.univ hne
  · simpa [isGloballyFeasible_def] using
      exists_isLeast_objPhi2 twoHospitalNetwork twoHospitalScenario 1 3 Finset.univ hne
  · simpa [isGloballyFeasible_def] using
      exists_isLeast_objPhi3 twoHospitalNetwork twoHospitalScenario 1 3 regions Finset.univ hne
  · simpa [isGloballyFeasible_def] using
      exists_isLeast_objPhi4 twoHospitalNetwork twoHospitalScenario 1 3 Finset.univ hne
  · obtain ⟨r1, hr1, _⟩ :=
      exists_isLeast_regretEpigraph_objPhi1 twoHospitalNetwork twoHospitalScenario 1 3 hne
    exact ⟨r1, hr1⟩
  · obtain ⟨r4, hr4, _⟩ :=
      exists_isLeast_regretEpigraph_objPhi4 twoHospitalNetwork twoHospitalScenario 1 3 hne
    exact ⟨r4, hr4⟩

end NoRedistributionComparison

end Papers.arxiv_2012_02062
