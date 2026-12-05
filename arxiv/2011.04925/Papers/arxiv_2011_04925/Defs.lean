module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar El Housni, Vineet Goyal, David Shmoys,
   "On the Power of Static Assignment Policies for Robust Facility Location Problems",
   arXiv:2011.04925v1, https://arxiv.org/abs/2011.04925v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Core Formulations and Data Structures for Robust Facility Location

This module defines the metric distances, budgeted demand uncertainty set $\mathcal{C}^k$,
integer programs (`(URFL)`, `(SCRFL)`), linear relaxations (`(LP-URFL)`, `(LP-SCRFL)`), static
assignment policy restrictions (`(Static-URFL)`, `(Static-SCRFL)`), compact dualized linear
programs (Equation (3), Equation (5), and Equation (6)), and client-partition cluster records for
El Housni, Goyal, and Shmoys (`arXiv:2011.04925v1`).

## Source correspondence

- `samplepaper.tex` (`arXiv:2011.04925v1`):
  - Section 1.1 (lines 174–179): metric space setup and uncertainty set $\mathcal{C}^k$.
  - Section 2.1 (`(URFL)`, lines 253–260; line 291): `(URFL)` and `(LP-URFL)`.
  - Section 2.2 (Equation (1), `(Static-URFL)`, Equation (3), lines 308–402):
    static assignment policy, `(Static-URFL)`, and compact LP formulation.
  - Section 3.1 (`(SCRFL)`, `(Static-SCRFL)`, lines 512–535) and Section 3.2
    (Equation (5), lines 811–821; Equation (6), lines 822–833): `(SCRFL)`, `(LP-SCRFL)`,
    `(Static-SCRFL)`, and compact LP formulations.
  - Section 3.2 (lines 605–631): Procedure 1 partition structures.
-/

public section

namespace Papers.arxiv_2011_04925

open scoped BigOperators

section Distances

variable {F C X : Type*} [PseudoMetricSpace X]

/-- Distance from facility `i` to client `j` in the ambient pseudometric space `X`. -/
def distFC (locF : F → X) (locC : C → X) (i : F) (j : C) : ℝ :=
  dist (locF i) (locC j)

/-- Distance between clients `j₁` and `j₂` in the ambient pseudometric space `X`. -/
def distCC (locC : C → X) (j₁ j₂ : C) : ℝ :=
  dist (locC j₁) (locC j₂)

/-- Distance between facilities `i₁` and `i₂` in the ambient pseudometric space `X`. -/
def distFF (locF : F → X) (i₁ i₂ : F) : ℝ :=
  dist (locF i₁) (locF i₂)

lemma distFC_def (locF : F → X) (locC : C → X) (i : F) (j : C) :
    distFC locF locC i j = dist (locF i) (locC j) := by
  unfold distFC; rfl

lemma distCC_def (locC : C → X) (j₁ j₂ : C) :
    distCC locC j₁ j₂ = dist (locC j₁) (locC j₂) := by
  unfold distCC; rfl

lemma distFF_def (locF : F → X) (i₁ i₂ : F) :
    distFF locF i₁ i₂ = dist (locF i₁) (locF i₂) := by
  unfold distFF; rfl

@[simp]
lemma distFC_nonneg (locF : F → X) (locC : C → X) (i : F) (j : C) :
    0 ≤ distFC locF locC i j :=
  dist_nonneg

@[simp]
lemma distCC_nonneg (locC : C → X) (j₁ j₂ : C) :
    0 ≤ distCC locC j₁ j₂ :=
  dist_nonneg

@[simp]
lemma distFF_nonneg (locF : F → X) (i₁ i₂ : F) :
    0 ≤ distFF locF i₁ i₂ :=
  dist_nonneg

end Distances

section Scenarios

/-- A demand scenario `S : Finset C` belongs to the budget-`k` uncertainty set $\mathcal{C}^k$
when its cardinality is at most `k`. -/
def IsScenario {C : Type*} (k : ℕ) (S : Finset C) : Prop :=
  S.card ≤ k

@[simp]
lemma isScenario_iff {C : Type*} (k : ℕ) (S : Finset C) :
    IsScenario k S ↔ S.card ≤ k :=
  Iff.rfl

lemma isScenario_empty {C : Type*} (k : ℕ) : IsScenario k (∅ : Finset C) := by
  simp [IsScenario]

/-- The finite collection $\mathcal{C}^k = \{ S \subseteq \mathcal{C} \mid |S| \le k \}$
of all demand scenarios of size at most `k`. -/
def scenarios (C : Type*) [Fintype C] (k : ℕ) : Finset (Finset C) :=
  Finset.univ.powerset.filter (fun S => S.card ≤ k)

@[simp]
lemma mem_scenarios_iff {C : Type*} [Fintype C] (k : ℕ) (S : Finset C) :
    S ∈ scenarios C k ↔ S.card ≤ k := by
  simp [scenarios]

lemma empty_mem_scenarios (C : Type*) [Fintype C] (k : ℕ) :
    (∅ : Finset C) ∈ scenarios C k := by
  simp

lemma scenarios_nonempty (C : Type*) [Fintype C] (k : ℕ) :
    (scenarios C k).Nonempty :=
  ⟨∅, empty_mem_scenarios C k⟩

/-- Worst-case value $\max_{S \in \mathcal{C}^k} f(S)$ of a scenario-indexed real functional `f`. -/
def worstCaseScenarioValue {C : Type*} [Fintype C] (k : ℕ) (f : Finset C → ℝ) : ℝ :=
  (scenarios C k).sup' (scenarios_nonempty C k) f

lemma worstCaseScenarioValue_def {C : Type*} [Fintype C] (k : ℕ) (f : Finset C → ℝ) :
    worstCaseScenarioValue k f = (scenarios C k).sup' (scenarios_nonempty C k) f := by
  unfold worstCaseScenarioValue; rfl

end Scenarios

section Objectives

/-- First-stage facility opening or supply cost $\sum_{i \in \mathcal{F}} c_i x_i$. -/
def firstStageCost {F : Type*} [Fintype F] (cost : F → ℝ) (x : F → ℝ) : ℝ :=
  ∑ i : F, cost i * x i

/-- First-stage integral cost $\sum_{i \in \mathcal{F}} c_i x_i$ for `x : F → ℕ`. -/
def intFirstStageCost {F : Type*} [Fintype F] (cost : F → ℝ) (x : F → ℕ) : ℝ :=
  ∑ i : F, cost i * (x i : ℝ)

lemma firstStageCost_def {F : Type*} [Fintype F] (cost : F → ℝ) (x : F → ℝ) :
    firstStageCost cost x = ∑ i : F, cost i * x i := by
  unfold firstStageCost; rfl

lemma intFirstStageCost_def {F : Type*} [Fintype F] (cost : F → ℝ) (x : F → ℕ) :
    intFirstStageCost cost x = ∑ i : F, cost i * (x i : ℝ) := by
  unfold intFirstStageCost; rfl

/-- Second-stage assignment cost $\sum_{i \in \mathcal{F}} \sum_{j \in S} d_{ij} y^S_{ij}$
in scenario `S`. -/
def scenarioAssignCost {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : Finset C → F → C → ℝ) (S : Finset C) : ℝ :=
  ∑ i : F, ∑ j ∈ S, distFC locF locC i j * y S i j

lemma scenarioAssignCost_def {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : Finset C → F → C → ℝ) (S : Finset C) :
    scenarioAssignCost locF locC y S = ∑ i : F, ∑ j ∈ S, distFC locF locC i j * y S i j := by
  unfold scenarioAssignCost; rfl

/-- Worst-case second-stage assignment cost over all scenarios $S \in \mathcal{C}^k$. -/
def worstCaseAssignCost {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : Finset C → F → C → ℝ) (k : ℕ) : ℝ :=
  worstCaseScenarioValue k (scenarioAssignCost locF locC y)

lemma worstCaseAssignCost_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : Finset C → F → C → ℝ) (k : ℕ) :
    worstCaseAssignCost locF locC y k =
      worstCaseScenarioValue k (scenarioAssignCost locF locC y) := by
  unfold worstCaseAssignCost; rfl

/-- Static fractional assignment cost $\sum_{i \in \mathcal{F}} d_{ij} y_{ij}$ of client `j`. -/
def clientStaticCost {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (j : C) : ℝ :=
  ∑ i : F, distFC locF locC i j * y i j

lemma clientStaticCost_def {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (j : C) :
    clientStaticCost locF locC y j = ∑ i : F, distFC locF locC i j * y i j := by
  unfold clientStaticCost; rfl

/-- Worst-case second-stage assignment cost of a static assignment policy `y : F → C → ℝ`. -/
def worstCaseStaticAssignCost {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (k : ℕ) : ℝ :=
  worstCaseScenarioValue k (fun S => ∑ j ∈ S, clientStaticCost locF locC y j)

lemma worstCaseStaticAssignCost_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (k : ℕ) :
    worstCaseStaticAssignCost locF locC y k =
      worstCaseScenarioValue k (fun S => ∑ j ∈ S, clientStaticCost locF locC y j) := by
  unfold worstCaseStaticAssignCost; rfl

/-- Lift a scenario-independent assignment `y : F → C → ℝ` to a second-stage policy
`y^S_{ij} = y_{ij}`. -/
def liftStaticPolicy {F C : Type*} (y : F → C → ℝ) : Finset C → F → C → ℝ :=
  fun _ i j => y i j

@[simp]
lemma liftStaticPolicy_apply {F C : Type*} (y : F → C → ℝ) (S : Finset C) (i : F) (j : C) :
    liftStaticPolicy y S i j = y i j := by
  unfold liftStaticPolicy; rfl

/-- A second-stage assignment policy `y^S_{ij}` is a static assignment policy if there exists
`y₀ : F → C → ℝ` with `y₀ i j ≥ 0` such that `y^S_{ij} = y₀ i j` for all scenarios
`S ∈ \mathcal{C}^k`, `i ∈ \mathcal{F}`, and `j ∈ S`. -/
def IsStaticPolicy {F C : Type*} (y : Finset C → F → C → ℝ) (k : ℕ) : Prop :=
  ∃ y₀ : F → C → ℝ, (∀ i j, 0 ≤ y₀ i j) ∧
    ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, y S i j = y₀ i j

lemma isStaticPolicy_iff {F C : Type*} (y : Finset C → F → C → ℝ) (k : ℕ) :
    IsStaticPolicy y k ↔
      ∃ y₀ : F → C → ℝ, (∀ i j, 0 ≤ y₀ i j) ∧
        ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, y S i j = y₀ i j :=
  Iff.rfl

end Objectives

section UncapacitatedFormulations

/-- Feasibility for the uncapacitated robust facility location integer program (`URFL`):
binary openings `x_i ∈ {0, 1}` (`x i ≤ 1`) and nonnegative second-stage assignments `y^S_{ij}`
satisfying `∑_i y^S_{ij} ≥ 1` and `y^S_{ij} ≤ x_i` for every scenario `S` with `|S| ≤ k` and
every `j ∈ S`. -/
def IsURFLFeasible {F C : Type*} [Fintype F] (k : ℕ) (x : F → ℕ)
    (y : Finset C → F → C → ℝ) : Prop :=
  (∀ i : F, x i ≤ 1) ∧
  (∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j) ∧
  (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, y S i j ≤ (x i : ℝ)) ∧
  (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j)

/-- Objective value of `(x, y)` in `URFL`. -/
def urflObj {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℕ) (y : Finset C → F → C → ℝ) : ℝ :=
  intFirstStageCost cost x + worstCaseAssignCost locF locC y k

/-- Optimal objective value of `URFL`. -/
noncomputable def optURFL {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ x y, IsURFLFeasible k x y ∧ v = urflObj cost locF locC k x y }

/-- Feasibility for `(LP-URFL)`, the linear relaxation of `URFL` with `x_i ≥ 0`. -/
def IsLPURFLFeasible {F C : Type*} [Fintype F] (k : ℕ) (x : F → ℝ)
    (y : Finset C → F → C → ℝ) : Prop :=
  (∀ i : F, 0 ≤ x i) ∧
  (∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j) ∧
  (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, y S i j ≤ x i) ∧
  (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j)

/-- Objective value of `(x, y)` in `(LP-URFL)`. -/
def lpUrflObj {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℝ) (y : Finset C → F → C → ℝ) : ℝ :=
  firstStageCost cost x + worstCaseAssignCost locF locC y k

/-- Optimal objective value of `(LP-URFL)`. -/
noncomputable def optLPURFL {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ x y, IsLPURFLFeasible k x y ∧ v = lpUrflObj cost locF locC k x y }

/-- Feasibility for `Static-URFL`: static assignment policy `y_{ij}`
with `∑_i y_{ij} ≥ 1` and `0 ≤ y_{ij} ≤ x_i`. -/
def IsStaticURFLFeasible {F C : Type*} [Fintype F] (x : F → ℝ) (y : F → C → ℝ) : Prop :=
  (∀ i : F, 0 ≤ x i) ∧
  (∀ j : C, 1 ≤ ∑ i : F, y i j) ∧
  (∀ i : F, ∀ j : C, 0 ≤ y i j ∧ y i j ≤ x i)

/-- Objective value of `(x, y)` in `Static-URFL`. -/
def staticUrflObj {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℝ) (y : F → C → ℝ) : ℝ :=
  firstStageCost cost x + worstCaseStaticAssignCost locF locC y k

/-- Optimal objective value of `Static-URFL`. -/
noncomputable def optStaticURFL {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ x y, IsStaticURFLFeasible x y ∧ v = staticUrflObj cost locF locC k x y }

/-- Feasibility for the compact dualized LP (`LP1`) of `Static-URFL`. -/
def IsCompactLP1Feasible {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (x : F → ℝ) (y : F → C → ℝ) (μ : ℝ) (ω : C → ℝ) : Prop :=
  (∀ j : C, clientStaticCost locF locC y j ≤ μ + ω j) ∧
  (∀ j : C, 1 ≤ ∑ i : F, y i j) ∧
  (∀ i : F, ∀ j : C, y i j ≤ x i) ∧
  (∀ i : F, 0 ≤ x i) ∧
  (∀ i : F, ∀ j : C, 0 ≤ y i j) ∧
  (∀ j : C, 0 ≤ ω j) ∧
  0 ≤ μ

/-- Objective value of `(x, y, μ, ω)` in `LP1`. -/
def compactLP1Obj {F C : Type*} [Fintype F] [Fintype C]
    (cost : F → ℝ) (k : ℕ) (x : F → ℝ) (μ : ℝ) (ω : C → ℝ) : ℝ :=
  firstStageCost cost x + (k : ℝ) * μ + ∑ j : C, ω j

/-- Optimal objective value of `LP1`. -/
noncomputable def optCompactLP1 {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ x y μ ω,
    IsCompactLP1Feasible locF locC x y μ ω ∧ v = compactLP1Obj cost k x μ ω }

lemma isURFLFeasible_iff {F C : Type*} [Fintype F] (k : ℕ) (x : F → ℕ)
    (y : Finset C → F → C → ℝ) :
    IsURFLFeasible k x y ↔
      (∀ i : F, x i ≤ 1) ∧
      (∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j) ∧
      (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, y S i j ≤ (x i : ℝ)) ∧
      (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j) := by
  unfold IsURFLFeasible; rfl

lemma urflObj_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℕ) (y : Finset C → F → C → ℝ) :
    urflObj cost locF locC k x y =
      intFirstStageCost cost x + worstCaseAssignCost locF locC y k := by
  unfold urflObj; rfl

lemma optURFL_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) :
    optURFL cost locF locC k =
      sInf { v : ℝ | ∃ x y, IsURFLFeasible k x y ∧ v = urflObj cost locF locC k x y } := by
  unfold optURFL; rfl

lemma isLPURFLFeasible_iff {F C : Type*} [Fintype F] (k : ℕ) (x : F → ℝ)
    (y : Finset C → F → C → ℝ) :
    IsLPURFLFeasible k x y ↔
      (∀ i : F, 0 ≤ x i) ∧
      (∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j) ∧
      (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, y S i j ≤ x i) ∧
      (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j) := by
  unfold IsLPURFLFeasible; rfl

lemma lpUrflObj_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℝ) (y : Finset C → F → C → ℝ) :
    lpUrflObj cost locF locC k x y =
      firstStageCost cost x + worstCaseAssignCost locF locC y k := by
  unfold lpUrflObj; rfl

lemma optLPURFL_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) :
    optLPURFL cost locF locC k =
      sInf { v : ℝ | ∃ x y, IsLPURFLFeasible k x y ∧ v = lpUrflObj cost locF locC k x y } := by
  unfold optLPURFL; rfl

lemma isStaticURFLFeasible_iff {F C : Type*} [Fintype F] (x : F → ℝ) (y : F → C → ℝ) :
    IsStaticURFLFeasible x y ↔
      (∀ i : F, 0 ≤ x i) ∧
      (∀ j : C, 1 ≤ ∑ i : F, y i j) ∧
      (∀ i : F, ∀ j : C, 0 ≤ y i j ∧ y i j ≤ x i) := by
  unfold IsStaticURFLFeasible; rfl

lemma staticUrflObj_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℝ) (y : F → C → ℝ) :
    staticUrflObj cost locF locC k x y =
      firstStageCost cost x + worstCaseStaticAssignCost locF locC y k := by
  unfold staticUrflObj; rfl

lemma optStaticURFL_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) :
    optStaticURFL cost locF locC k =
      sInf { v : ℝ | ∃ x y, IsStaticURFLFeasible x y ∧
        v = staticUrflObj cost locF locC k x y } := by
  unfold optStaticURFL; rfl

lemma isCompactLP1Feasible_iff {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (x : F → ℝ) (y : F → C → ℝ) (μ : ℝ) (ω : C → ℝ) :
    IsCompactLP1Feasible locF locC x y μ ω ↔
      (∀ j : C, clientStaticCost locF locC y j ≤ μ + ω j) ∧
      (∀ j : C, 1 ≤ ∑ i : F, y i j) ∧
      (∀ i : F, ∀ j : C, y i j ≤ x i) ∧
      (∀ i : F, 0 ≤ x i) ∧
      (∀ i : F, ∀ j : C, 0 ≤ y i j) ∧
      (∀ j : C, 0 ≤ ω j) ∧
      0 ≤ μ := by
  unfold IsCompactLP1Feasible; rfl

lemma compactLP1Obj_def {F C : Type*} [Fintype F] [Fintype C]
    (cost : F → ℝ) (k : ℕ) (x : F → ℝ) (μ : ℝ) (ω : C → ℝ) :
    compactLP1Obj cost k x μ ω = firstStageCost cost x + (k : ℝ) * μ + ∑ j : C, ω j := by
  unfold compactLP1Obj; rfl

lemma optCompactLP1_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) :
    optCompactLP1 cost locF locC k =
      sInf { v : ℝ | ∃ x y μ ω,
        IsCompactLP1Feasible locF locC x y μ ω ∧ v = compactLP1Obj cost k x μ ω } := by
  unfold optCompactLP1; rfl

end UncapacitatedFormulations

section SoftCapacitatedFormulations

/-- Feasibility for the soft-capacitated robust facility location integer program (`SCRFL`):
integral capacities `x : F → ℕ` and nonnegative second-stage assignments `y^S_{ij}` satisfying
`∑_i y^S_{ij} ≥ 1` and `∑_{j ∈ S} y^S_{ij} ≤ x_i` for every scenario `S` with `|S| ≤ k`. -/
def IsSCRFLFeasible {F C : Type*} [Fintype F] (k : ℕ) (x : F → ℕ)
    (y : Finset C → F → C → ℝ) : Prop :=
  (∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j) ∧
  (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∑ j ∈ S, y S i j ≤ (x i : ℝ)) ∧
  (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j)

/-- Objective value of `(x, y)` in `SCRFL`. -/
def scrflObj {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℕ) (y : Finset C → F → C → ℝ) : ℝ :=
  intFirstStageCost cost x + worstCaseAssignCost locF locC y k

/-- Optimal objective value of `SCRFL`. -/
noncomputable def optSCRFL {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ x y, IsSCRFLFeasible k x y ∧ v = scrflObj cost locF locC k x y }

/-- Feasibility for `(LP-SCRFL)`, the linear relaxation of `SCRFL` with `x_i ≥ 0`. -/
def IsLPSCRFLFeasible {F C : Type*} [Fintype F] (k : ℕ) (x : F → ℝ)
    (y : Finset C → F → C → ℝ) : Prop :=
  (∀ i : F, 0 ≤ x i) ∧
  (∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j) ∧
  (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∑ j ∈ S, y S i j ≤ x i) ∧
  (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j)

/-- Objective value of `(x, y)` in `(LP-SCRFL)`. -/
def lpScrflObj {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℝ) (y : Finset C → F → C → ℝ) : ℝ :=
  firstStageCost cost x + worstCaseAssignCost locF locC y k

/-- Optimal objective value of `(LP-SCRFL)`. -/
noncomputable def optLPSCRFL {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ x y, IsLPSCRFLFeasible k x y ∧ v = lpScrflObj cost locF locC k x y }

/-- Feasibility for `Static-SCRFL`: static assignment policy `y_{ij}`
with `∑_i y_{ij} ≥ 1` and `max_{S ∈ \mathcal{C}^k} ∑_{j ∈ S} y_{ij} ≤ x_i`. -/
def IsStaticSCRFLFeasible {F C : Type*} [Fintype F] [Fintype C] (k : ℕ)
    (x : F → ℝ) (y : F → C → ℝ) : Prop :=
  (∀ j : C, 1 ≤ ∑ i : F, y i j) ∧
  (∀ i : F, worstCaseScenarioValue k (fun S => ∑ j ∈ S, y i j) ≤ x i) ∧
  (∀ i : F, 0 ≤ x i) ∧
  (∀ i : F, ∀ j : C, 0 ≤ y i j)

/-- Objective value of `(x, y)` in `Static-SCRFL`. -/
def staticScrflObj {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℝ) (y : F → C → ℝ) : ℝ :=
  firstStageCost cost x + worstCaseStaticAssignCost locF locC y k

/-- Optimal objective value of `Static-SCRFL`. -/
noncomputable def optStaticSCRFL {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ x y, IsStaticSCRFLFeasible k x y ∧ v = staticScrflObj cost locF locC k x y }

/-- Feasibility for the reduced 5-variable compact dualized LP (`LP2`) of `Static-SCRFL`. -/
def IsCompactLP2Feasible {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (k : ℕ) (x : F → ℝ) (η : F → ℝ)
    (lam : F → C → ℝ) (μ : ℝ) (ω : C → ℝ) : Prop :=
  (∀ j : C, ∑ i : F, distFC locF locC i j * (η i + lam i j) ≤ μ + ω j) ∧
  (∀ j : C, 1 ≤ ∑ i : F, (η i + lam i j)) ∧
  (∀ i : F, (k : ℝ) * η i + ∑ j : C, lam i j ≤ x i) ∧
  (∀ i : F, 0 ≤ x i) ∧
  (∀ i : F, 0 ≤ η i) ∧
  (∀ i : F, ∀ j : C, 0 ≤ lam i j) ∧
  (∀ j : C, 0 ≤ ω j) ∧
  0 ≤ μ

/-- Objective value of `(x, η, lam, μ, ω)` in `LP2`. -/
def compactLP2Obj {F C : Type*} [Fintype F] [Fintype C]
    (cost : F → ℝ) (k : ℕ) (x : F → ℝ) (μ : ℝ) (ω : C → ℝ) : ℝ :=
  firstStageCost cost x + (k : ℝ) * μ + ∑ j : C, ω j

/-- Optimal objective value of `LP2`. -/
noncomputable def optCompactLP2 {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ x η lam μ ω,
    IsCompactLP2Feasible locF locC k x η lam μ ω ∧ v = compactLP2Obj cost k x μ ω }

/-- Feasibility for the 6-variable compact LP with explicit static assignments `y_{ij}`,
prior to eliminating `y_{ij}`. -/
def IsCompactLP2WithYFeasible {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (k : ℕ) (x : F → ℝ) (y : F → C → ℝ) (η : F → ℝ)
    (lam : F → C → ℝ) (μ : ℝ) (ω : C → ℝ) : Prop :=
  (∀ j : C, clientStaticCost locF locC y j ≤ μ + ω j) ∧
  (∀ j : C, 1 ≤ ∑ i : F, y i j) ∧
  (∀ i : F, (k : ℝ) * η i + ∑ j : C, lam i j ≤ x i) ∧
  (∀ i : F, ∀ j : C, y i j ≤ η i + lam i j) ∧
  (∀ i : F, 0 ≤ x i) ∧
  (∀ i : F, ∀ j : C, 0 ≤ y i j) ∧
  (∀ i : F, 0 ≤ η i) ∧
  (∀ i : F, ∀ j : C, 0 ≤ lam i j) ∧
  (∀ j : C, 0 ≤ ω j) ∧
  0 ≤ μ

/-- Optimal objective value of the 6-variable compact LP with explicit `y_{ij}`. -/
noncomputable def optCompactLP2WithY {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ x y η lam μ ω,
    IsCompactLP2WithYFeasible locF locC k x y η lam μ ω ∧ v = compactLP2Obj cost k x μ ω }

lemma isSCRFLFeasible_iff {F C : Type*} [Fintype F] (k : ℕ) (x : F → ℕ)
    (y : Finset C → F → C → ℝ) :
    IsSCRFLFeasible k x y ↔
      (∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j) ∧
      (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∑ j ∈ S, y S i j ≤ (x i : ℝ)) ∧
      (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j) := by
  unfold IsSCRFLFeasible; rfl

lemma scrflObj_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℕ) (y : Finset C → F → C → ℝ) :
    scrflObj cost locF locC k x y =
      intFirstStageCost cost x + worstCaseAssignCost locF locC y k := by
  unfold scrflObj; rfl

lemma optSCRFL_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) :
    optSCRFL cost locF locC k =
      sInf { v : ℝ | ∃ x y, IsSCRFLFeasible k x y ∧ v = scrflObj cost locF locC k x y } := by
  unfold optSCRFL; rfl

lemma isLPSCRFLFeasible_iff {F C : Type*} [Fintype F] (k : ℕ) (x : F → ℝ)
    (y : Finset C → F → C → ℝ) :
    IsLPSCRFLFeasible k x y ↔
      (∀ i : F, 0 ≤ x i) ∧
      (∀ S : Finset C, S.card ≤ k → ∀ j ∈ S, 1 ≤ ∑ i : F, y S i j) ∧
      (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∑ j ∈ S, y S i j ≤ x i) ∧
      (∀ S : Finset C, S.card ≤ k → ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j) := by
  unfold IsLPSCRFLFeasible; rfl

lemma lpScrflObj_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℝ) (y : Finset C → F → C → ℝ) :
    lpScrflObj cost locF locC k x y =
      firstStageCost cost x + worstCaseAssignCost locF locC y k := by
  unfold lpScrflObj; rfl

lemma optLPSCRFL_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) :
    optLPSCRFL cost locF locC k =
      sInf { v : ℝ | ∃ x y, IsLPSCRFLFeasible k x y ∧ v = lpScrflObj cost locF locC k x y } := by
  unfold optLPSCRFL; rfl

lemma isStaticSCRFLFeasible_iff {F C : Type*} [Fintype F] [Fintype C] (k : ℕ)
    (x : F → ℝ) (y : F → C → ℝ) :
    IsStaticSCRFLFeasible k x y ↔
      (∀ j : C, 1 ≤ ∑ i : F, y i j) ∧
      (∀ i : F, worstCaseScenarioValue k (fun S => ∑ j ∈ S, y i j) ≤ x i) ∧
      (∀ i : F, 0 ≤ x i) ∧
      (∀ i : F, ∀ j : C, 0 ≤ y i j) := by
  unfold IsStaticSCRFLFeasible; rfl

lemma staticScrflObj_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℝ) (y : F → C → ℝ) :
    staticScrflObj cost locF locC k x y =
      firstStageCost cost x + worstCaseStaticAssignCost locF locC y k := by
  unfold staticScrflObj; rfl

lemma optStaticSCRFL_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) :
    optStaticSCRFL cost locF locC k =
      sInf { v : ℝ | ∃ x y, IsStaticSCRFLFeasible k x y ∧
        v = staticScrflObj cost locF locC k x y } := by
  unfold optStaticSCRFL; rfl

lemma isCompactLP2Feasible_iff {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (k : ℕ) (x : F → ℝ) (η : F → ℝ)
    (lam : F → C → ℝ) (μ : ℝ) (ω : C → ℝ) :
    IsCompactLP2Feasible locF locC k x η lam μ ω ↔
      (∀ j : C, ∑ i : F, distFC locF locC i j * (η i + lam i j) ≤ μ + ω j) ∧
      (∀ j : C, 1 ≤ ∑ i : F, (η i + lam i j)) ∧
      (∀ i : F, (k : ℝ) * η i + ∑ j : C, lam i j ≤ x i) ∧
      (∀ i : F, 0 ≤ x i) ∧
      (∀ i : F, 0 ≤ η i) ∧
      (∀ i : F, ∀ j : C, 0 ≤ lam i j) ∧
      (∀ j : C, 0 ≤ ω j) ∧
      0 ≤ μ := by
  unfold IsCompactLP2Feasible; rfl

lemma compactLP2Obj_def {F C : Type*} [Fintype F] [Fintype C]
    (cost : F → ℝ) (k : ℕ) (x : F → ℝ) (μ : ℝ) (ω : C → ℝ) :
    compactLP2Obj cost k x μ ω = firstStageCost cost x + (k : ℝ) * μ + ∑ j : C, ω j := by
  unfold compactLP2Obj; rfl

lemma optCompactLP2_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) :
    optCompactLP2 cost locF locC k =
      sInf { v : ℝ | ∃ x η lam μ ω,
        IsCompactLP2Feasible locF locC k x η lam μ ω ∧ v = compactLP2Obj cost k x μ ω } := by
  unfold optCompactLP2; rfl

lemma isCompactLP2WithYFeasible_iff {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (k : ℕ) (x : F → ℝ) (y : F → C → ℝ) (η : F → ℝ)
    (lam : F → C → ℝ) (μ : ℝ) (ω : C → ℝ) :
    IsCompactLP2WithYFeasible locF locC k x y η lam μ ω ↔
      (∀ j : C, clientStaticCost locF locC y j ≤ μ + ω j) ∧
      (∀ j : C, 1 ≤ ∑ i : F, y i j) ∧
      (∀ i : F, (k : ℝ) * η i + ∑ j : C, lam i j ≤ x i) ∧
      (∀ i : F, ∀ j : C, y i j ≤ η i + lam i j) ∧
      (∀ i : F, 0 ≤ x i) ∧
      (∀ i : F, ∀ j : C, 0 ≤ y i j) ∧
      (∀ i : F, 0 ≤ η i) ∧
      (∀ i : F, ∀ j : C, 0 ≤ lam i j) ∧
      (∀ j : C, 0 ≤ ω j) ∧
      0 ≤ μ := by
  unfold IsCompactLP2WithYFeasible; rfl

lemma optCompactLP2WithY_def {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ) :
    optCompactLP2WithY cost locF locC k =
      sInf { v : ℝ | ∃ x y η lam μ ω,
        IsCompactLP2WithYFeasible locF locC k x y η lam μ ω ∧ v = compactLP2Obj cost k x μ ω } := by
  unfold optCompactLP2WithY; rfl

end SoftCapacitatedFormulations

section PartitionRecords

/-- A client cluster added to $C_1$ during iterative ball-partitioning (Procedure 1). -/
@[ext]
structure SoftGroupC1 (C : Type*) where
  /-- Client center around which the cluster balls are grown. -/
  center : C
  /-- Stopping ball-growth iteration index $\ell \ge 1$. -/
  level : ℕ
  /-- Subset of active clients captured in the internal ball $B_j^{2\ell-1}$. -/
  clients : Finset C

/-- A client cluster added to $C_2$ during iterative ball-partitioning (Procedure 1). -/
@[ext]
structure SoftGroupC2 (F C : Type*) where
  /-- Client center around which the cluster balls are grown. -/
  center : C
  /-- Stopping ball-growth iteration index $\ell \ge 1$. -/
  level : ℕ
  /-- Subset of active clients captured in the internal ball $B_j^{2\ell-1}$. -/
  clients : Finset C
  /-- Set of facilities still active at the iteration when this cluster was formed. -/
  remFacs : Finset F

/-- A client cluster added to $C_3$ during iterative ball-partitioning (Procedure 1). -/
@[ext]
structure SoftGroupC3 (F C : Type*) where
  /-- Client center around which the cluster balls are grown. -/
  center : C
  /-- Stopping ball-growth iteration index $\ell \ge 1$. -/
  level : ℕ
  /-- Subset of active clients captured in the external ball $B_j^{2\ell+1}$. -/
  clients : Finset C
  /-- Set of active facilities removed from the medium ball $B_j^{2\ell}$. -/
  medFacs : Finset F

/-- Certified three-way client partition into $C_1 \sqcup C_2 \sqcup C_3$ produced by
Procedure 1. -/
@[ext]
structure SoftClientPartition (F C : Type*) where
  /-- Dense client class $C_1$ covered by balls with at least $k$ active clients. -/
  c1 : Finset C
  /-- Sparse client class $C_2$ whose medium balls lack half their demand in supply. -/
  c2 : Finset C
  /-- Remaining client class $C_3$ whose medium balls cover a $1/(2\alpha)$-fraction. -/
  c3 : Finset C
  /-- List of clusters forming $C_1$. -/
  groups1 : List (SoftGroupC1 C)
  /-- List of clusters forming $C_2$. -/
  groups2 : List (SoftGroupC2 F C)
  /-- List of clusters forming $C_3$. -/
  groups3 : List (SoftGroupC3 F C)

end PartitionRecords

end Papers.arxiv_2011_04925
end
