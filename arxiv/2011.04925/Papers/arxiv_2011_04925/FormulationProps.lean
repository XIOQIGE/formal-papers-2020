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

public import Papers.arxiv_2011_04925.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Basic Properties of Robust Facility Location Formulations

This module proves metric triangle inequalities, worst-case scenario supremum properties,
feasibility embeddings, nonnegativity bounds, LP relaxation inequalities, and a deterministic
nondecreasing sort equivalence `sortedOrder` shared by the uncapacitated and soft-capacitated
algorithms in `arXiv:2011.04925v1`.
-/

public section

namespace Papers.arxiv_2011_04925

open scoped BigOperators

section MetricAndScenarioLemmas

lemma distCC_comm {C X : Type*} [PseudoMetricSpace X] (locC : C → X) (j₁ j₂ : C) :
    distCC locC j₁ j₂ = distCC locC j₂ j₁ := by
  rw [distCC_def, distCC_def]
  exact dist_comm _ _

lemma distFC_le_distFC_add_distCC {F C X : Type*} [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (i : F) (j₁ j₂ : C) :
    distFC locF locC i j₁ ≤ distFC locF locC i j₂ + distCC locC j₂ j₁ := by
  rw [distFC_def, distFC_def, distCC_def]
  exact dist_triangle _ _ _

lemma distCC_le_distFC_add_distFC {F C X : Type*} [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (j₁ j₂ : C) (i : F) :
    distCC locC j₁ j₂ ≤ distFC locF locC i j₁ + distFC locF locC i j₂ := by
  rw [distCC_def, distFC_def, distFC_def, dist_comm (locF i) (locC j₁)]
  exact dist_triangle (locC j₁) (locF i) (locC j₂)

lemma distFC_le_distFF_add_distFC {F C X : Type*} [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (i₁ i₂ : F) (j : C) :
    distFC locF locC i₁ j ≤ distFF locF i₁ i₂ + distFC locF locC i₂ j := by
  rw [distFC_def, distFF_def, distFC_def]
  exact dist_triangle _ _ _

lemma le_worstCaseScenarioValue {C : Type*} [Fintype C] {k : ℕ} (f : Finset C → ℝ) {S : Finset C}
    (hS : S.card ≤ k) :
    f S ≤ worstCaseScenarioValue k f := by
  rw [worstCaseScenarioValue_def]
  exact Finset.le_sup' f ((mem_scenarios_iff k S).2 hS)

lemma worstCaseScenarioValue_le_iff {C : Type*} [Fintype C] {k : ℕ} {f : Finset C → ℝ} {B : ℝ} :
    worstCaseScenarioValue k f ≤ B ↔ ∀ S : Finset C, S.card ≤ k → f S ≤ B := by
  rw [worstCaseScenarioValue_def, Finset.sup'_le_iff]
  simp only [mem_scenarios_iff]

lemma worstCaseScenarioValue_nonneg {C : Type*} [Fintype C] {k : ℕ} {f : Finset C → ℝ}
    (hf : ∀ S : Finset C, S.card ≤ k → 0 ≤ f S) :
    0 ≤ worstCaseScenarioValue k f :=
  le_trans (hf ∅ (by simp)) (le_worstCaseScenarioValue f (by simp))

lemma worstCaseScenarioValue_mono {C : Type*} [Fintype C] {k : ℕ} {f g : Finset C → ℝ}
    (hfg : ∀ S : Finset C, S.card ≤ k → f S ≤ g S) :
    worstCaseScenarioValue k f ≤ worstCaseScenarioValue k g :=
  worstCaseScenarioValue_le_iff.2 fun S hS =>
    le_trans (hfg S hS) (le_worstCaseScenarioValue g hS)

lemma firstStageCost_nonneg {F : Type*} [Fintype F] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    {x : F → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ firstStageCost cost x := by
  rw [firstStageCost_def]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hcost i) (hx i)

lemma intFirstStageCost_nonneg {F : Type*} [Fintype F] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (x : F → ℕ) :
    0 ≤ intFirstStageCost cost x := by
  rw [intFirstStageCost_def]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hcost i) (Nat.cast_nonneg _)

lemma scenarioAssignCost_nonneg {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) {y : Finset C → F → C → ℝ}
    {S : Finset C} (hy : ∀ i : F, ∀ j ∈ S, 0 ≤ y S i j) :
    0 ≤ scenarioAssignCost locF locC y S := by
  rw [scenarioAssignCost_def]
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j hj => mul_nonneg (distFC_nonneg locF locC i j) (hy i j hj)

lemma clientStaticCost_nonneg {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) {y : F → C → ℝ} (hy : ∀ i j, 0 ≤ y i j) (j : C) :
    0 ≤ clientStaticCost locF locC y j := by
  rw [clientStaticCost_def]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (distFC_nonneg locF locC i j) (hy i j)

lemma worstCaseAssignCost_liftStaticPolicy {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) (y : F → C → ℝ) (k : ℕ) :
    worstCaseAssignCost locF locC (liftStaticPolicy y) k =
      worstCaseStaticAssignCost locF locC y k := by
  rw [worstCaseAssignCost_def, worstCaseStaticAssignCost_def]
  congr 1
  ext S
  rw [scenarioAssignCost_def]
  simp only [liftStaticPolicy_apply, clientStaticCost_def]
  exact Finset.sum_comm

lemma isStaticPolicy_liftStaticPolicy {F C : Type*} {y₀ : F → C → ℝ} (hy₀ : ∀ i j, 0 ≤ y₀ i j)
    (k : ℕ) :
    IsStaticPolicy (liftStaticPolicy y₀) k :=
  (isStaticPolicy_iff _ _).2 ⟨y₀, hy₀, fun _ _ _ _ _ => liftStaticPolicy_apply y₀ _ _ _⟩

end MetricAndScenarioLemmas

section UncapacitatedRelaxationProps

lemma IsURFLFeasible.toLPURFL {F C : Type*} [Fintype F] {k : ℕ} {x : F → ℕ}
    {y : Finset C → F → C → ℝ} (h : IsURFLFeasible k x y) :
    IsLPURFLFeasible k (fun i => (x i : ℝ)) y := by
  rw [isURFLFeasible_iff] at h
  rw [isLPURFLFeasible_iff]
  exact ⟨fun _ => Nat.cast_nonneg _, h.2.1, h.2.2.1, h.2.2.2⟩

lemma urflObj_eq_lpUrflObj {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℕ) (y : Finset C → F → C → ℝ) :
    urflObj cost locF locC k x y = lpUrflObj cost locF locC k (fun i => (x i : ℝ)) y := by
  rw [urflObj_def, lpUrflObj_def, intFirstStageCost_def, firstStageCost_def]

lemma IsStaticURFLFeasible.toLPURFL {F C : Type*} [Fintype F] {x : F → ℝ} {y : F → C → ℝ}
    (h : IsStaticURFLFeasible x y) (k : ℕ) :
    IsLPURFLFeasible k x (liftStaticPolicy y) := by
  rw [isStaticURFLFeasible_iff] at h
  rw [isLPURFLFeasible_iff]
  simp only [liftStaticPolicy_apply]
  exact ⟨h.1, fun _ _ j _ => h.2.1 j, fun _ _ i j _ => (h.2.2 i j).2,
    fun _ _ i j _ => (h.2.2 i j).1⟩

lemma staticUrflObj_eq_lpUrflObj {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℝ) (y : F → C → ℝ) :
    staticUrflObj cost locF locC k x y = lpUrflObj cost locF locC k x (liftStaticPolicy y) := by
  rw [staticUrflObj_def, lpUrflObj_def, worstCaseAssignCost_liftStaticPolicy]

lemma exists_isURFLFeasible {F C : Type*} [Fintype F] [Nonempty F] (k : ℕ) :
    ∃ (x : F → ℕ) (y : Finset C → F → C → ℝ), IsURFLFeasible k x y := by
  classical
  let i₀ : F := Classical.arbitrary F
  refine ⟨fun i => if i = i₀ then 1 else 0, fun _ i _ => if i = i₀ then 1 else 0, ?_⟩
  rw [isURFLFeasible_iff]
  refine ⟨fun i => by split_ifs <;> omega, ?_, ?_, ?_⟩
  · intro S _ j _
    rw [Finset.sum_eq_single i₀] <;> simp
  · intro S _ i j _
    split_ifs <;> norm_num
  · intro S _ i j _
    split_ifs <;> norm_num

lemma exists_isStaticURFLFeasible {F C : Type*} [Fintype F] [Nonempty F] :
    ∃ (x : F → ℝ) (y : F → C → ℝ), IsStaticURFLFeasible x y := by
  classical
  let i₀ : F := Classical.arbitrary F
  refine ⟨fun i => if i = i₀ then 1 else 0, fun i _ => if i = i₀ then 1 else 0, ?_⟩
  rw [isStaticURFLFeasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    split_ifs <;> norm_num
  · intro j
    rw [Finset.sum_eq_single i₀] <;> simp
  · intro i j
    split_ifs <;> norm_num

lemma urflObj_nonneg {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i) {locF : F → X} {locC : C → X}
    {k : ℕ} {x : F → ℕ} {y : Finset C → F → C → ℝ} (h : IsURFLFeasible k x y) :
    0 ≤ urflObj cost locF locC k x y := by
  rw [isURFLFeasible_iff] at h
  rw [urflObj_def, worstCaseAssignCost_def]
  exact add_nonneg (intFirstStageCost_nonneg hcost x)
    (worstCaseScenarioValue_nonneg fun S hS => scenarioAssignCost_nonneg locF locC (h.2.2.2 S hS))

lemma lpUrflObj_nonneg {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i) {locF : F → X} {locC : C → X}
    {k : ℕ} {x : F → ℝ} {y : Finset C → F → C → ℝ} (h : IsLPURFLFeasible k x y) :
    0 ≤ lpUrflObj cost locF locC k x y := by
  rw [isLPURFLFeasible_iff] at h
  rw [lpUrflObj_def, worstCaseAssignCost_def]
  exact add_nonneg (firstStageCost_nonneg hcost h.1)
    (worstCaseScenarioValue_nonneg fun S hS => scenarioAssignCost_nonneg locF locC (h.2.2.2 S hS))

lemma staticUrflObj_nonneg {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i) (locF : F → X) (locC : C → X)
    (k : ℕ) {x : F → ℝ} {y : F → C → ℝ} (h : IsStaticURFLFeasible x y) :
    0 ≤ staticUrflObj cost locF locC k x y := by
  rw [staticUrflObj_eq_lpUrflObj]
  exact lpUrflObj_nonneg hcost (h.toLPURFL k)

lemma optLPURFL_le_optURFL {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) (k : ℕ) :
    optLPURFL cost locF locC k ≤ optURFL cost locF locC k := by
  rw [optLPURFL_def, optURFL_def]
  obtain ⟨x₀, y₀, h₀⟩ := exists_isURFLFeasible (F := F) (C := C) k
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro v ⟨x, y, hxy, rfl⟩
    exact lpUrflObj_nonneg hcost hxy
  · exact ⟨urflObj cost locF locC k x₀ y₀, x₀, y₀, h₀, rfl⟩
  · rintro v ⟨x, y, hxy, rfl⟩
    exact ⟨fun i => (x i : ℝ), y, hxy.toLPURFL, urflObj_eq_lpUrflObj cost locF locC k x y⟩

lemma optLPURFL_le_optStaticURFL {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) (k : ℕ) :
    optLPURFL cost locF locC k ≤ optStaticURFL cost locF locC k := by
  rw [optLPURFL_def, optStaticURFL_def]
  obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticURFLFeasible (F := F) (C := C)
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro v ⟨x, y, hxy, rfl⟩
    exact lpUrflObj_nonneg hcost hxy
  · exact ⟨staticUrflObj cost locF locC k x₀ y₀, x₀, y₀, h₀, rfl⟩
  · rintro v ⟨x, y, hxy, rfl⟩
    exact ⟨x, liftStaticPolicy y, hxy.toLPURFL k, staticUrflObj_eq_lpUrflObj cost locF locC k x y⟩

end UncapacitatedRelaxationProps

section SoftCapacitatedRelaxationProps

lemma IsSCRFLFeasible.toLPSCRFL {F C : Type*} [Fintype F] {k : ℕ} {x : F → ℕ}
    {y : Finset C → F → C → ℝ} (h : IsSCRFLFeasible k x y) :
    IsLPSCRFLFeasible k (fun i => (x i : ℝ)) y := by
  rw [isSCRFLFeasible_iff] at h
  rw [isLPSCRFLFeasible_iff]
  exact ⟨fun _ => Nat.cast_nonneg _, h.1, h.2.1, h.2.2⟩

lemma scrflObj_eq_lpScrflObj {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℕ) (y : Finset C → F → C → ℝ) :
    scrflObj cost locF locC k x y = lpScrflObj cost locF locC k (fun i => (x i : ℝ)) y := by
  rw [scrflObj_def, lpScrflObj_def, intFirstStageCost_def, firstStageCost_def]

lemma IsStaticSCRFLFeasible.toLPSCRFL {F C : Type*} [Fintype F] [Fintype C] {k : ℕ}
    {x : F → ℝ} {y : F → C → ℝ} (h : IsStaticSCRFLFeasible k x y) :
    IsLPSCRFLFeasible k x (liftStaticPolicy y) := by
  rw [isStaticSCRFLFeasible_iff] at h
  rw [isLPSCRFLFeasible_iff]
  simp only [liftStaticPolicy_apply]
  refine ⟨h.2.2.1, ?_, ?_, ?_⟩
  · intro S _ j _
    exact h.1 j
  · intro S hS i
    exact le_trans (le_worstCaseScenarioValue (fun S' => ∑ j ∈ S', y i j) hS) (h.2.1 i)
  · intro S _ i j _
    exact h.2.2.2 i j

lemma staticScrflObj_eq_lpScrflObj {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    (x : F → ℝ) (y : F → C → ℝ) :
    staticScrflObj cost locF locC k x y = lpScrflObj cost locF locC k x (liftStaticPolicy y) := by
  rw [staticScrflObj_def, lpScrflObj_def, worstCaseAssignCost_liftStaticPolicy]

lemma exists_isSCRFLFeasible {F C : Type*} [Fintype F] [Nonempty F] (k : ℕ) :
    ∃ (x : F → ℕ) (y : Finset C → F → C → ℝ), IsSCRFLFeasible k x y := by
  classical
  let i₀ : F := Classical.arbitrary F
  refine ⟨fun i => if i = i₀ then k else 0, fun _ i _ => if i = i₀ then 1 else 0, ?_⟩
  rw [isSCRFLFeasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro S _ j _
    rw [Finset.sum_eq_single i₀] <;> simp
  · intro S hS i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.2 hS
    · simp [hi]
  · intro S _ i j _
    split_ifs <;> norm_num

lemma exists_isStaticSCRFLFeasible {F C : Type*} [Fintype F] [Nonempty F] [Fintype C] (k : ℕ) :
    ∃ (x : F → ℝ) (y : F → C → ℝ), IsStaticSCRFLFeasible k x y := by
  classical
  let i₀ : F := Classical.arbitrary F
  refine ⟨fun i => if i = i₀ then (k : ℝ) else 0, fun i _ => if i = i₀ then 1 else 0, ?_⟩
  rw [isStaticSCRFLFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    rw [Finset.sum_eq_single i₀] <;> simp
  · intro i
    rw [worstCaseScenarioValue_le_iff]
    intro S hS
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.2 hS
    · simp [hi]
  · intro i
    split_ifs <;> positivity
  · intro i j
    split_ifs <;> norm_num

lemma scrflObj_nonneg {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i) {locF : F → X} {locC : C → X}
    {k : ℕ} {x : F → ℕ} {y : Finset C → F → C → ℝ} (h : IsSCRFLFeasible k x y) :
    0 ≤ scrflObj cost locF locC k x y := by
  rw [isSCRFLFeasible_iff] at h
  rw [scrflObj_def, worstCaseAssignCost_def]
  exact add_nonneg (intFirstStageCost_nonneg hcost x)
    (worstCaseScenarioValue_nonneg fun S hS => scenarioAssignCost_nonneg locF locC (h.2.2 S hS))

lemma lpScrflObj_nonneg {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i) {locF : F → X} {locC : C → X}
    {k : ℕ} {x : F → ℝ} {y : Finset C → F → C → ℝ} (h : IsLPSCRFLFeasible k x y) :
    0 ≤ lpScrflObj cost locF locC k x y := by
  rw [isLPSCRFLFeasible_iff] at h
  rw [lpScrflObj_def, worstCaseAssignCost_def]
  exact add_nonneg (firstStageCost_nonneg hcost h.1)
    (worstCaseScenarioValue_nonneg fun S hS => scenarioAssignCost_nonneg locF locC (h.2.2.2 S hS))

lemma staticScrflObj_nonneg {F C X : Type*} [Fintype F] [Fintype C] [PseudoMetricSpace X]
    {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i) (locF : F → X) (locC : C → X)
    (k : ℕ) {x : F → ℝ} {y : F → C → ℝ} (h : IsStaticSCRFLFeasible k x y) :
    0 ≤ staticScrflObj cost locF locC k x y := by
  rw [staticScrflObj_eq_lpScrflObj]
  exact lpScrflObj_nonneg hcost h.toLPSCRFL

lemma optLPSCRFL_le_optSCRFL {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) (k : ℕ) :
    optLPSCRFL cost locF locC k ≤ optSCRFL cost locF locC k := by
  rw [optLPSCRFL_def, optSCRFL_def]
  obtain ⟨x₀, y₀, h₀⟩ := exists_isSCRFLFeasible (F := F) (C := C) k
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro v ⟨x, y, hxy, rfl⟩
    exact lpScrflObj_nonneg hcost hxy
  · exact ⟨scrflObj cost locF locC k x₀ y₀, x₀, y₀, h₀, rfl⟩
  · rintro v ⟨x, y, hxy, rfl⟩
    exact ⟨fun i => (x i : ℝ), y, hxy.toLPSCRFL, scrflObj_eq_lpScrflObj cost locF locC k x y⟩

lemma optLPSCRFL_le_optStaticSCRFL {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) (k : ℕ) :
    optLPSCRFL cost locF locC k ≤ optStaticSCRFL cost locF locC k := by
  rw [optLPSCRFL_def, optStaticSCRFL_def]
  obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticSCRFLFeasible (F := F) (C := C) k
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro v ⟨x, y, hxy, rfl⟩
    exact lpScrflObj_nonneg hcost hxy
  · exact ⟨staticScrflObj cost locF locC k x₀ y₀, x₀, y₀, h₀, rfl⟩
  · rintro v ⟨x, y, hxy, rfl⟩
    exact ⟨x, liftStaticPolicy y, hxy.toLPSCRFL, staticScrflObj_eq_lpScrflObj cost locF locC k x y⟩

end SoftCapacitatedRelaxationProps

section DeterministicSorting

@[instance_reducible]
private noncomputable def lexOrder {ι : Type*} [Fintype ι] (w : ι → ℝ) : LinearOrder ι := by
  classical
  exact LinearOrder.lift' (fun a => toLex (w a, Fintype.equivFin ι a))
    (fun _ _ h => (Fintype.equivFin ι).injective (Prod.ext_iff.1 (toLex.injective h)).2)

/-- Deterministic nondecreasing order equivalence `Fin (Fintype.card ι) ≃ ι` sorted by
weight function `w : ι → ℝ` with tie-breaking via `Fintype.equivFin ι`. -/
noncomputable def sortedOrder {ι : Type*} [Fintype ι] (w : ι → ℝ) : Fin (Fintype.card ι) ≃ ι :=
  ((@Finset.orderIsoOfFin ι (lexOrder w) Finset.univ (Fintype.card ι)
    Finset.card_univ).toEquiv).trans (Equiv.subtypeUnivEquiv Finset.mem_univ)

lemma sortedOrder_mono {ι : Type*} [Fintype ι] (w : ι → ℝ) {p q : Fin (Fintype.card ι)}
    (hpq : p ≤ q) : w (sortedOrder w p) ≤ w (sortedOrder w q) := by
  let lo : LinearOrder ι := lexOrder w
  have hle := (@Finset.orderIsoOfFin ι lo Finset.univ (Fintype.card ι)
    Finset.card_univ).monotone hpq
  rcases Prod.Lex.le_iff.1 hle with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

end DeterministicSorting

end Papers.arxiv_2011_04925
end
