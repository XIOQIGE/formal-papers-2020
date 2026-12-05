module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Pierre Fraigniaud, Petr A.
   Golovach, "Present-Biased Optimization", arXiv:2012.14736v1 (December 2020),
   https://arxiv.org/abs/2012.14736v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.Linarith

/-!
# Present-Biased Optimization: Models, Biased Cost Functions, and Planning Traces

This module defines the combinatorial optimization framework of Fomin, Fraigniaud, and Golovach
(`arXiv:2012.14736`, Sections 2.1, 2.2, 2.3, and 3):

- `OptInstance`: finite ground set `ground`, feasible solution family `feasible`, and non-negative
  element weight function `weight`, together with sub-instance deletion `OptInstance.deleteSet`.
- `MinimizationProblem` and `MaximizationProblem`: upward-closed minimization problems and
  downward-closed maximization problems, preserved under `deleteSet`.
- `cost`, `biasedCost`, `maxBiasedCost`, `optMin`, `optMax`: additive solution cost, present-biased
  evaluation functions `c_β`, and optimal solution costs.
- `IsMinimalFeasible` and `IsMaximalFeasible`: non-superfluous feasible solutions for
  minimization and inclusion-wise maximal feasible solutions for maximization.
- `MinPlanTrace` and `MaxCompletionPlanTrace`: inductive multi-step planning traces for
  present-biased agents (including `α`-approximate evaluation, superfluous-choice avoidance,
  consistency, and downward-closed maximization completions).

## Main declarations

- `OptInstance`, `OptInstance.ofNatWeight`, `OptInstance.deleteSet`
- `MinimizationProblem`, `MinimizationProblem.deleteSet`, `MaximizationProblem`,
  `MaximizationProblem.deleteSet`
- `cost`, `biasedCost`, `maxBiasedCost`, `optMin`, `optMax`
- `IsMinimalFeasible`, `IsMaximalFeasible`
- `MinPlanTrace`, `MaxCompletionPlanTrace`

## Source correspondence

From `Procrastination-arxiv.tex`:

- Section 2.1 (`\label{sec:modelanddefinition}`), Eq. `\eqref{eq:cost-beta}`: `OptInstance`,
  `MinimizationProblem`, `cost`, `biasedCost`, `optMin`, `MinPlanTrace`.
- Section 2.2 (`\label{subsec:worst_case}`): `IsMinimalFeasible` (non-superfluous solutions).
- Section 2.3: consistency restriction in `MinPlanTrace`.
- Section 3 (`\label{sec:min2}`): `MaximizationProblem`, `maxBiasedCost`, `optMax`,
  `IsMaximalFeasible`, `MaxCompletionPlanTrace`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_14736

section Instances

/-- A finite weighted combinatorial optimization instance over ground type `α`. -/
@[ext]
structure OptInstance (α : Type*) where
  /-- Finite ground set of elements. -/
  ground : Finset α
  /-- Family of feasible subsets of `ground`. -/
  feasible : Finset (Finset α)
  /-- Every feasible solution is a subset of `ground`. -/
  subset_ground : ∀ S ∈ feasible, S ⊆ ground
  /-- Non-negative weight function on elements. -/
  weight : α → ℝ
  /-- Weights are non-negative on `ground`. -/
  weight_nonneg : ∀ x ∈ ground, 0 ≤ weight x

/-- Construct an `OptInstance` from a natural-number weight function `w : α → ℕ`. -/
def OptInstance.ofNatWeight {α : Type*} (ground : Finset α) (feasible : Finset (Finset α))
    (hsub : ∀ S ∈ feasible, S ⊆ ground) (w : α → ℕ) : OptInstance α where
  ground := ground
  feasible := feasible
  subset_ground := hsub
  weight := fun x ↦ (w x : ℝ)
  weight_nonneg := fun _ _ ↦ Nat.cast_nonneg _

/-- Sub-instance `I \ D` obtained after committing to elements `D`. -/
def OptInstance.deleteSet {α : Type*} [DecidableEq α] (I : OptInstance α)
    (D : Finset α) : OptInstance α where
  ground := I.ground \ D
  feasible := I.feasible.image (fun S ↦ S \ D)
  subset_ground := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
    exact Finset.sdiff_subset_sdiff (I.subset_ground S hS) (Finset.Subset.refl D)
  weight := I.weight
  weight_nonneg := fun x hx ↦ I.weight_nonneg x (Finset.mem_sdiff.mp hx).1

/-- Additive cost `c(S) = ∑_{x ∈ S} w(x)` of a subset `S`. -/
def cost {α : Type*} (I : OptInstance α) (S : Finset α) : ℝ :=
  ∑ x ∈ S, I.weight x

/-- An upward-closed minimization problem instance (`\label{sec:modelanddefinition}`). -/
structure MinimizationProblem (α : Type*) extends OptInstance α where
  /-- The entire ground set is feasible. -/
  ground_feasible : ground ∈ feasible
  /-- Feasible solutions are closed upward within `ground`. -/
  upward_closed : ∀ S ∈ feasible, ∀ S' ⊆ ground, S ⊆ S' → S' ∈ feasible

/-- Deleting committed elements `D` preserves `MinimizationProblem`. -/
def MinimizationProblem.deleteSet {α : Type*} [DecidableEq α]
    (I : MinimizationProblem α) (D : Finset α) : MinimizationProblem α where
  toOptInstance := I.toOptInstance.deleteSet D
  ground_feasible := Finset.mem_image.mpr ⟨I.ground, I.ground_feasible, rfl⟩
  upward_closed := by
    intro T hT T' hT'sub hTT'
    rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
    have hT'subG : T' ⊆ I.ground := hT'sub.trans Finset.sdiff_subset
    have hsub : S ⊆ T' ∪ (I.ground ∩ D) := by
      intro x hx
      by_cases hxD : x ∈ D
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨I.subset_ground S hS hx, hxD⟩)
      · exact Finset.mem_union_left _ (hTT' (Finset.mem_sdiff.mpr ⟨hx, hxD⟩))
    have hmem : T' ∪ (I.ground ∩ D) ∈ I.feasible :=
      I.upward_closed S hS (T' ∪ (I.ground ∩ D))
        (Finset.union_subset hT'subG Finset.inter_subset_left) hsub
    refine Finset.mem_image.mpr ⟨T' ∪ (I.ground ∩ D), hmem, ?_⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hxT' | ⟨_, hxD⟩, hxnotD⟩
      · exact hxT'
      · exact (hxnotD hxD).elim
    · intro hxT'
      exact ⟨Or.inl hxT', (Finset.mem_sdiff.mp (hT'sub hxT')).2⟩

/-- A downward-closed maximization problem instance (`\label{sec:min2}`). -/
structure MaximizationProblem (α : Type*) extends OptInstance α where
  /-- The empty set is feasible. -/
  empty_feasible : ∅ ∈ feasible
  /-- Feasible solutions are closed downward. -/
  downward_closed : ∀ S ∈ feasible, ∀ S' ⊆ S, S' ∈ feasible

/-- Deleting committed elements `D` preserves `MaximizationProblem`. -/
def MaximizationProblem.deleteSet {α : Type*} [DecidableEq α]
    (I : MaximizationProblem α) (D : Finset α) : MaximizationProblem α where
  toOptInstance := I.toOptInstance.deleteSet D
  empty_feasible := Finset.mem_image.mpr ⟨∅, I.empty_feasible, Finset.empty_sdiff D⟩
  downward_closed := by
    intro T hT T' hT'T
    rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
    have hT'S : T' ⊆ S := hT'T.trans Finset.sdiff_subset
    refine Finset.mem_image.mpr ⟨T', I.downward_closed S hS T' hT'S, ?_⟩
    ext x
    rw [Finset.mem_sdiff]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, (Finset.mem_sdiff.mp (hT'T hx)).2⟩⟩

end Instances

end Papers.arxiv_2012_14736

end

public section

namespace Papers.arxiv_2012_14736

section InstanceAPI

/-- Definitional unfolding of `(I.deleteSet D).feasible`. -/
theorem mem_deleteSet_feasible_iff {α : Type*} [DecidableEq α] {I : OptInstance α}
    {D T : Finset α} :
    T ∈ (I.deleteSet D).feasible ↔ ∃ S ∈ I.feasible, S \ D = T :=
  Finset.mem_image

@[simp]
theorem deleteSet_ground {α : Type*} [DecidableEq α] (I : OptInstance α) (D : Finset α) :
    (I.deleteSet D).ground = I.ground \ D :=
  rfl

@[simp]
theorem deleteSet_weight {α : Type*} [DecidableEq α] (I : OptInstance α) (D : Finset α) :
    (I.deleteSet D).weight = I.weight :=
  rfl

@[simp]
theorem deleteSet_empty {α : Type*} [DecidableEq α] (I : OptInstance α) :
    I.deleteSet ∅ = I := by
  ext <;> simp [OptInstance.deleteSet]

@[simp]
theorem MinimizationProblem.toOptInstance_deleteSet {α : Type*} [DecidableEq α]
    (I : MinimizationProblem α) (D : Finset α) :
    (I.deleteSet D).toOptInstance = I.toOptInstance.deleteSet D :=
  rfl

@[simp]
theorem MinimizationProblem.deleteSet_weight {α : Type*} [DecidableEq α]
    (I : MinimizationProblem α) (D : Finset α) :
    (I.deleteSet D).weight = I.weight :=
  rfl

/-- In an upward-closed minimization problem, combining any feasible solution `T` of
`I.deleteSet D` with `I.ground ∩ D` gives a feasible solution of `I`. -/
theorem MinimizationProblem.union_inter_feasible_of_mem_deleteSet {α : Type*} [DecidableEq α]
    (I : MinimizationProblem α) {D T : Finset α}
    (hT : T ∈ (I.deleteSet D).feasible) : T ∪ (I.ground ∩ D) ∈ I.feasible := by
  rcases mem_deleteSet_feasible_iff.mp hT with ⟨S, hS, rfl⟩
  have hsub : S ⊆ (S \ D) ∪ (I.ground ∩ D) := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨I.subset_ground S hS hx, hxD⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxD⟩)
  exact I.upward_closed S hS ((S \ D) ∪ (I.ground ∩ D))
    (Finset.union_subset (Finset.sdiff_subset.trans (I.subset_ground S hS))
      Finset.inter_subset_left) hsub

@[simp]
theorem MaximizationProblem.toOptInstance_deleteSet {α : Type*} [DecidableEq α]
    (I : MaximizationProblem α) (D : Finset α) :
    (I.deleteSet D).toOptInstance = I.toOptInstance.deleteSet D :=
  rfl

end InstanceAPI

section Costs

variable {α : Type*}

/-- Definitional unfolding of `cost`. -/
theorem cost_def (I : OptInstance α) (S : Finset α) :
    cost I S = ∑ x ∈ S, I.weight x :=
  rfl

@[simp]
theorem cost_empty (I : OptInstance α) : cost I ∅ = 0 := by
  simp [cost]

@[simp]
theorem cost_singleton (I : OptInstance α) (x : α) : cost I {x} = I.weight x := by
  simp [cost]

theorem cost_nonneg (I : OptInstance α) {S : Finset α} (hS : S ⊆ I.ground) :
    0 ≤ cost I S :=
  Finset.sum_nonneg fun x hx ↦ I.weight_nonneg x (hS hx)

theorem cost_le_cost_of_subset (I : OptInstance α) {S T : Finset α}
    (hT : T ⊆ I.ground) (hST : S ⊆ T) :
    cost I S ≤ cost I T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun x hx _ ↦ I.weight_nonneg x (hT hx)

theorem cost_erase_add [DecidableEq α] (I : OptInstance α) {S : Finset α} {x : α}
    (hx : x ∈ S) :
    I.weight x + cost I (S.erase x) = cost I S :=
  Finset.add_sum_erase S I.weight hx

/-- Present-biased minimization cost `c_β(S) = w(x*) + β * c(S \ {x*})` where `x* ∈ argmin_{y ∈ S}
w(y)` (Eq. `\eqref{eq:cost-beta}`). -/
noncomputable def biasedCost (I : OptInstance α) (β : ℝ) (S : Finset α) : ℝ :=
  if hS : S.Nonempty then
    let m := (S.image I.weight).min' (hS.image _)
    m + β * (cost I S - m)
  else 0

/-- Characterization of `biasedCost` using any minimum-weight element `x ∈ S`. -/
theorem biasedCost_of_isMin [DecidableEq α] (I : OptInstance α) (β : ℝ) {S : Finset α}
    {x : α} (hx : x ∈ S) (hmin : ∀ y ∈ S, I.weight x ≤ I.weight y) :
    biasedCost I β S = I.weight x + β * cost I (S.erase x) := by
  have hS : S.Nonempty := ⟨x, hx⟩
  have hm : (S.image I.weight).min' (hS.image _) = I.weight x := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem I.weight hx)
    · rw [Finset.le_min'_iff]
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      exact hmin y hy
  have herase : cost I S - I.weight x = cost I (S.erase x) := by
    linarith [cost_erase_add I hx]
  simp [biasedCost, hS, hm, herase]

@[simp]
theorem biasedCost_empty (I : OptInstance α) (β : ℝ) :
    biasedCost I β ∅ = 0 := by
  simp [biasedCost]

@[simp]
theorem biasedCost_singleton (I : OptInstance α) (β : ℝ) (x : α) :
    biasedCost I β {x} = I.weight x := by
  classical
  rw [biasedCost_of_isMin I β (Finset.mem_singleton_self x) (by simp)]
  simp

theorem weight_le_biasedCost_of_isMin (I : OptInstance α) {β : ℝ}
    (hβ : 0 ≤ β) {S : Finset α} (hS : S ⊆ I.ground) {x : α} (hx : x ∈ S)
    (hmin : ∀ y ∈ S, I.weight x ≤ I.weight y) :
    I.weight x ≤ biasedCost I β S := by
  classical
  rw [biasedCost_of_isMin I β hx hmin]
  have hnonneg : 0 ≤ cost I (S.erase x) :=
    cost_nonneg I ((Finset.erase_subset x S).trans hS)
  nlinarith

theorem biasedCost_le_cost_of_le_one (I : OptInstance α) {β : ℝ}
    (hβ : β ≤ 1) {S : Finset α} (hS : S ⊆ I.ground) :
    biasedCost I β S ≤ cost I S := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image S I.weight hne
    rw [biasedCost_of_isMin I β hw hmin, ← cost_erase_add I hw]
    have hnonneg : 0 ≤ cost I (S.erase w) :=
      cost_nonneg I ((Finset.erase_subset w S).trans hS)
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

theorem mul_cost_le_biasedCost_of_le_one (I : OptInstance α) {β : ℝ}
    (hβ1 : β ≤ 1) {S : Finset α} (hS : S ⊆ I.ground) :
    β * cost I S ≤ biasedCost I β S := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image S I.weight hne
    rw [biasedCost_of_isMin I β hw hmin, ← cost_erase_add I hw]
    have hw0 : 0 ≤ I.weight w := I.weight_nonneg w (hS hw)
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

theorem cost_le_biasedCost_of_one_le (I : OptInstance α) {β : ℝ}
    (hβ : 1 ≤ β) {S : Finset α} (hS : S ⊆ I.ground) :
    cost I S ≤ biasedCost I β S := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image S I.weight hne
    rw [biasedCost_of_isMin I β hw hmin, ← cost_erase_add I hw]
    have hnonneg : 0 ≤ cost I (S.erase w) :=
      cost_nonneg I ((Finset.erase_subset w S).trans hS)
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

theorem biasedCost_le_mul_cost_of_one_le (I : OptInstance α) {β : ℝ}
    (hβ : 1 ≤ β) {S : Finset α} (hS : S ⊆ I.ground) :
    biasedCost I β S ≤ β * cost I S := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image S I.weight hne
    rw [biasedCost_of_isMin I β hw hmin, ← cost_erase_add I hw]
    have hw0 : 0 ≤ I.weight w := I.weight_nonneg w (hS hw)
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- Present-biased maximization cost `c_β(S) = w(x*) + β * c(S \ {x*})` where `x* ∈ argmax_{y ∈ S}
w(y)` (Section 1 / Section 3). -/
noncomputable def maxBiasedCost (I : OptInstance α) (β : ℝ) (S : Finset α) : ℝ :=
  if hS : S.Nonempty then
    let m := (S.image I.weight).max' (hS.image _)
    m + β * (cost I S - m)
  else 0

/-- Characterization of `maxBiasedCost` using any maximum-weight element `x ∈ S`. -/
theorem maxBiasedCost_of_isMax [DecidableEq α] (I : OptInstance α) (β : ℝ) {S : Finset α}
    {x : α} (hx : x ∈ S) (hmax : ∀ y ∈ S, I.weight y ≤ I.weight x) :
    maxBiasedCost I β S = I.weight x + β * cost I (S.erase x) := by
  have hS : S.Nonempty := ⟨x, hx⟩
  have hm : (S.image I.weight).max' (hS.image _) = I.weight x := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      exact hmax y hy
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem I.weight hx)
  have herase : cost I S - I.weight x = cost I (S.erase x) := by
    linarith [cost_erase_add I hx]
  simp [maxBiasedCost, hS, hm, herase]

@[simp]
theorem maxBiasedCost_empty (I : OptInstance α) (β : ℝ) :
    maxBiasedCost I β ∅ = 0 := by
  simp [maxBiasedCost]

@[simp]
theorem maxBiasedCost_singleton (I : OptInstance α) (β : ℝ) (x : α) :
    maxBiasedCost I β {x} = I.weight x := by
  classical
  rw [maxBiasedCost_of_isMax I β (Finset.mem_singleton_self x) (by simp)]
  simp

theorem mul_cost_le_maxBiasedCost_of_le_one (I : OptInstance α) {β : ℝ}
    (hβ1 : β ≤ 1) {S : Finset α} (hS : S ⊆ I.ground) :
    β * cost I S ≤ maxBiasedCost I β S := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image S I.weight hne
    rw [maxBiasedCost_of_isMax I β hw hmax, ← cost_erase_add I hw]
    have hw0 : 0 ≤ I.weight w := I.weight_nonneg w (hS hw)
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

theorem maxBiasedCost_le_cost_of_le_one (I : OptInstance α) {β : ℝ}
    (hβ : β ≤ 1) {S : Finset α} (hS : S ⊆ I.ground) :
    maxBiasedCost I β S ≤ cost I S := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image S I.weight hne
    rw [maxBiasedCost_of_isMax I β hw hmax, ← cost_erase_add I hw]
    have hnonneg : 0 ≤ cost I (S.erase w) :=
      cost_nonneg I ((Finset.erase_subset w S).trans hS)
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

theorem cost_le_maxBiasedCost_of_one_le (I : OptInstance α) {β : ℝ}
    (hβ : 1 ≤ β) {S : Finset α} (hS : S ⊆ I.ground) :
    cost I S ≤ maxBiasedCost I β S := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image S I.weight hne
    rw [maxBiasedCost_of_isMax I β hw hmax, ← cost_erase_add I hw]
    have hnonneg : 0 ≤ cost I (S.erase w) :=
      cost_nonneg I ((Finset.erase_subset w S).trans hS)
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- Optimal minimum cost `opt(I)` over feasible solutions of `I`. -/
noncomputable def optMin (I : OptInstance α) : ℝ :=
  if hF : I.feasible.Nonempty then
    (I.feasible.image (cost I)).min' (hF.image _)
  else 0

theorem optMin_le_cost (I : OptInstance α) {S : Finset α} (hS : S ∈ I.feasible) :
    optMin I ≤ cost I S := by
  have hF : I.feasible.Nonempty := ⟨S, hS⟩
  simp only [optMin, hF, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (cost I) hS)

theorem exists_optMin (I : OptInstance α) (hF : I.feasible.Nonempty) :
    ∃ S ∈ I.feasible, cost I S = optMin I := by
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image I.feasible (cost I) hF
  refine ⟨S, hS, le_antisymm ?_ (optMin_le_cost I hS)⟩
  simp only [optMin, hF, ↓reduceDIte, Finset.le_min'_iff]
  intro c hc
  rcases Finset.mem_image.mp hc with ⟨T, hT, rfl⟩
  exact hmin T hT

theorem optMin_nonneg (I : OptInstance α) : 0 ≤ optMin I := by
  by_cases hF : I.feasible.Nonempty
  · obtain ⟨S, hS, hEq⟩ := exists_optMin I hF
    rw [← hEq]
    exact cost_nonneg I (I.subset_ground S hS)
  · simp [optMin, hF]

theorem optMin_deleteSet_le [DecidableEq α] (I : OptInstance α) (D : Finset α) :
    optMin (I.deleteSet D) ≤ optMin I := by
  by_cases hF : I.feasible.Nonempty
  · obtain ⟨S, hS, hEq⟩ := exists_optMin I hF
    have hSD : S \ D ∈ (I.deleteSet D).feasible :=
      Finset.mem_image.mpr ⟨S, hS, rfl⟩
    calc
      optMin (I.deleteSet D) ≤ cost (I.deleteSet D) (S \ D) := optMin_le_cost _ hSD
      _ = cost I (S \ D) := rfl
      _ ≤ cost I S := cost_le_cost_of_subset I (I.subset_ground S hS) Finset.sdiff_subset
      _ = optMin I := hEq
  · have hFD : ¬ (I.deleteSet D).feasible.Nonempty := by
      rintro ⟨T, hT⟩
      rcases mem_deleteSet_feasible_iff.mp hT with ⟨S, hS, _⟩
      exact hF ⟨S, hS⟩
    simp [optMin, hF, hFD]

/-- Optimal maximum cost `opt(I)` over feasible solutions of `I`. -/
noncomputable def optMax (I : OptInstance α) : ℝ :=
  if hF : I.feasible.Nonempty then
    (I.feasible.image (cost I)).max' (hF.image _)
  else 0

theorem cost_le_optMax (I : OptInstance α) {S : Finset α} (hS : S ∈ I.feasible) :
    cost I S ≤ optMax I := by
  have hF : I.feasible.Nonempty := ⟨S, hS⟩
  simp only [optMax, hF, ↓reduceDIte]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (cost I) hS)

theorem exists_optMax (I : OptInstance α) (hF : I.feasible.Nonempty) :
    ∃ S ∈ I.feasible, cost I S = optMax I := by
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image I.feasible (cost I) hF
  refine ⟨S, hS, le_antisymm (cost_le_optMax I hS) ?_⟩
  simp only [optMax, hF, ↓reduceDIte, Finset.max'_le_iff]
  intro c hc
  rcases Finset.mem_image.mp hc with ⟨T, hT, rfl⟩
  exact hmax T hT

theorem optMax_nonneg (I : OptInstance α) : 0 ≤ optMax I := by
  by_cases hF : I.feasible.Nonempty
  · obtain ⟨S, hS, hEq⟩ := exists_optMax I hF
    rw [← hEq]
    exact cost_nonneg I (I.subset_ground S hS)
  · simp [optMax, hF]

theorem optMax_deleteSet_le [DecidableEq α] (I : OptInstance α) (D : Finset α) :
    optMax (I.deleteSet D) ≤ optMax I := by
  by_cases hF : I.feasible.Nonempty
  · obtain ⟨T, hT, hEq⟩ :=
      exists_optMax (I.deleteSet D)
        (let ⟨S, hS⟩ := hF; ⟨S \ D, Finset.mem_image.mpr ⟨S, hS, rfl⟩⟩)
    rcases mem_deleteSet_feasible_iff.mp hT with ⟨S, hS, rfl⟩
    calc
      optMax (I.deleteSet D) = cost I (S \ D) := hEq.symm
      _ ≤ cost I S := cost_le_cost_of_subset I (I.subset_ground S hS) Finset.sdiff_subset
      _ ≤ optMax I := cost_le_optMax I hS
  · have hFD : ¬ (I.deleteSet D).feasible.Nonempty := by
      rintro ⟨T, hT⟩
      rcases mem_deleteSet_feasible_iff.mp hT with ⟨S, hS, _⟩
      exact hF ⟨S, hS⟩
    simp [optMax, hF, hFD]

end Costs

section PlanningTraces

variable {α : Type*} [DecidableEq α]

/-- A feasible solution `S` has no superfluous elements (`\label{subsec:worst_case}`). -/
def IsMinimalFeasible (I : OptInstance α) (S : Finset α) : Prop :=
  S ∈ I.feasible ∧ ∀ x ∈ S, S.erase x ∉ I.feasible

/-- Definitional unfolding of `IsMinimalFeasible`. -/
theorem isMinimalFeasible_def (I : OptInstance α) (S : Finset α) :
    IsMinimalFeasible I S ↔ S ∈ I.feasible ∧ ∀ x ∈ S, S.erase x ∉ I.feasible := by
  simp [IsMinimalFeasible]

@[simp]
theorem isMinimalFeasible_iff (I : OptInstance α) (S : Finset α) :
    IsMinimalFeasible I S ↔ S ∈ I.feasible ∧ ∀ x ∈ S, S.erase x ∉ I.feasible := by
  simp [IsMinimalFeasible]

/-- Every feasible solution `S ∈ I.feasible` contains an inclusion-minimal feasible subset. -/
theorem exists_isMinimalFeasible_subset (I : OptInstance α) {S : Finset α}
    (hS : S ∈ I.feasible) :
    ∃ M ⊆ S, IsMinimalFeasible I M := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hmin : ∀ x ∈ S, S.erase x ∉ I.feasible
    · exact ⟨S, Finset.Subset.rfl, (isMinimalFeasible_iff I S).mpr ⟨hS, hmin⟩⟩
    · rw [not_forall] at hmin
      rcases hmin with ⟨x, hx⟩
      rw [not_imp, not_not] at hx
      have hcard : (S.erase x).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hx.1
      obtain ⟨M, hMsub, hMmin⟩ := ih (S.erase x).card hcard hx.2 rfl
      exact ⟨M, hMsub.trans (Finset.erase_subset x S), hMmin⟩

/-- Every instance with a non-empty feasible family attains `optMin I` at a minimal feasible
solution. -/
theorem exists_optMin_isMinimalFeasible (I : OptInstance α) (hF : I.feasible.Nonempty) :
    ∃ S, IsMinimalFeasible I S ∧ cost I S = optMin I := by
  obtain ⟨S_opt, hS_opt, hopt⟩ := exists_optMin I hF
  obtain ⟨M, hMsub, hMmin⟩ := exists_isMinimalFeasible_subset I hS_opt
  have hMfeas : M ∈ I.feasible := ((isMinimalFeasible_iff I M).mp hMmin).1
  have hle : cost I M ≤ cost I S_opt :=
    cost_le_cost_of_subset I (I.subset_ground S_opt hS_opt) hMsub
  have hge : optMin I ≤ cost I M := optMin_le_cost I hMfeas
  exact ⟨M, hMmin, le_antisymm (hopt ▸ hle) hge⟩

/-- A feasible solution `S` is inclusion-wise maximal in `I` (`\label{sec:min2}`). -/
def IsMaximalFeasible (I : OptInstance α) (S : Finset α) : Prop :=
  S ∈ I.feasible ∧ ∀ x ∈ I.ground \ S, insert x S ∉ I.feasible

/-- Definitional unfolding of `IsMaximalFeasible`. -/
theorem isMaximalFeasible_def (I : OptInstance α) (S : Finset α) :
    IsMaximalFeasible I S ↔ S ∈ I.feasible ∧ ∀ x ∈ I.ground \ S, insert x S ∉ I.feasible := by
  simp [IsMaximalFeasible]

@[simp]
theorem isMaximalFeasible_iff (I : OptInstance α) (S : Finset α) :
    IsMaximalFeasible I S ↔ S ∈ I.feasible ∧ ∀ x ∈ I.ground \ S, insert x S ∉ I.feasible := by
  simp [IsMaximalFeasible]

/-- Multi-step present-biased planning execution on a minimization instance `I` with bias `β`,
approximation factor `α`, optional superfluous-choice avoidance `avoidSuperfluous`, and optional
consistency restriction `consistent` (Sections 2.1–2.3). -/
structure MinPlanTrace (I : OptInstance α) (β approx : ℝ)
    (avoidSuperfluous consistent : Bool) where
  /-- Number of steps performed by the agent. -/
  steps : ℕ
  /-- Element `x_j` selected at step `j`. -/
  elem : Fin steps → α
  /-- Biased `approx`-approximate feasible solution `S_j` evaluated at step `j`. -/
  cand : Fin steps → Finset α
  /-- Feasible membership `S_j ∈ F(I \ {x_0, ..., x_{j-1}})`. -/
  cand_mem_feasible :
    ∀ j : Fin steps,
      cand j ∈ (I.deleteSet ((Finset.univ.filter fun i : Fin steps ↦ i < j).image elem)).feasible
  /-- Non-emptiness of `S_j`. -/
  cand_nonempty : ∀ j : Fin steps, (cand j).Nonempty
  /-- `approx`-approximate `c_β`-optimality of `S_j` among admissible feasible solutions of `I_j`:
  restricted to minimal feasible solutions when `avoidSuperfluous = true` (Section 2.2), and to
  solutions contained in all prior candidates `cand i` (`i < j`) when `consistent = true`
  (Section 2.3). -/
  cand_approx :
    ∀ j : Fin steps,
      let D := (Finset.univ.filter fun i : Fin steps ↦ i < j).image elem
      ∀ S ∈ (I.deleteSet D).feasible,
        (avoidSuperfluous = true → IsMinimalFeasible (I.deleteSet D) S) →
        (consistent = true → ∀ i : Fin steps, i < j → S ⊆ cand i) →
        biasedCost (I.deleteSet D) β (cand j) ≤ approx * biasedCost (I.deleteSet D) β S
  /-- `x_j ∈ S_j`. -/
  elem_mem_cand : ∀ j : Fin steps, elem j ∈ cand j
  /-- `x_j ∈ argmin_{y ∈ S_j} w(y)`. -/
  elem_isMin : ∀ j : Fin steps, ∀ y ∈ cand j, I.weight (elem j) ≤ I.weight y
  /-- The agent does not stop strictly before `steps`. -/
  not_feasible_before :
    ∀ k : ℕ, k < steps →
      ((Finset.univ.filter fun i : Fin steps ↦ (i : ℕ) < k).image elem) ∉ I.feasible
  /-- The constructed set `{x_0, ..., x_{steps-1}}` is feasible for `I`. -/
  feasible_final : (Finset.univ.image elem) ∈ I.feasible
  /-- When avoiding superfluous choices, each `S_j` is minimal feasible in `I_j`. -/
  minimal_if :
    avoidSuperfluous = true →
      ∀ j : Fin steps,
        let D := (Finset.univ.filter fun i : Fin steps ↦ i < j).image elem
        IsMinimalFeasible (I.deleteSet D) (cand j)
  /-- When avoiding inconsistent choices, `x_{j₂} ∈ S_{j₁}` for all `j₁ ≤ j₂`. -/
  consistent_if :
    consistent = true →
      ∀ j₁ j₂ : Fin steps, j₁ ≤ j₂ → elem j₂ ∈ cand j₁

end PlanningTraces

end Papers.arxiv_2012_14736

end

@[expose] public section

namespace Papers.arxiv_2012_14736

variable {α : Type*} [DecidableEq α]

/-- Partial solution `{x_0, ..., x_{k-1}}` after `k` steps of `tr`. -/
def MinPlanTrace.partialSet {I : OptInstance α} {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I β approx av co) (k : ℕ) : Finset α :=
  (Finset.univ.filter fun i : Fin tr.steps ↦ (i : ℕ) < k).image tr.elem

/-- Final solution `{x_0, ..., x_{steps-1}}` returned by `tr`. -/
def MinPlanTrace.solution {I : OptInstance α} {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I β approx av co) : Finset α :=
  Finset.univ.image tr.elem

end Papers.arxiv_2012_14736

end

public section

namespace Papers.arxiv_2012_14736

variable {α : Type*} [DecidableEq α]

/-- Definitional unfolding of `MinPlanTrace.partialSet`. -/
theorem MinPlanTrace.partialSet_def {I : OptInstance α} {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I β approx av co) (k : ℕ) :
    tr.partialSet k = (Finset.univ.filter fun i : Fin tr.steps ↦ (i : ℕ) < k).image tr.elem :=
  rfl

@[simp]
theorem MinPlanTrace.mem_partialSet_iff {I : OptInstance α} {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I β approx av co) (k : ℕ) (x : α) :
    x ∈ tr.partialSet k ↔ ∃ i : Fin tr.steps, (i : ℕ) < k ∧ tr.elem i = x := by
  simp [MinPlanTrace.partialSet]

/-- Definitional unfolding of `MinPlanTrace.solution`. -/
theorem MinPlanTrace.solution_def {I : OptInstance α} {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I β approx av co) :
    tr.solution = Finset.univ.image tr.elem :=
  rfl

@[simp]
theorem MinPlanTrace.mem_solution_iff {I : OptInstance α} {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I β approx av co) (x : α) :
    x ∈ tr.solution ↔ ∃ i : Fin tr.steps, tr.elem i = x := by
  simp [MinPlanTrace.solution]

section PlanningTraces

theorem MinPlanTrace.partialSet_steps {I : OptInstance α} {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I β approx av co) :
    tr.partialSet tr.steps = tr.solution := by
  ext x
  simp [MinPlanTrace.partialSet, MinPlanTrace.solution]

theorem MinPlanTrace.elem_notMem_partialSet {I : OptInstance α} {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I β approx av co) (j : Fin tr.steps) :
    tr.elem j ∉ tr.partialSet j := by
  have hsub := (I.deleteSet (tr.partialSet j)).subset_ground (tr.cand j) (tr.cand_mem_feasible j)
  have hmem := hsub (tr.elem_mem_cand j)
  exact (Finset.mem_sdiff.mp hmem).2

theorem MinPlanTrace.elem_injective {I : OptInstance α} {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I β approx av co) :
    Function.Injective tr.elem := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hmem : tr.elem j ∈ tr.partialSet j :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, hij⟩
    exact tr.elem_notMem_partialSet j hmem
  · rfl
  · exfalso
    have hmem : tr.elem i ∈ tr.partialSet i :=
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩, hij.symm⟩
    exact tr.elem_notMem_partialSet i hmem

theorem MinPlanTrace.card_solution {I : OptInstance α} {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I β approx av co) :
    tr.solution.card = tr.steps := by
  rw [MinPlanTrace.solution, Finset.card_image_of_injective _ tr.elem_injective, Finset.card_fin]

theorem MinPlanTrace.cost_solution {I : OptInstance α} {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I β approx av co) :
    cost I tr.solution = ∑ j : Fin tr.steps, I.weight (tr.elem j) := by
  rw [MinPlanTrace.solution, cost, Finset.sum_image (fun i _ j _ h ↦ tr.elem_injective h)]

/-- Multi-step present-biased planning execution on a downward-closed maximization problem `I`
with bias `β` (Section 1 / Section 3, `\label{thm:min-max-beta}`). At each step `j`, given the
committed prefix `D_j = {x_0, ..., x_{j-1}}`, the agent evaluates feasible completions
`T ⊆ I.ground \ D_j` with `D_j ∪ T ∈ I.feasible`, picks `cand j` maximizing `maxBiasedCost`,
commits to `elem j ∈ argmax_{y ∈ cand j} w(y)`, and halts upon reaching an inclusion-wise
maximal feasible solution. -/
structure MaxCompletionPlanTrace (I : MaximizationProblem α) (β : ℝ) where
  /-- Number of steps performed by the agent. -/
  steps : ℕ
  /-- Element `x_j` selected at step `j`. -/
  elem : Fin steps → α
  /-- Biased-optimal feasible completion `cand j` of `D_j` evaluated at step `j`. -/
  cand : Fin steps → Finset α
  /-- `cand j` lies in the remaining ground set `I.ground \ D_j`. -/
  cand_sub_sdiff :
    ∀ j : Fin steps,
      cand j ⊆ I.ground \ ((Finset.univ.filter fun i : Fin steps ↦ i < j).image elem)
  /-- Adding `cand j` to `D_j` produces a feasible solution of `I`. -/
  cand_union_feasible :
    ∀ j : Fin steps,
      ((Finset.univ.filter fun i : Fin steps ↦ i < j).image elem) ∪ cand j ∈ I.feasible
  /-- Non-emptiness of `cand j`. -/
  cand_nonempty : ∀ j : Fin steps, (cand j).Nonempty
  /-- `c_β`-optimality of `cand j` among all feasible completions of `D_j`. -/
  cand_opt :
    ∀ j : Fin steps,
      let D := (Finset.univ.filter fun i : Fin steps ↦ i < j).image elem
      ∀ T ⊆ I.ground \ D, D ∪ T ∈ I.feasible →
        maxBiasedCost (I.toOptInstance.deleteSet D) β T ≤
          maxBiasedCost (I.toOptInstance.deleteSet D) β (cand j)
  /-- `x_j ∈ cand j`. -/
  elem_mem_cand : ∀ j : Fin steps, elem j ∈ cand j
  /-- `x_j ∈ argmax_{y ∈ cand j} w(y)`. -/
  elem_isMax : ∀ j : Fin steps, ∀ y ∈ cand j, I.weight y ≤ I.weight (elem j)
  /-- The agent does not stop strictly before `steps`. -/
  not_maximal_before :
    ∀ k : ℕ, k < steps →
      ¬ IsMaximalFeasible I.toOptInstance
          ((Finset.univ.filter fun i : Fin steps ↦ (i : ℕ) < k).image elem)
  /-- The constructed set `{x_0, ..., x_{steps-1}}` is maximal feasible for `I`. -/
  maximal_final : IsMaximalFeasible I.toOptInstance (Finset.univ.image elem)

end PlanningTraces

end Papers.arxiv_2012_14736

end

@[expose] public section

namespace Papers.arxiv_2012_14736

variable {α : Type*} [DecidableEq α]

/-- Partial solution `{x_0, ..., x_{k-1}}` after `k` steps of `tr`. -/
def MaxCompletionPlanTrace.partialSet {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) (k : ℕ) : Finset α :=
  (Finset.univ.filter fun i : Fin tr.steps ↦ (i : ℕ) < k).image tr.elem

/-- Final solution `{x_0, ..., x_{steps-1}}` returned by `tr`. -/
def MaxCompletionPlanTrace.solution {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) : Finset α :=
  Finset.univ.image tr.elem

end Papers.arxiv_2012_14736

end

public section

namespace Papers.arxiv_2012_14736

variable {α : Type*} [DecidableEq α]

/-- Definitional unfolding of `MaxCompletionPlanTrace.partialSet`. -/
theorem MaxCompletionPlanTrace.partialSet_def {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) (k : ℕ) :
    tr.partialSet k = (Finset.univ.filter fun i : Fin tr.steps ↦ (i : ℕ) < k).image tr.elem :=
  rfl

@[simp]
theorem MaxCompletionPlanTrace.mem_partialSet_iff {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) (k : ℕ) (x : α) :
    x ∈ tr.partialSet k ↔ ∃ i : Fin tr.steps, (i : ℕ) < k ∧ tr.elem i = x := by
  simp [MaxCompletionPlanTrace.partialSet]

/-- Definitional unfolding of `MaxCompletionPlanTrace.solution`. -/
theorem MaxCompletionPlanTrace.solution_def {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) :
    tr.solution = Finset.univ.image tr.elem :=
  rfl

@[simp]
theorem MaxCompletionPlanTrace.mem_solution_iff {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) (x : α) :
    x ∈ tr.solution ↔ ∃ i : Fin tr.steps, tr.elem i = x := by
  simp [MaxCompletionPlanTrace.solution]

theorem MaxCompletionPlanTrace.elem_notMem_partialSet {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) (j : Fin tr.steps) :
    tr.elem j ∉ tr.partialSet j :=
  (Finset.mem_sdiff.mp (tr.cand_sub_sdiff j (tr.elem_mem_cand j))).2

theorem MaxCompletionPlanTrace.elem_injective {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) :
    Function.Injective tr.elem := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hmem : tr.elem j ∈ tr.partialSet j :=
      (tr.mem_partialSet_iff j (tr.elem j)).mpr ⟨i, hlt, hij⟩
    exact tr.elem_notMem_partialSet j hmem
  · rfl
  · exfalso
    have hmem : tr.elem i ∈ tr.partialSet i :=
      (tr.mem_partialSet_iff i (tr.elem i)).mpr ⟨j, hgt, hij.symm⟩
    exact tr.elem_notMem_partialSet i hmem

theorem MaxCompletionPlanTrace.card_solution {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) :
    tr.solution.card = tr.steps := by
  rw [tr.solution_def, Finset.card_image_of_injective _ tr.elem_injective, Finset.card_fin]

theorem MaxCompletionPlanTrace.cost_solution {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) :
    cost I.toOptInstance tr.solution = ∑ j : Fin tr.steps, I.weight (tr.elem j) := by
  rw [tr.solution_def, cost_def, Finset.sum_image (fun i _ j _ h ↦ tr.elem_injective h)]

theorem MaxCompletionPlanTrace.solution_mem_feasible {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) :
    tr.solution ∈ I.feasible :=
  ((isMaximalFeasible_def _ _).mp tr.maximal_final).1

end Papers.arxiv_2012_14736
