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

public import Papers.arxiv_2012_14736.OverestimationAndMax

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximization Problems and Logarithmic Overestimation Bounds

This module formalizes Theorem 5 (`\label{thm:min-max-beta}`) on downward-closed maximization
problems and Corollary 1 (`\label{cor:upper}`) from Section 3 (`\label{sec:min2}`) of Fomin,
Fraigniaud, and Golovach (`arXiv:2012.14736`), together with the linear upper bound `opt ≤ β * c`
for combinatorial `MaxCompletionPlanTrace` when `β ≥ 1`:

- **Theorem 5 (`\label{thm:min-max-beta}`)**: `maxPlan_underestimation_cost_ge` and
  `maxPlan_underestimation_ratio_le` (ratio at most `1 / β` when `0 < β ≤ 1`),
  `maxPlan_overestimation_opt_le` (`opt ≤ c * β ^ c` when `β ≥ 1` and weights are positive
  integers), and the stronger linear bound `maxPlan_overestimation_opt_le_mul_bias` /
  `maxPlan_overestimation_ratio_le_mul_bias` (`opt ≤ β * c` for all `β ≥ 1`).
- **Corollary 1 (`\label{cor:upper}`)**: `dag_max_overestimation_ratio_le_log` and
  `maxPlan_overestimation_ratio_le_log`, showing
  `opt / c ≤ (1 + Real.log β) * (opt / Real.log opt)` for `β > 1` and `opt > 1`.

## Main declarations

- `MaximizationProblem.contractSingleton`, `exists_maxCompletionPlanTrace`
- `maxPlan_underestimation_cost_ge`, `maxPlan_underestimation_ratio_le`,
  `maxPlan_underestimation_witness`, `maxPlan_overestimation_opt_le`,
  `maxPlan_overestimation_opt_le_mul_bias`, `maxPlan_overestimation_ratio_le_mul_bias`
- `dag_max_overestimation_ratio_le_log`, `maxPlan_overestimation_ratio_le_log`

## Source correspondence

From `Procrastination-arxiv.tex`, Section 3 (`\label{sec:min2}`):

- Theorem 5 (`\label{thm:min-max-beta}`, lines 504–574): `maxPlan_underestimation_cost_ge`,
  `maxPlan_underestimation_ratio_le`, `maxPlan_overestimation_opt_le`.
- Corollary 1 (`\label{cor:upper}`, lines 578–587): `dag_max_overestimation_ratio_le_log`,
  `maxPlan_overestimation_ratio_le_log`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_14736

section MaximizationTraces

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem maxBiasedCost_congr (I₁ I₂ : OptInstance α) (hw : I₁.weight = I₂.weight)
    (β : ℝ) (S : Finset α) : maxBiasedCost I₁ β S = maxBiasedCost I₂ β S := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S I₁.weight hS
    have hmax₂ : ∀ y ∈ S, I₂.weight y ≤ I₂.weight x := by simpa [hw] using hmax
    rw [maxBiasedCost_of_isMax I₁ β hx hmax, maxBiasedCost_of_isMax I₂ β hx hmax₂,
      cost_def, cost_def, hw]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp

/-- Residual downward-closed maximization problem after committing to a feasible singleton
`{x₀}`. -/
def MaximizationProblem.contractSingleton (I : MaximizationProblem α) (x₀ : α)
    (hx₀ : ({x₀} : Finset α) ∈ I.feasible) : MaximizationProblem α where
  ground := I.ground \ {x₀}
  feasible := (I.ground \ {x₀}).powerset.filter fun T ↦ insert x₀ T ∈ I.feasible
  subset_ground := fun _ hT ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  weight := I.weight
  weight_nonneg := fun x hx ↦ I.weight_nonneg x (Finset.mem_sdiff.mp hx).1
  empty_feasible := Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simpa using hx₀⟩
  downward_closed := by
    intro T hT T' hT'T
    rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    exact ⟨hT'T.trans hT.1,
      I.downward_closed _ hT.2 (insert x₀ T') (Finset.insert_subset_insert x₀ hT'T)⟩

private lemma partialSet_zero {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) (j₀ : Fin tr.steps) (hj₀ : (j₀ : ℕ) = 0) :
    tr.partialSet j₀ = ∅ := by
  ext z
  simp [hj₀]

private lemma cand0_mem_feasible {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) (j₀ : Fin tr.steps) (hj₀ : (j₀ : ℕ) = 0) :
    tr.cand j₀ ∈ I.feasible := by
  have h := tr.cand_union_feasible j₀
  change tr.partialSet j₀ ∪ tr.cand j₀ ∈ I.feasible at h
  rwa [partialSet_zero tr j₀ hj₀, Finset.empty_union] at h

private lemma elem0_singleton_feasible {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) (j₀ : Fin tr.steps) (hj₀ : (j₀ : ℕ) = 0) :
    ({tr.elem j₀} : Finset α) ∈ I.feasible :=
  I.downward_closed (tr.cand j₀) (cand0_mem_feasible tr j₀ hj₀) {tr.elem j₀}
    (Finset.singleton_subset_iff.mpr (tr.elem_mem_cand j₀))

private lemma cand0_erase_mem_contractSingleton {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) (j₀ : Fin tr.steps) (hj₀ : (j₀ : ℕ) = 0)
    (hx₀ : ({tr.elem j₀} : Finset α) ∈ I.feasible := elem0_singleton_feasible tr j₀ hj₀) :
    (tr.cand j₀).erase (tr.elem j₀) ∈ (I.contractSingleton (tr.elem j₀) hx₀).feasible := by
  have hS₀ := cand0_mem_feasible tr j₀ hj₀
  dsimp only [MaximizationProblem.contractSingleton]
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rcases Finset.mem_erase.mp hz with ⟨hzne, hzS⟩
    exact Finset.mem_sdiff.mpr ⟨I.subset_ground _ hS₀ hzS, Finset.mem_singleton.not.mpr hzne⟩
  · rwa [Finset.insert_erase (tr.elem_mem_cand j₀)]

private lemma maxBiasedCost_le_cand0 {I : MaximizationProblem α} {β : ℝ}
    (tr : MaxCompletionPlanTrace I β) (j₀ : Fin tr.steps) (hj₀ : (j₀ : ℕ) = 0)
    {S : Finset α} (hS : S ∈ I.feasible) :
    maxBiasedCost I.toOptInstance β S ≤ maxBiasedCost I.toOptInstance β (tr.cand j₀) := by
  have hD0 := partialSet_zero tr j₀ hj₀
  have h := tr.cand_opt j₀ S
    (by
      change S ⊆ I.ground \ tr.partialSet j₀
      rw [hD0, Finset.sdiff_empty]
      exact I.subset_ground S hS)
    (by
      change tr.partialSet j₀ ∪ S ∈ I.feasible
      rw [hD0, Finset.empty_union]
      exact hS)
  change maxBiasedCost (I.toOptInstance.deleteSet (tr.partialSet j₀)) β S ≤
    maxBiasedCost (I.toOptInstance.deleteSet (tr.partialSet j₀)) β (tr.cand j₀) at h
  rwa [hD0, deleteSet_empty] at h

private def maxCompletionPlanTraceTail (I : MaximizationProblem α) {β : ℝ}
    {m : ℕ} (tr : MaxCompletionPlanTrace I β) (hsteps : tr.steps = m + 1) :
    let j₀ : Fin tr.steps := ⟨0, hsteps ▸ Nat.succ_pos m⟩
    let x₀ : α := tr.elem j₀
    MaxCompletionPlanTrace
      (I.contractSingleton x₀ (elem0_singleton_feasible tr j₀ rfl)) β :=
  let j₀ : Fin tr.steps := ⟨0, hsteps ▸ Nat.succ_pos m⟩
  let x₀ : α := tr.elem j₀
  have hx₀ : ({x₀} : Finset α) ∈ I.feasible := elem0_singleton_feasible tr j₀ rfl
  let elem' : Fin m → α := fun i ↦ tr.elem ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
  have hpartial : ∀ k : ℕ,
      tr.partialSet (k + 1) =
        insert x₀ ((Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k).image elem') := by
    intro k
    ext z
    simp only [MaxCompletionPlanTrace.mem_partialSet_iff, Finset.mem_insert, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hi0 : (i : ℕ) = 0
      · left; exact congr_arg tr.elem (Fin.ext hi0)
      · right
        have hilt : (i : ℕ) < m + 1 := hsteps ▸ i.isLt
        refine ⟨⟨(i : ℕ) - 1, by omega⟩, ?_, ?_⟩
        · change (i : ℕ) - 1 < k; omega
        · exact congr_arg tr.elem (Fin.ext (by simp; omega))
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨j₀, Nat.succ_pos k, rfl⟩
      · exact ⟨⟨(r : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ r.isLt⟩, Nat.succ_lt_succ hr, rfl⟩
  { steps := m
    elem := elem'
    cand := fun i ↦ tr.cand ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
    cand_sub_sdiff := by
      intro i z hz
      let idx : Fin tr.steps := ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
      have h1 := tr.cand_sub_sdiff idx hz
      change z ∈ I.ground \ tr.partialSet ((i : ℕ) + 1) at h1
      rw [hpartial i] at h1
      simp only [MaximizationProblem.contractSingleton, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or] at h1 ⊢
      exact ⟨⟨h1.1, h1.2.1⟩, h1.2.2⟩
    cand_union_feasible := by
      intro i
      let idx : Fin tr.steps := ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
      have h1 := tr.cand_union_feasible idx
      change tr.partialSet ((i : ℕ) + 1) ∪ tr.cand idx ∈ I.feasible at h1
      rw [hpartial i, Finset.insert_union] at h1
      have hsub : ((Finset.univ.filter fun r : Fin m ↦ (r : ℕ) < (i : ℕ)).image elem') ∪
          tr.cand idx ⊆ I.ground \ {x₀} := by
        intro z hz
        rcases Finset.mem_union.mp hz with hzD | hzC
        · rcases Finset.mem_image.mp hzD with ⟨r, _, rfl⟩
          refine Finset.mem_sdiff.mpr ⟨I.subset_ground _ tr.solution_mem_feasible
            ((tr.mem_solution_iff _).mpr ⟨_, rfl⟩), Finset.mem_singleton.not.mpr fun heq ↦ ?_⟩
          have hfin := congr_arg Fin.val (tr.elem_injective heq)
          change (r : ℕ) + 1 = 0 at hfin
          omega
        · have h1' := tr.cand_sub_sdiff idx hzC
          change z ∈ I.ground \ tr.partialSet ((i : ℕ) + 1) at h1'
          rw [hpartial i] at h1'
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at h1' ⊢
          exact ⟨h1'.1, h1'.2.1⟩
      dsimp only [MaximizationProblem.contractSingleton]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr hsub, h1⟩
    cand_nonempty := fun i ↦ tr.cand_nonempty ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
    cand_opt := by
      intro i D' T hTsub hTfeas
      let idx : Fin tr.steps := ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
      dsimp only [MaximizationProblem.contractSingleton] at hTfeas
      rw [Finset.mem_filter, Finset.mem_powerset] at hTfeas
      have hTsub' : T ⊆ I.ground \ tr.partialSet ((i : ℕ) + 1) := by
        rw [hpartial i]
        intro z hz
        have hz1 := hTsub hz
        simp only [MaximizationProblem.contractSingleton, Finset.mem_sdiff,
          Finset.mem_singleton, Finset.mem_insert, not_or] at hz1 ⊢
        exact ⟨hz1.1.1, hz1.1.2, hz1.2⟩
      have hTfeas' : tr.partialSet ((i : ℕ) + 1) ∪ T ∈ I.feasible := by
        rw [hpartial i, Finset.insert_union]
        exact hTfeas.2
      have hopt := tr.cand_opt idx T hTsub' hTfeas'
      have heq1 := maxBiasedCost_congr
        (I.toOptInstance.deleteSet (Finset.image tr.elem {i | i < idx}))
        ((I.contractSingleton x₀ hx₀).toOptInstance.deleteSet D') rfl β T
      have heq2 := maxBiasedCost_congr
        (I.toOptInstance.deleteSet (Finset.image tr.elem {i | i < idx}))
        ((I.contractSingleton x₀ hx₀).toOptInstance.deleteSet D') rfl β (tr.cand idx)
      linarith
    elem_mem_cand := fun i ↦ tr.elem_mem_cand ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
    elem_isMax := fun i ↦ tr.elem_isMax ⟨(i : ℕ) + 1, hsteps ▸ Nat.succ_lt_succ i.isLt⟩
    not_maximal_before := by
      intro k hk hmax
      let P' := (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k).image elem'
      rw [isMaximalFeasible_def] at hmax
      dsimp only [MaximizationProblem.contractSingleton] at hmax
      rw [Finset.mem_filter, Finset.mem_powerset] at hmax
      have hmaxI : IsMaximalFeasible I.toOptInstance (tr.partialSet (k + 1)) := by
        rw [isMaximalFeasible_def, hpartial k]
        refine ⟨hmax.1.2, fun z hz hins ↦ ?_⟩
        rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hz
        have hz' : z ∈ (I.ground \ {x₀}) \ P' := by
          simp only [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩
        have hins' : insert z P' ∈ (I.contractSingleton x₀ hx₀).feasible := by
          dsimp only [MaximizationProblem.contractSingleton]
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset (Finset.mem_sdiff.mp hz').1 hmax.1.1, ?_⟩
          rwa [Finset.insert_comm]
        exact hmax.2 z hz' hins'
      exact tr.not_maximal_before (k + 1) (hsteps ▸ Nat.succ_lt_succ hk) hmaxI
    maximal_final := by
      have hsol_eq : insert x₀ (Finset.univ.image elem') = tr.solution := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
          MaxCompletionPlanTrace.mem_solution_iff]
        constructor
        · rintro (rfl | ⟨r, rfl⟩)
          · exact ⟨j₀, rfl⟩
          · exact ⟨_, rfl⟩
        · rintro ⟨i, rfl⟩
          by_cases hi0 : (i : ℕ) = 0
          · left; exact congr_arg tr.elem (Fin.ext hi0)
          · right
            have hilt : (i : ℕ) < m + 1 := hsteps ▸ i.isLt
            refine ⟨⟨(i : ℕ) - 1, by omega⟩, ?_⟩
            exact congr_arg tr.elem (Fin.ext (by simp; omega))
      have hsub : (Finset.univ.image elem') ⊆ I.ground \ {x₀} := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
        refine Finset.mem_sdiff.mpr ⟨I.subset_ground _ tr.solution_mem_feasible
          ((tr.mem_solution_iff _).mpr ⟨_, rfl⟩), Finset.mem_singleton.not.mpr fun heq ↦ ?_⟩
        have hfin := congr_arg Fin.val (tr.elem_injective heq)
        change (r : ℕ) + 1 = 0 at hfin
        omega
      rw [isMaximalFeasible_def]
      dsimp only [MaximizationProblem.contractSingleton]
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨hsub, hsol_eq ▸ tr.solution_mem_feasible⟩, fun z hz hins ↦ ?_⟩
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and] at hz
      have hz_not_sol : z ∈ I.ground \ tr.solution := by
        rw [Finset.mem_sdiff, ← hsol_eq, Finset.mem_insert, not_or]
        exact ⟨hz.1.1, hz.1.2, by simpa using hz.2⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hins
      rw [Finset.insert_comm, hsol_eq] at hins
      exact ((isMaximalFeasible_def _ _).mp tr.maximal_final).2 z hz_not_sol hins.2 }

private lemma cost_split_succ (I : MaximizationProblem α) {β : ℝ} {m : ℕ}
    (tr : MaxCompletionPlanTrace I β) (hsteps : tr.steps = m + 1) :
    cost I.toOptInstance tr.solution =
      I.weight (tr.elem ⟨0, hsteps ▸ Nat.succ_pos m⟩) +
        cost (I.contractSingleton (tr.elem ⟨0, hsteps ▸ Nat.succ_pos m⟩)
            (elem0_singleton_feasible tr ⟨0, hsteps ▸ Nat.succ_pos m⟩ rfl)).toOptInstance
          (maxCompletionPlanTraceTail I tr hsteps).solution := by
  rw [tr.cost_solution, (maxCompletionPlanTraceTail I tr hsteps).cost_solution]
  have hsum : ∑ j : Fin tr.steps, I.weight (tr.elem j) =
      ∑ i : Fin (m + 1), I.weight (tr.elem (finCongr hsteps.symm i)) :=
    (Equiv.sum_comp (finCongr hsteps.symm) (fun j ↦ I.weight (tr.elem j))).symm
  rw [hsum, Fin.sum_univ_succ]
  rfl

private def maxCompletionPlanTraceCons (I : MaximizationProblem α) {β : ℝ}
    {S₀ : Finset α} {x₀ : α}
    (hS₀_mem : S₀ ∈ I.feasible) (hS₀_ne : S₀.Nonempty)
    (hS₀_opt : ∀ T ∈ I.feasible,
      maxBiasedCost I.toOptInstance β T ≤ maxBiasedCost I.toOptInstance β S₀)
    (hx₀_mem : x₀ ∈ S₀) (hx₀_max : ∀ y ∈ S₀, I.weight y ≤ I.weight x₀)
    (hnot_max0 : ¬ IsMaximalFeasible I.toOptInstance ∅)
    (hx₀ : ({x₀} : Finset α) ∈ I.feasible :=
      I.downward_closed S₀ hS₀_mem {x₀} (Finset.singleton_subset_iff.mpr hx₀_mem))
    (tr' : MaxCompletionPlanTrace (I.contractSingleton x₀ hx₀) β) :
    MaxCompletionPlanTrace I β :=
  let m := tr'.steps
  let elem : Fin (m + 1) → α := Fin.cases x₀ tr'.elem
  let cand : Fin (m + 1) → Finset α := Fin.cases S₀ tr'.cand
  have hD_zero :
      ((Finset.univ.filter fun i : Fin (m + 1) ↦ i < (0 : Fin (m + 1))).image elem) = ∅ := by
    ext z
    simp
  have hD_succ : ∀ j : Fin m,
      ((Finset.univ.filter fun i : Fin (m + 1) ↦ i < j.succ).image elem) =
        insert x₀ ((Finset.univ.filter fun i : Fin m ↦ i < j).image tr'.elem) := by
    intro j
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ r => exact Or.inr ⟨r, Fin.succ_lt_succ_iff.mp hi, rfl⟩
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨0, Fin.succ_pos j, rfl⟩
      · exact ⟨r.succ, Fin.succ_lt_succ_iff.mpr hr, rfl⟩
  have hP_succ : ∀ k : ℕ,
      ((Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) < k + 1).image elem) =
        insert x₀ ((Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k).image tr'.elem) := by
    intro k
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ r => exact Or.inr ⟨r, by simpa using Nat.lt_of_succ_lt_succ hi, rfl⟩
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨0, Nat.succ_pos k, rfl⟩
      · exact ⟨r.succ, by simpa using Nat.succ_lt_succ hr, rfl⟩
  have hsol_eq : Finset.univ.image elem = insert x₀ tr'.solution := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      MaxCompletionPlanTrace.mem_solution_iff]
    constructor
    · rintro ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ r => exact Or.inr ⟨r, rfl⟩
    · rintro (rfl | ⟨r, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨r.succ, rfl⟩
  have hsub_tr' : tr'.solution ⊆ I.ground \ {x₀} :=
    (I.contractSingleton x₀ hx₀).subset_ground _ tr'.solution_mem_feasible
  { steps := m + 1
    elem := elem
    cand := cand
    cand_sub_sdiff := by
      intro j
      cases j using Fin.cases with
      | zero =>
        rw [hD_zero, Finset.sdiff_empty]
        exact I.subset_ground S₀ hS₀_mem
      | succ j =>
        rw [hD_succ j]
        intro z hz
        have h1 := tr'.cand_sub_sdiff j hz
        simp only [MaximizationProblem.contractSingleton, Finset.mem_sdiff, Finset.mem_singleton,
          Finset.mem_insert, not_or] at h1 ⊢
        exact ⟨h1.1.1, h1.1.2, h1.2⟩
    cand_union_feasible := by
      intro j
      cases j using Fin.cases with
      | zero =>
        rw [hD_zero, Finset.empty_union]
        exact hS₀_mem
      | succ j =>
        rw [hD_succ j, Finset.insert_union]
        have h1 := tr'.cand_union_feasible j
        dsimp only [MaximizationProblem.contractSingleton] at h1
        exact (Finset.mem_filter.mp h1).2
    cand_nonempty := by
      intro j
      cases j using Fin.cases with
      | zero => exact hS₀_ne
      | succ j => exact tr'.cand_nonempty j
    cand_opt := by
      intro j D T hTsub hTfeas
      cases j using Fin.cases with
      | zero =>
        have hD : D = ∅ := hD_zero
        rw [hD, Finset.empty_union] at hTfeas
        rw [hD, deleteSet_empty]
        exact hS₀_opt T hTfeas
      | succ j =>
        let D' := (Finset.univ.filter fun i : Fin m ↦ i < j).image tr'.elem
        have hD : D = insert x₀ D' := hD_succ j
        have hTsub' : T ⊆ (I.contractSingleton x₀ hx₀).ground \ D' := by
          intro z hz
          have hz1 := hTsub hz
          rw [hD] at hz1
          simp only [MaximizationProblem.contractSingleton, Finset.mem_sdiff,
            Finset.mem_singleton, Finset.mem_insert, not_or] at hz1 ⊢
          exact ⟨⟨hz1.1, hz1.2.1⟩, hz1.2.2⟩
        have hTfeas' : D' ∪ T ∈ (I.contractSingleton x₀ hx₀).feasible := by
          dsimp only [MaximizationProblem.contractSingleton]
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.union_subset (fun z hz ↦ ?_) (hTsub'.trans Finset.sdiff_subset), ?_⟩
          · rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
            exact hsub_tr' ((tr'.mem_solution_iff _).mpr ⟨r, rfl⟩)
          · rw [← Finset.insert_union, ← hD]
            exact hTfeas
        have hopt' := tr'.cand_opt j T hTsub' hTfeas'
        have heq1 := maxBiasedCost_congr (I.toOptInstance.deleteSet D)
          ((I.contractSingleton x₀ hx₀).toOptInstance.deleteSet D') rfl β T
        have heq2 := maxBiasedCost_congr (I.toOptInstance.deleteSet D)
          ((I.contractSingleton x₀ hx₀).toOptInstance.deleteSet D') rfl β (tr'.cand j)
        change maxBiasedCost (I.toOptInstance.deleteSet D) β T ≤
          maxBiasedCost (I.toOptInstance.deleteSet D) β (tr'.cand j)
        linarith
    elem_mem_cand := by
      intro j
      cases j using Fin.cases with
      | zero => exact hx₀_mem
      | succ j => exact tr'.elem_mem_cand j
    elem_isMax := by
      intro j
      cases j using Fin.cases with
      | zero => exact hx₀_max
      | succ j => exact tr'.elem_isMax j
    not_maximal_before := by
      intro k hk hmax
      cases k with
      | zero =>
        have hP0 :
            ((Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) < 0).image elem) = ∅ := by
          ext z
          simp
        rw [hP0] at hmax
        exact hnot_max0 hmax
      | succ k' =>
        let P' := (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < k').image tr'.elem
        rw [hP_succ k', isMaximalFeasible_def] at hmax
        have hP'_sub : P' ⊆ I.ground \ {x₀} := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
          exact hsub_tr' ((tr'.mem_solution_iff _).mpr ⟨r, rfl⟩)
        have hmax' : IsMaximalFeasible (I.contractSingleton x₀ hx₀).toOptInstance P' := by
          rw [isMaximalFeasible_def]
          dsimp only [MaximizationProblem.contractSingleton]
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨⟨hP'_sub, hmax.1⟩, fun z hz hins ↦ ?_⟩
          rw [Finset.mem_filter, Finset.mem_powerset] at hins
          simp only [Finset.mem_sdiff, Finset.mem_singleton] at hz
          have hzI : z ∈ I.ground \ insert x₀ P' := by
            simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
            exact ⟨hz.1.1, hz.1.2, hz.2⟩
          exact hmax.2 z hzI (Finset.insert_comm x₀ z P' ▸ hins.2)
        exact tr'.not_maximal_before k' (Nat.lt_of_succ_lt_succ hk) hmax'
    maximal_final := by
      rw [hsol_eq, isMaximalFeasible_def]
      have hmax' := (isMaximalFeasible_def _ _).mp tr'.maximal_final
      dsimp only [MaximizationProblem.contractSingleton] at hmax'
      rw [Finset.mem_filter, Finset.mem_powerset] at hmax'
      refine ⟨hmax'.1.2, fun z hz hins ↦ ?_⟩
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hz
      have hz' : z ∈ (I.ground \ {x₀}) \ tr'.solution := by
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩
      have hins' : insert z tr'.solution ∈ (I.contractSingleton x₀ hx₀).feasible := by
        dsimp only [MaximizationProblem.contractSingleton]
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset (Finset.mem_sdiff.mp hz').1 hmax'.1.1, ?_⟩
        rwa [Finset.insert_comm]
      exact hmax'.2 z hz' hins' }

/-- Every downward-closed maximization problem `I` admits a `MaxCompletionPlanTrace` for every
bias parameter `β : ℝ`. -/
theorem exists_maxCompletionPlanTrace (I : MaximizationProblem α) (β : ℝ) :
    Nonempty (MaxCompletionPlanTrace I β) := by
  induction hn : I.ground.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    by_cases hmax0 : IsMaximalFeasible I.toOptInstance ∅
    · refine ⟨{
        steps := 0
        elem := Fin.elim0
        cand := Fin.elim0
        cand_sub_sdiff := fun j ↦ j.elim0
        cand_union_feasible := fun j ↦ j.elim0
        cand_nonempty := fun j ↦ j.elim0
        cand_opt := fun j ↦ j.elim0
        elem_mem_cand := fun j ↦ j.elim0
        elem_isMax := fun j ↦ j.elim0
        not_maximal_before := fun _ hk ↦ (Nat.not_lt_zero _ hk).elim
        maximal_final := by simpa using hmax0 }⟩
    · have hex_sing : ∃ x ∈ I.ground, ({x} : Finset α) ∈ I.feasible := by
        by_contra hnone
        push Not at hnone
        apply hmax0
        rw [isMaximalFeasible_def]
        refine ⟨I.empty_feasible, fun x hx ↦ ?_⟩
        rw [Finset.sdiff_empty] at hx
        simpa using hnone x hx
      obtain ⟨x₁, hx₁_g, hx₁_feas⟩ := hex_sing
      let Fne := I.feasible.filter Finset.Nonempty
      have hFne : Fne.Nonempty :=
        ⟨{x₁}, Finset.mem_filter.mpr ⟨hx₁_feas, Finset.singleton_nonempty x₁⟩⟩
      obtain ⟨S₀, hS₀_Fne, hS₀_max⟩ :=
        Finset.exists_max_image Fne (maxBiasedCost I.toOptInstance β) hFne
      rcases Finset.mem_filter.mp hS₀_Fne with ⟨hS₀_mem, hS₀_ne⟩
      have hS₀_opt : ∀ T ∈ I.feasible,
          maxBiasedCost I.toOptInstance β T ≤ maxBiasedCost I.toOptInstance β S₀ := by
        intro T hT
        by_cases hTne : T.Nonempty
        · exact hS₀_max T (Finset.mem_filter.mpr ⟨hT, hTne⟩)
        · rw [Finset.not_nonempty_iff_eq_empty] at hTne
          subst hTne
          have hx₁_le : maxBiasedCost I.toOptInstance β {x₁} ≤
              maxBiasedCost I.toOptInstance β S₀ :=
            hS₀_max {x₁} (Finset.mem_filter.mpr ⟨hx₁_feas, Finset.singleton_nonempty x₁⟩)
          rw [maxBiasedCost_empty]
          calc
            (0 : ℝ) ≤ I.weight x₁ := I.weight_nonneg x₁ hx₁_g
            _ = maxBiasedCost I.toOptInstance β {x₁} := (maxBiasedCost_singleton _ _ _).symm
            _ ≤ maxBiasedCost I.toOptInstance β S₀ := hx₁_le
      obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := Finset.exists_max_image S₀ I.weight hS₀_ne
      have hx₀_feas : ({x₀} : Finset α) ∈ I.feasible :=
        I.downward_closed S₀ hS₀_mem {x₀} (Finset.singleton_subset_iff.mpr hx₀_mem)
      have hx₀_g : x₀ ∈ I.ground := I.subset_ground S₀ hS₀_mem hx₀_mem
      have hcard : (I.contractSingleton x₀ hx₀_feas).ground.card < n := by
        rw [← hn]
        change (I.ground \ {x₀}).card < I.ground.card
        rw [Finset.sdiff_singleton_eq_erase]
        exact Finset.card_erase_lt_of_mem hx₀_g
      obtain ⟨tr'⟩ := ih _ hcard (I.contractSingleton x₀ hx₀_feas) rfl
      exact ⟨maxCompletionPlanTraceCons I hS₀_mem hS₀_ne hS₀_opt hx₀_mem hx₀_max hmax0 hx₀_feas tr'⟩

end MaximizationTraces

section Theorem5AndCorollary1

variable {α : Type*} [DecidableEq α]

private theorem optMax_eq_zero_of_isMaximalFeasible_empty (I : MaximizationProblem α)
    (hmax : IsMaximalFeasible I.toOptInstance ∅) : optMax I.toOptInstance = 0 := by
  obtain ⟨S_opt, hS_opt, hopt_eq⟩ := exists_optMax I.toOptInstance ⟨∅, I.empty_feasible⟩
  have hS_empty : S_opt = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hx_sing : ({x} : Finset α) ∈ I.feasible :=
      I.downward_closed S_opt hS_opt {x} (Finset.singleton_subset_iff.mpr hx)
    have hx_ground : x ∈ I.ground \ ∅ := by
      rw [Finset.sdiff_empty]
      exact I.subset_ground S_opt hS_opt hx
    exact ((isMaximalFeasible_def _ _).mp hmax).2 x hx_ground (by simpa using hx_sing)
  rw [← hopt_eq, hS_empty, cost_empty]

/-- **Theorem 5(i)** (`\label{thm:min-max-beta}`, cost form): on any downward-closed maximization
problem `I`, a present-biased agent with `β ≤ 1` constructs a maximal feasible solution `S` of
cost at least `β * opt(I)`. -/
theorem maxPlan_underestimation_cost_ge {n : ℕ} (I : MaximizationProblem α) {β : ℝ}
    (hβ1 : β ≤ 1) (tr : MaxCompletionPlanTrace I β) (hsteps : tr.steps = n) :
    β * optMax I.toOptInstance ≤ cost I.toOptInstance tr.solution := by
  induction n generalizing I with
  | zero =>
    have hsol : tr.solution = ∅ := by ext z; simp [hsteps]
    have hmax0 : IsMaximalFeasible I.toOptInstance ∅ := hsol ▸ tr.maximal_final
    rw [hsol, cost_empty, optMax_eq_zero_of_isMaximalFeasible_empty I hmax0, mul_zero]
  | succ m ih =>
    let j₀ : Fin tr.steps := ⟨0, hsteps ▸ Nat.succ_pos m⟩
    let x₀ : α := tr.elem j₀
    let S₀ : Finset α := tr.cand j₀
    have hS₀_mem := cand0_mem_feasible tr j₀ rfl
    have hx₀ := elem0_singleton_feasible tr j₀ rfl
    let trTail := maxCompletionPlanTraceTail I tr hsteps
    have hopt_tail :
        cost I.toOptInstance (S₀.erase x₀) ≤ optMax (I.contractSingleton x₀ hx₀).toOptInstance :=
      cost_le_optMax _ (cand0_erase_mem_contractSingleton tr j₀ rfl hx₀)
    have hih :
        β * optMax (I.contractSingleton x₀ hx₀).toOptInstance ≤
          cost (I.contractSingleton x₀ hx₀).toOptInstance trTail.solution :=
      ih (I.contractSingleton x₀ hx₀) trTail rfl
    have hcost_split := cost_split_succ I tr hsteps
    obtain ⟨S_opt, hS_opt, hopt_eq⟩ := exists_optMax I.toOptInstance ⟨∅, I.empty_feasible⟩
    have hS₀_opt := maxBiasedCost_le_cand0 tr j₀ rfl hS_opt
    have hbias_opt : β * cost I.toOptInstance S_opt ≤ maxBiasedCost I.toOptInstance β S_opt :=
      mul_cost_le_maxBiasedCost_of_le_one I.toOptInstance hβ1 (I.subset_ground S_opt hS_opt)
    have hbias_S₀ : maxBiasedCost I.toOptInstance β S₀ =
        I.weight x₀ + β * cost I.toOptInstance (S₀.erase x₀) :=
      maxBiasedCost_of_isMax I.toOptInstance β (tr.elem_mem_cand j₀) (tr.elem_isMax j₀)
    have hx₀_nonneg : 0 ≤ I.weight x₀ :=
      I.weight_nonneg x₀ (I.subset_ground S₀ hS₀_mem (tr.elem_mem_cand j₀))
    have hmul_tail : β * cost I.toOptInstance (S₀.erase x₀) ≤
        cost (I.contractSingleton x₀ hx₀).toOptInstance trTail.solution := by
      by_cases hβ0 : 0 ≤ β
      · exact (mul_le_mul_of_nonneg_left hopt_tail hβ0).trans hih
      · push Not at hβ0
        have hcost_er_nonneg : 0 ≤ cost I.toOptInstance (S₀.erase x₀) :=
          cost_nonneg I.toOptInstance
            ((Finset.erase_subset _ S₀).trans (I.subset_ground S₀ hS₀_mem))
        have hcost_tail_nonneg :
            0 ≤ cost (I.contractSingleton x₀ hx₀).toOptInstance trTail.solution :=
          cost_nonneg _
            ((I.contractSingleton x₀ hx₀).subset_ground _ trTail.solution_mem_feasible)
        nlinarith
    calc
      β * optMax I.toOptInstance = β * cost I.toOptInstance S_opt := by rw [hopt_eq]
      _ ≤ maxBiasedCost I.toOptInstance β S_opt := hbias_opt
      _ ≤ maxBiasedCost I.toOptInstance β S₀ := hS₀_opt
      _ = I.weight x₀ + β * cost I.toOptInstance (S₀.erase x₀) := hbias_S₀
      _ ≤ I.weight x₀ + cost (I.contractSingleton x₀ hx₀).toOptInstance trTail.solution := by
        nlinarith
      _ = cost I.toOptInstance tr.solution := hcost_split.symm

/-- **Theorem 5(i)** (`\label{thm:min-max-beta}`, ratio form): for `0 < β ≤ 1` and
`0 < cost(S)`, the cost ratio satisfies `opt(I) / cost(S) ≤ 1 / β`. -/
theorem maxPlan_underestimation_ratio_le (I : MaximizationProblem α) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (tr : MaxCompletionPlanTrace I β)
    (hc : 0 < cost I.toOptInstance tr.solution) :
    optMax I.toOptInstance / cost I.toOptInstance tr.solution ≤ 1 / β := by
  rw [div_le_div_iff₀ hc hβ0, one_mul]
  linarith [maxPlan_underestimation_cost_ge I hβ1 tr rfl]

/-- **Theorem 5(ii)** (`\label{thm:min-max-beta}`): on any downward-closed maximization problem
`I` with positive integer weights `w_nat`, for `β ≥ 1`, `opt(I) ≤ c * β ^ c` where `c` is the
total weight of the solution returned by a present-biased agent. -/
theorem maxPlan_overestimation_opt_le {n : ℕ} (I : MaximizationProblem α) (w_nat : α → ℕ)
    (hw : ∀ x ∈ I.ground, 1 ≤ w_nat x ∧ I.weight x = (w_nat x : ℝ))
    {β : ℝ} (hβ : 1 ≤ β) (tr : MaxCompletionPlanTrace I β) (hsteps : tr.steps = n) :
    optMax I.toOptInstance ≤
      cost I.toOptInstance tr.solution * β ^ (∑ j : Fin tr.steps, w_nat (tr.elem j)) := by
  induction n generalizing I with
  | zero =>
    have hsol : tr.solution = ∅ := by ext z; simp [hsteps]
    have hmax0 : IsMaximalFeasible I.toOptInstance ∅ := hsol ▸ tr.maximal_final
    rw [hsol, cost_empty, optMax_eq_zero_of_isMaximalFeasible_empty I hmax0, zero_mul]
  | succ m ih =>
    let j₀ : Fin tr.steps := ⟨0, hsteps ▸ Nat.succ_pos m⟩
    let x₀ : α := tr.elem j₀
    let S₀ : Finset α := tr.cand j₀
    have hS₀_mem := cand0_mem_feasible tr j₀ rfl
    have hx₀_ground : x₀ ∈ I.ground :=
      I.subset_ground S₀ hS₀_mem (tr.elem_mem_cand j₀)
    have hx₀ := elem0_singleton_feasible tr j₀ rfl
    let trTail := maxCompletionPlanTraceTail I tr hsteps
    have hopt_tail :
        cost I.toOptInstance (S₀.erase x₀) ≤ optMax (I.contractSingleton x₀ hx₀).toOptInstance :=
      cost_le_optMax _ (cand0_erase_mem_contractSingleton tr j₀ rfl hx₀)
    have hih := ih (I.contractSingleton x₀ hx₀)
      (fun z hz ↦ hw z (Finset.mem_sdiff.mp hz).1) trTail rfl
    let cTail : ℕ := ∑ i : Fin trTail.steps, w_nat (trTail.elem i)
    have hcost_tail_nat :
        cost (I.contractSingleton x₀ hx₀).toOptInstance trTail.solution = (cTail : ℝ) := by
      rw [trTail.cost_solution]
      simp only [cTail, MaximizationProblem.contractSingleton, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_ground : trTail.elem i ∈ I.ground :=
        (Finset.mem_sdiff.mp ((I.contractSingleton x₀ hx₀).subset_ground _
          trTail.solution_mem_feasible ((trTail.mem_solution_iff _).mpr ⟨i, rfl⟩))).1
      exact (hw (trTail.elem i) hi_ground).2
    have hsum_nat : ∑ j : Fin tr.steps, w_nat (tr.elem j) = w_nat x₀ + cTail := by
      have hsum : ∑ j : Fin tr.steps, w_nat (tr.elem j) =
          ∑ i : Fin (m + 1), w_nat (tr.elem (finCongr hsteps.symm i)) :=
        (Equiv.sum_comp (finCongr hsteps.symm) (fun j ↦ w_nat (tr.elem j))).symm
      rw [hsum, Fin.sum_univ_succ]
      rfl
    have hcost_split : cost I.toOptInstance tr.solution = (w_nat x₀ : ℝ) + (cTail : ℝ) := by
      rw [cost_split_succ I tr hsteps, (hw x₀ hx₀_ground).2, hcost_tail_nat]
    obtain ⟨S_opt, hS_opt, hopt_eq⟩ := exists_optMax I.toOptInstance ⟨∅, I.empty_feasible⟩
    have hS₀_opt := maxBiasedCost_le_cand0 tr j₀ rfl hS_opt
    have hbias_opt : cost I.toOptInstance S_opt ≤ maxBiasedCost I.toOptInstance β S_opt :=
      cost_le_maxBiasedCost_of_one_le I.toOptInstance hβ (I.subset_ground S_opt hS_opt)
    have hbias_S₀ : maxBiasedCost I.toOptInstance β S₀ =
        I.weight x₀ + β * cost I.toOptInstance (S₀.erase x₀) :=
      maxBiasedCost_of_isMax I.toOptInstance β (tr.elem_mem_cand j₀) (tr.elem_isMax j₀)
    have hβ0 : 0 ≤ β := by linarith
    obtain ⟨hw₀_pos, hw₀_eq⟩ := hw x₀ hx₀_ground
    have hpow1 : 1 ≤ β ^ (cTail + 1) := one_le_pow₀ hβ
    have hpow_mono : β ^ (cTail + 1) ≤ β ^ (w_nat x₀ + cTail) :=
      pow_le_pow_right₀ hβ (by omega)
    have hw₀_nonneg : 0 ≤ (w_nat x₀ : ℝ) := Nat.cast_nonneg _
    have hcTail_nonneg : 0 ≤ (cTail : ℝ) := Nat.cast_nonneg _
    have hpow_succ : β * ((cTail : ℝ) * β ^ cTail) = (cTail : ℝ) * β ^ (cTail + 1) := by
      rw [pow_succ']
      ring
    have hstep1 : optMax I.toOptInstance ≤ (w_nat x₀ : ℝ) + (cTail : ℝ) * β ^ (cTail + 1) := by
      rw [← hpow_succ]
      have h1 : cost I.toOptInstance (S₀.erase x₀) ≤ (cTail : ℝ) * β ^ cTail := by
        have hih' :
            optMax (I.contractSingleton x₀ hx₀).toOptInstance ≤ (cTail : ℝ) * β ^ cTail := by
          simpa [cTail, hcost_tail_nat] using hih
        exact hopt_tail.trans hih'
      nlinarith
    have hstep2 :
        (w_nat x₀ : ℝ) + (cTail : ℝ) * β ^ (cTail + 1) ≤
          ((w_nat x₀ : ℝ) + (cTail : ℝ)) * β ^ (cTail + 1) := by
      nlinarith
    have hstep3 :
        ((w_nat x₀ : ℝ) + (cTail : ℝ)) * β ^ (cTail + 1) ≤
          ((w_nat x₀ : ℝ) + (cTail : ℝ)) * β ^ (w_nat x₀ + cTail) :=
      mul_le_mul_of_nonneg_left hpow_mono (by linarith)
    rw [hcost_split, hsum_nat]
    linarith

/-- **Corollary 1** (`\label{cor:upper}`, algebraic form): if `1 < β`, `1 ≤ c`, `1 < opt`, and
`opt ≤ c * β ^ c`, then `opt / c ≤ (1 + Real.log β) * (opt / Real.log opt)`. -/
private theorem overestimation_ratio_le_log {β c opt : ℝ}
    (hβ : 1 < β) (hc : 1 ≤ c) (hopt : 1 < opt) (hle : opt ≤ c * β ^ c) :
    opt / c ≤ (1 + Real.log β) * (opt / Real.log opt) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hopt0 : 0 < opt := lt_trans zero_lt_one hopt
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hlog_opt_pos : 0 < Real.log opt := Real.log_pos hopt
  have hlog_le : Real.log opt ≤ (1 + Real.log β) * c := by
    calc
      Real.log opt ≤ Real.log (c * β ^ c) := Real.log_le_log hopt0 hle
      _ = Real.log c + Real.log (β ^ c) :=
        Real.log_mul (ne_of_gt hc0) (ne_of_gt (Real.rpow_pos_of_pos hβ0 c))
      _ = Real.log c + c * Real.log β := by rw [Real.log_rpow hβ0]
      _ ≤ c + c * Real.log β := by linarith [Real.log_le_sub_one_of_pos hc0]
      _ = (1 + Real.log β) * c := by ring
  rw [div_le_iff₀ hc0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hlog_opt_pos]
  nlinarith

/-- **Corollary 1 on DAGs** (`\label{cor:upper}`): in a weighted DAG with positive integer edge
weights, `β > 1`, and `1 < dagMaxCost G s`, the cost ratio is at most
`(1 + Real.log β) * (dagMaxCost G s / Real.log (dagMaxCost G s))`. -/
theorem dag_max_overestimation_ratio_le_log {V : Type*} [Fintype V] (G : WeightedDAG V)
    (w_nat : V → V → ℕ)
    (hw : ∀ u v, G.digraph.Adj u v → 1 ≤ w_nat u v ∧ G.weight u v = (w_nat u v : ℝ))
    {β : ℝ} (hβ : 1 < β) (pol : DAGBiasedMaxPolicy G β) {s : V} (hs : G.ReachesSink s)
    (hopt : 1 < dagMaxCost G s) :
    dagMaxCost G s / dagBiasedPathCost G pol.next s ≤
      (1 + Real.log β) * (dagMaxCost G s / Real.log (dagMaxCost G s)) := by
  have hsink : s ≠ G.sink := by
    rintro rfl
    rw [dagMaxCost_sink] at hopt
    linarith
  have hc_nat_pos : 1 ≤ dagBiasedNatPathCost G w_nat pol.next s :=
    one_le_dagBiasedNatPathCost G w_nat (fun u v h ↦ (hw u v h).1) pol hs hsink
  have hc_eq : dagBiasedPathCost G pol.next s =
      ((dagBiasedNatPathCost G w_nat pol.next s : ℕ) : ℝ) :=
    dagBiasedPathCost_of_natWeights G w_nat (fun u v h ↦ (hw u v h).2) pol.next s
  have hc_ge1 : 1 ≤ dagBiasedPathCost G pol.next s := by
    rw [hc_eq]
    exact_mod_cast hc_nat_pos
  have hle : dagMaxCost G s ≤
      dagBiasedPathCost G pol.next s * β ^ (dagBiasedPathCost G pol.next s) := by
    calc
      dagMaxCost G s ≤
          dagBiasedPathCost G pol.next s * β ^ (dagBiasedNatPathCost G w_nat pol.next s) :=
        dagMaxCost_le_mul_pow G w_nat hw (le_of_lt hβ) pol hs
      _ = dagBiasedPathCost G pol.next s * β ^ (dagBiasedPathCost G pol.next s) := by
        rw [hc_eq, Real.rpow_natCast]
  exact overestimation_ratio_le_log hβ hc_ge1 hopt hle

/-- **Corollary 1** (`\label{cor:upper}`): on any downward-closed maximization problem `I` with
positive integer weights, `β > 1`, and `1 < opt(I)`, the cost ratio satisfies
`opt(I) / cost(S) ≤ (1 + Real.log β) * (opt(I) / Real.log (opt(I)))`. -/
theorem maxPlan_overestimation_ratio_le_log (I : MaximizationProblem α) (w_nat : α → ℕ)
    (hw : ∀ x ∈ I.ground, 1 ≤ w_nat x ∧ I.weight x = (w_nat x : ℝ))
    {β : ℝ} (hβ : 1 < β) (tr : MaxCompletionPlanTrace I β)
    (hopt : 1 < optMax I.toOptInstance) :
    optMax I.toOptInstance / cost I.toOptInstance tr.solution ≤
      (1 + Real.log β) * (optMax I.toOptInstance / Real.log (optMax I.toOptInstance)) := by
  have hsteps_ne : tr.steps ≠ 0 := by
    intro h0
    have hsol : tr.solution = ∅ := by ext z; simp [h0]
    have hmax0 : IsMaximalFeasible I.toOptInstance ∅ := hsol ▸ tr.maximal_final
    rw [optMax_eq_zero_of_isMaximalFeasible_empty I hmax0] at hopt
    linarith
  let cNat : ℕ := ∑ j : Fin tr.steps, w_nat (tr.elem j)
  have hc_eq : cost I.toOptInstance tr.solution = (cNat : ℝ) := by
    rw [tr.cost_solution]
    simp only [cNat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_ground : tr.elem j ∈ I.ground :=
      I.subset_ground _ tr.solution_mem_feasible ((tr.mem_solution_iff _).mpr ⟨j, rfl⟩)
    exact (hw (tr.elem j) hj_ground).2
  have hcNat_ge1 : 1 ≤ cNat := by
    have hpos : 0 < tr.steps := Nat.pos_of_ne_zero hsteps_ne
    let j₀ : Fin tr.steps := ⟨0, hpos⟩
    have hj₀_ground : tr.elem j₀ ∈ I.ground :=
      I.subset_ground _ tr.solution_mem_feasible ((tr.mem_solution_iff _).mpr ⟨j₀, rfl⟩)
    have h1 : w_nat (tr.elem j₀) ≤ cNat :=
      Finset.single_le_sum (f := fun j : Fin tr.steps ↦ w_nat (tr.elem j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
    exact (hw (tr.elem j₀) hj₀_ground).1.trans h1
  have hc_ge1 : 1 ≤ cost I.toOptInstance tr.solution := by
    rw [hc_eq]
    exact_mod_cast hcNat_ge1
  have hle : optMax I.toOptInstance ≤
      cost I.toOptInstance tr.solution * β ^ (cost I.toOptInstance tr.solution) := by
    calc
      optMax I.toOptInstance ≤
          cost I.toOptInstance tr.solution * β ^ cNat :=
        maxPlan_overestimation_opt_le I w_nat hw (le_of_lt hβ) tr rfl
      _ = cost I.toOptInstance tr.solution * β ^ (cost I.toOptInstance tr.solution) := by
        rw [hc_eq, Real.rpow_natCast]
  exact overestimation_ratio_le_log hβ hc_ge1 hopt hle

private lemma maxCompletionPlanTrace_cand0_le {n : ℕ} (I : MaximizationProblem α) {β : ℝ}
    (hβ : 1 ≤ β) (tr : MaxCompletionPlanTrace I β) (hsteps : tr.steps = n) (hpos : 0 < n) :
    maxBiasedCost I.toOptInstance β (tr.cand ⟨0, hsteps ▸ hpos⟩) ≤
      β * cost I.toOptInstance tr.solution := by
  induction n generalizing I with
  | zero => exact absurd hpos (Nat.not_lt_zero 0)
  | succ m ih =>
    let j₀ : Fin tr.steps := ⟨0, hsteps ▸ Nat.succ_pos m⟩
    let x₀ : α := tr.elem j₀
    let S₀ : Finset α := tr.cand j₀
    have hS₀_mem := cand0_mem_feasible tr j₀ rfl
    have hbias_S₀ : maxBiasedCost I.toOptInstance β S₀ =
        I.weight x₀ + β * cost I.toOptInstance (S₀.erase x₀) :=
      maxBiasedCost_of_isMax I.toOptInstance β (tr.elem_mem_cand j₀) (tr.elem_isMax j₀)
    have hx₀_nonneg : 0 ≤ I.weight x₀ :=
      I.weight_nonneg x₀ (I.subset_ground S₀ hS₀_mem (tr.elem_mem_cand j₀))
    cases m with
    | zero =>
      have hsol_sing : tr.solution = {x₀} := by
        ext z
        simp only [MaxCompletionPlanTrace.mem_solution_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨j, rfl⟩
          have hj0 : j = j₀ := Fin.ext (by have := j.isLt; omega)
          rw [hj0]
        · rintro rfl
          exact ⟨j₀, rfl⟩
      have herase_empty : S₀.erase x₀ = ∅ := by
        by_contra hne
        obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        rcases Finset.mem_erase.mp hz with ⟨hzne, hzS⟩
        have hz_ground : z ∈ I.ground \ tr.solution := by
          rw [hsol_sing, Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨I.subset_ground S₀ hS₀_mem hzS, hzne⟩
        have hins_sub : insert z tr.solution ⊆ S₀ := by
          intro u hu
          rw [hsol_sing, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hzS
          · exact tr.elem_mem_cand j₀
        have hins_feas : insert z tr.solution ∈ I.feasible :=
          I.downward_closed S₀ hS₀_mem _ hins_sub
        exact ((isMaximalFeasible_def _ _).mp tr.maximal_final).2 z hz_ground hins_feas
      change maxBiasedCost I.toOptInstance β S₀ ≤ β * cost I.toOptInstance tr.solution
      rw [hbias_S₀, herase_empty, cost_empty, mul_zero, add_zero, hsol_sing, cost_singleton]
      exact le_mul_of_one_le_left hx₀_nonneg hβ
    | succ k =>
      have hx₀ := elem0_singleton_feasible tr j₀ rfl
      let I' := I.contractSingleton x₀ hx₀
      let trTail := maxCompletionPlanTraceTail I tr hsteps
      have hcost_split := cost_split_succ I tr hsteps
      let T₀ : Finset α := S₀.erase x₀
      by_cases hT₀_ne : T₀.Nonempty
      · let j₁ : Fin trTail.steps := ⟨0, Nat.succ_pos k⟩
        have hih := ih I' trTail rfl (Nat.succ_pos k)
        have hT₀_mem : T₀ ∈ I'.feasible := cand0_erase_mem_contractSingleton tr j₀ rfl hx₀
        have hT₀_le_S₁ : maxBiasedCost I.toOptInstance β T₀ ≤
            maxBiasedCost I'.toOptInstance β (trTail.cand j₁) := by
          have hopt1 := maxBiasedCost_le_cand0 trTail j₁ rfl hT₀_mem
          have hcongr := maxBiasedCost_congr I.toOptInstance I'.toOptInstance rfl β T₀
          linarith
        obtain ⟨z, hz_mem, hz_max⟩ := T₀.exists_max_image I.weight hT₀_ne
        have hbias_T₀ := maxBiasedCost_of_isMax I.toOptInstance β hz_mem hz_max
        have hcost_T₀ := cost_erase_add I.toOptInstance hz_mem
        have hz_le_x₀ : I.weight z ≤ I.weight x₀ :=
          tr.elem_isMax j₀ z (Finset.mem_of_mem_erase hz_mem)
        change maxBiasedCost I.toOptInstance β S₀ ≤ β * cost I.toOptInstance tr.solution
        rw [hbias_S₀, hcost_split, ← hcost_T₀]
        nlinarith [hih, hT₀_le_S₁, hbias_T₀]
      · rw [Finset.not_nonempty_iff_eq_empty] at hT₀_ne
        have hT₀_eq : S₀.erase x₀ = ∅ := hT₀_ne
        have htail_nonneg : 0 ≤ cost I'.toOptInstance trTail.solution :=
          cost_nonneg I'.toOptInstance (I'.subset_ground _ trTail.solution_mem_feasible)
        change maxBiasedCost I.toOptInstance β S₀ ≤ β * cost I.toOptInstance tr.solution
        rw [hbias_S₀, hT₀_eq, cost_empty, mul_zero, add_zero, hcost_split]
        nlinarith

/-- Linear upper bound for combinatorial maximization traces (`β ≥ 1`): on any downward-closed
maximization problem `I`, a present-biased agent with `β ≥ 1` constructs a maximal feasible
solution `S` satisfying `opt(I) ≤ β * cost(S)`. -/
theorem maxPlan_overestimation_opt_le_mul_bias (I : MaximizationProblem α) {β : ℝ}
    (hβ : 1 ≤ β) (tr : MaxCompletionPlanTrace I β) :
    optMax I.toOptInstance ≤ β * cost I.toOptInstance tr.solution := by
  by_cases h0 : tr.steps = 0
  · have hsol : tr.solution = ∅ := by ext z; simp [h0]
    have hmax0 : IsMaximalFeasible I.toOptInstance ∅ := hsol ▸ tr.maximal_final
    rw [hsol, cost_empty, optMax_eq_zero_of_isMaximalFeasible_empty I hmax0, mul_zero]
  · have hpos : 0 < tr.steps := Nat.pos_of_ne_zero h0
    let j₀ : Fin tr.steps := ⟨0, hpos⟩
    obtain ⟨S_opt, hS_opt, hopt_eq⟩ := exists_optMax I.toOptInstance ⟨∅, I.empty_feasible⟩
    have hbias_opt : cost I.toOptInstance S_opt ≤ maxBiasedCost I.toOptInstance β S_opt :=
      cost_le_maxBiasedCost_of_one_le I.toOptInstance hβ (I.subset_ground S_opt hS_opt)
    have hS₀_opt := maxBiasedCost_le_cand0 tr j₀ rfl hS_opt
    have hcand0_le := maxCompletionPlanTrace_cand0_le I hβ tr rfl hpos
    linarith [hopt_eq, hbias_opt, hS₀_opt, hcand0_le]

/-- Ratio form of the linear upper bound for combinatorial maximization traces: when `β ≥ 1` and
`0 < cost(S)`, `opt(I) / cost(S) ≤ β`. -/
theorem maxPlan_overestimation_ratio_le_mul_bias (I : MaximizationProblem α) {β : ℝ}
    (hβ : 1 ≤ β) (tr : MaxCompletionPlanTrace I β)
    (hc : 0 < cost I.toOptInstance tr.solution) :
    optMax I.toOptInstance / cost I.toOptInstance tr.solution ≤ β := by
  rw [div_le_iff₀ hc]
  exact maxPlan_overestimation_opt_le_mul_bias I hβ tr

end Theorem5AndCorollary1

/-- Concrete non-degenerate joint-hypothesis witness for `maxPlan_underestimation_ratio_le` at
`β = 1 / 2` on a two-element maximization instance with distinct positive weights. -/
theorem maxPlan_underestimation_witness :
    ∃ (I : MaximizationProblem (Fin 2)) (tr : MaxCompletionPlanTrace I (1 / 2)),
      0 < optMax I.toOptInstance ∧
      0 < cost I.toOptInstance tr.solution ∧
      1 ≤ tr.steps ∧
      optMax I.toOptInstance / cost I.toOptInstance tr.solution ≤ 1 / (1 / 2 : ℝ) := by
  let I : MaximizationProblem (Fin 2) :=
    { ground := Finset.univ
      feasible := Finset.univ.powerset
      subset_ground := fun _ _ ↦ Finset.subset_univ _
      weight := fun i ↦ if i = 0 then 2 else 1
      weight_nonneg := by
        intro i _
        split_ifs <;> norm_num
      empty_feasible := Finset.empty_mem_powerset _
      downward_closed := fun _ _ _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _) }
  obtain ⟨tr⟩ := exists_maxCompletionPlanTrace I (1 / 2)
  have hsol : tr.solution = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx
    have hmem : x ∈ I.ground \ tr.solution :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    have hins : insert x tr.solution ∈ I.feasible :=
      Finset.mem_powerset.mpr (Finset.subset_univ _)
    exact ((isMaximalFeasible_def _ _).mp tr.maximal_final).2 x hmem hins
  have hcost : cost I.toOptInstance tr.solution = 3 := by
    rw [hsol, cost_def, Fin.sum_univ_two]
    change (if (0 : Fin 2) = 0 then (2 : ℝ) else 1) +
      (if (1 : Fin 2) = 0 then (2 : ℝ) else 1) = 3
    norm_num
  have hcost_pos : 0 < cost I.toOptInstance tr.solution := by linarith
  have hopt_pos : 0 < optMax I.toOptInstance := by
    have hle : cost I.toOptInstance tr.solution ≤ optMax I.toOptInstance :=
      cost_le_optMax I.toOptInstance tr.solution_mem_feasible
    linarith
  have hsteps : 1 ≤ tr.steps := by
    have hcard : tr.steps = 2 := by
      rw [← tr.card_solution, hsol]
      decide
    omega
  exact ⟨I, tr, hopt_pos, hcost_pos, hsteps,
    maxPlan_underestimation_ratio_le I (by norm_num) (by norm_num) tr hcost_pos⟩

end Papers.arxiv_2012_14736
