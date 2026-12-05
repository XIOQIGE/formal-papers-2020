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

public import Papers.arxiv_2012_14736.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Procrastination under Minimization Problems: Worst-Case and Consistency Bounds

This module formalizes Lemma 1, Theorem 1, and Theorem 3 from Section 2 (`\label{sec:min1}`) of
Fomin, Fraigniaud, and Golovach (`arXiv:2012.14736`); see `StaircaseMinor.lean` for
`I_{SC}^{(n)}` and Theorem 2 (`\label{theo:minor}`).

- **Lemma 1 (`\label{lem:biased}`)**: `biased_step_weight_le` (`w(x*) ≤ α * opt(I)`) and
  `biased_step_cost_le` (`c(S*) ≤ (α / β) * opt(I)`), together with their minimal-solution variants
  `biased_step_weight_le_of_minimal` and `biased_step_cost_le_of_minimal`, for any `α`-approximate
  `c_β`-minimal feasible solution `S*` and minimum-weight element `x* ∈ S*` when `0 < β < 1` and
  `α ≥ 1`.
- **Theorem 1 (`\label{theo:linearbound}`)**: `minPlan_cost_le_mul_steps` and
  `minPlan_cost_ratio_le_mul_steps`, bounding the `α`-approximative cost ratio `ϱ_α` by `α * k`
  for inconsistent planning (`consistent = false`) where `k` is the number of planning steps.
- **Theorem 3 (`\label{theo:consistent-is-almost-opt}`)**: `consistent_minPlan_cost_le` and
  `consistent_minPlan_cost_ratio_le`, showing that bounding the agent to avoid inconsistent
  choices yields an `(α / β)`-approximation independently of superfluous choices.

## Main declarations

- `biased_step_weight_le`, `biased_step_cost_le`
- `biased_step_weight_le_of_minimal`, `biased_step_cost_le_of_minimal`
- `minPlan_cost_le_mul_steps`, `minPlan_cost_ratio_le_mul_steps`
- `consistent_minPlan_cost_le`, `consistent_minPlan_cost_ratio_le`

## Source correspondence

From `Procrastination-arxiv.tex`:

- Section 2.2 (`\label{subsec:worst_case}`):
  - Lemma 1 (`\label{lem:biased}`): `biased_step_weight_le`, `biased_step_cost_le`,
    `biased_step_weight_le_of_minimal`, `biased_step_cost_le_of_minimal`.
  - Theorem 1 (`\label{theo:linearbound}`): `minPlan_cost_le_mul_steps`,
    `minPlan_cost_ratio_le_mul_steps`.
- Section 2.3:
  - Theorem 3 (`\label{theo:consistent-is-almost-opt}`): `consistent_minPlan_cost_le`,
    `consistent_minPlan_cost_ratio_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_14736

section Lemma1AndTheorem1

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- **Lemma 1(i)** (`\label{lem:biased}`): if `0 < β < 1`, `1 ≤ approx`, and `S* ∈ I.feasible`
satisfies `c_β(S*) ≤ approx * c_β(S)` for all `S ∈ I.feasible`, then any minimum-weight element
`x ∈ S*` satisfies `w(x) ≤ approx * opt(I)`. -/
theorem biased_step_weight_le (I : OptInstance α) {β approx : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx)
    {S_star : Finset α} (hS_star : S_star ∈ I.feasible)
    {x : α} (hx : x ∈ S_star) (hmin : ∀ y ∈ S_star, I.weight x ≤ I.weight y)
    (happrox : ∀ S ∈ I.feasible, biasedCost I β S_star ≤ approx * biasedCost I β S) :
    I.weight x ≤ approx * optMin I := by
  have hF : I.feasible.Nonempty := ⟨S_star, hS_star⟩
  obtain ⟨S_opt, hS_opt, hopt_eq⟩ := exists_optMin I hF
  have hw_le : I.weight x ≤ biasedCost I β S_star :=
    weight_le_biasedCost_of_isMin I (le_of_lt hβ0) (I.subset_ground S_star hS_star) hx hmin
  have hb_le : biasedCost I β S_opt ≤ cost I S_opt :=
    biasedCost_le_cost_of_le_one I (le_of_lt hβ1) (I.subset_ground S_opt hS_opt)
  have hα0 : 0 ≤ approx := by linarith
  calc
    I.weight x ≤ biasedCost I β S_star := hw_le
    _ ≤ approx * biasedCost I β S_opt := happrox S_opt hS_opt
    _ ≤ approx * cost I S_opt := mul_le_mul_of_nonneg_left hb_le hα0
    _ = approx * optMin I := by rw [hopt_eq]

omit [DecidableEq α] in
/-- **Lemma 1(ii)** (`\label{lem:biased}`): under the hypotheses of Lemma 1(i), the true cost of
`S*` satisfies `c(S*) ≤ (approx / β) * opt(I)`. -/
theorem biased_step_cost_le (I : OptInstance α) {β approx : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx)
    {S_star : Finset α} (hS_star : S_star ∈ I.feasible)
    (happrox : ∀ S ∈ I.feasible, biasedCost I β S_star ≤ approx * biasedCost I β S) :
    cost I S_star ≤ (approx / β) * optMin I := by
  have hF : I.feasible.Nonempty := ⟨S_star, hS_star⟩
  obtain ⟨S_opt, hS_opt, hopt_eq⟩ := exists_optMin I hF
  have hmul : β * cost I S_star ≤ biasedCost I β S_star :=
    mul_cost_le_biasedCost_of_le_one I (le_of_lt hβ1) (I.subset_ground S_star hS_star)
  have hb_le : biasedCost I β S_opt ≤ cost I S_opt :=
    biasedCost_le_cost_of_le_one I (le_of_lt hβ1) (I.subset_ground S_opt hS_opt)
  have hα0 : 0 ≤ approx := by linarith
  have hstep : β * cost I S_star ≤ approx * optMin I := by
    calc
      β * cost I S_star ≤ biasedCost I β S_star := hmul
      _ ≤ approx * biasedCost I β S_opt := happrox S_opt hS_opt
      _ ≤ approx * cost I S_opt := mul_le_mul_of_nonneg_left hb_le hα0
      _ = approx * optMin I := by rw [hopt_eq]
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ0]
  linarith [mul_comm (cost I S_star) β]

/-- **Lemma 1(i)** (`\label{lem:biased}`, minimal-solution variant): if `0 < β < 1`, `1 ≤ approx`,
and `S* ∈ I.feasible` satisfies `c_β(S*) ≤ approx * c_β(S)` for all minimal feasible `S`, then any
minimum-weight element `x ∈ S*` satisfies `w(x) ≤ approx * opt(I)`. -/
theorem biased_step_weight_le_of_minimal (I : OptInstance α) {β approx : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx)
    {S_star : Finset α} (hS_star : S_star ∈ I.feasible)
    {x : α} (hx : x ∈ S_star) (hmin : ∀ y ∈ S_star, I.weight x ≤ I.weight y)
    (happrox : ∀ S, IsMinimalFeasible I S → biasedCost I β S_star ≤ approx * biasedCost I β S) :
    I.weight x ≤ approx * optMin I := by
  have hF : I.feasible.Nonempty := ⟨S_star, hS_star⟩
  obtain ⟨S_opt, hS_opt_min, hopt_eq⟩ := exists_optMin_isMinimalFeasible I hF
  have hS_opt : S_opt ∈ I.feasible := ((isMinimalFeasible_iff I S_opt).mp hS_opt_min).1
  have hw_le : I.weight x ≤ biasedCost I β S_star :=
    weight_le_biasedCost_of_isMin I (le_of_lt hβ0) (I.subset_ground S_star hS_star) hx hmin
  have hb_le : biasedCost I β S_opt ≤ cost I S_opt :=
    biasedCost_le_cost_of_le_one I (le_of_lt hβ1) (I.subset_ground S_opt hS_opt)
  have hα0 : 0 ≤ approx := by linarith
  calc
    I.weight x ≤ biasedCost I β S_star := hw_le
    _ ≤ approx * biasedCost I β S_opt := happrox S_opt hS_opt_min
    _ ≤ approx * cost I S_opt := mul_le_mul_of_nonneg_left hb_le hα0
    _ = approx * optMin I := by rw [hopt_eq]

/-- **Lemma 1(ii)** (`\label{lem:biased}`, minimal-solution variant): under the hypotheses of
`biased_step_weight_le_of_minimal`, the true cost of `S*` satisfies
`c(S*) ≤ (approx / β) * opt(I)`. -/
theorem biased_step_cost_le_of_minimal (I : OptInstance α) {β approx : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx)
    {S_star : Finset α} (hS_star : S_star ∈ I.feasible)
    (happrox : ∀ S, IsMinimalFeasible I S → biasedCost I β S_star ≤ approx * biasedCost I β S) :
    cost I S_star ≤ (approx / β) * optMin I := by
  have hF : I.feasible.Nonempty := ⟨S_star, hS_star⟩
  obtain ⟨S_opt, hS_opt_min, hopt_eq⟩ := exists_optMin_isMinimalFeasible I hF
  have hS_opt : S_opt ∈ I.feasible := ((isMinimalFeasible_iff I S_opt).mp hS_opt_min).1
  have hmul : β * cost I S_star ≤ biasedCost I β S_star :=
    mul_cost_le_biasedCost_of_le_one I (le_of_lt hβ1) (I.subset_ground S_star hS_star)
  have hb_le : biasedCost I β S_opt ≤ cost I S_opt :=
    biasedCost_le_cost_of_le_one I (le_of_lt hβ1) (I.subset_ground S_opt hS_opt)
  have hα0 : 0 ≤ approx := by linarith
  have hstep : β * cost I S_star ≤ approx * optMin I := by
    calc
      β * cost I S_star ≤ biasedCost I β S_star := hmul
      _ ≤ approx * biasedCost I β S_opt := happrox S_opt hS_opt_min
      _ ≤ approx * cost I S_opt := mul_le_mul_of_nonneg_left hb_le hα0
      _ = approx * optMin I := by rw [hopt_eq]
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ0]
  linarith [mul_comm (cost I S_star) β]

/-- **Theorem 1** (`\label{theo:linearbound}`, cost form): for `0 < β < 1` and `approx ≥ 1`,
the solution constructed in `k = tr.steps` steps of inconsistent planning (`consistent = false`)
satisfies `c(S) ≤ approx * k * opt(I)`. -/
theorem minPlan_cost_le_mul_steps (I : OptInstance α) {β approx : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx) {av : Bool}
    (tr : MinPlanTrace I β approx av false) :
    cost I tr.solution ≤ approx * (tr.steps : ℝ) * optMin I := by
  rw [tr.cost_solution]
  have hterm : ∀ j : Fin tr.steps, I.weight (tr.elem j) ≤ approx * optMin I := by
    intro j
    let D := tr.partialSet j
    have happrox_j :
        ∀ S, IsMinimalFeasible (I.deleteSet D) S →
          biasedCost (I.deleteSet D) β (tr.cand j) ≤ approx * biasedCost (I.deleteSet D) β S := by
      intro S hSmin
      have hS : S ∈ (I.deleteSet D).feasible := ((isMinimalFeasible_iff _ S).mp hSmin).1
      exact tr.cand_approx j S hS (fun _ ↦ hSmin) (fun h ↦ by cases h)
    have h1 := biased_step_weight_le_of_minimal (I.deleteSet D) hβ0 hβ1 hα
      (tr.cand_mem_feasible j) (tr.elem_mem_cand j) (tr.elem_isMin j) happrox_j
    have h2 : optMin (I.deleteSet D) ≤ optMin I := optMin_deleteSet_le I D
    have hα0 : 0 ≤ approx := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hα0)
  calc
    ∑ j : Fin tr.steps, I.weight (tr.elem j)
        ≤ ∑ _j : Fin tr.steps, (approx * optMin I) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (tr.steps : ℝ) * (approx * optMin I) := by simp
    _ = approx * (tr.steps : ℝ) * optMin I := by ring

/-- **Theorem 1** (`\label{theo:linearbound}`, ratio form): when `0 < opt(I)`, the
`approx`-approximative cost ratio of inconsistent planning (`consistent = false`) satisfies
`ϱ_approx = c(S) / opt(I) ≤ approx * k`. -/
theorem minPlan_cost_ratio_le_mul_steps (I : OptInstance α) {β approx : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx) {av : Bool}
    (tr : MinPlanTrace I β approx av false) (hopt : 0 < optMin I) :
    cost I tr.solution / optMin I ≤ approx * (tr.steps : ℝ) := by
  rw [div_le_iff₀ hopt]
  exact minPlan_cost_le_mul_steps I hβ0 hβ1 hα tr

end Lemma1AndTheorem1

section Consistency

variable {α : Type*} [DecidableEq α]

/-- **Theorem 3** (`\label{theo:consistent-is-almost-opt}`, cost form): an agent bounded to avoid
inconsistent choices (`consistent = true`) returns a solution `S` with `c(S) ≤ (approx / β) *
opt(I)`, independently of whether superfluous choices are avoided. -/
theorem consistent_minPlan_cost_le (I : OptInstance α) {β approx : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx) {av : Bool}
    (tr : MinPlanTrace I β approx av true) :
    cost I tr.solution ≤ (approx / β) * optMin I := by
  by_cases hk : tr.steps = 0
  · have hsol : tr.solution = ∅ := by
      ext x
      simp [hk]
    rw [hsol, cost_empty]
    have hα0 : 0 ≤ approx := by linarith
    exact mul_nonneg (div_nonneg hα0 (le_of_lt hβ0)) (optMin_nonneg I)
  · have hkpos : 0 < tr.steps := Nat.pos_of_ne_zero hk
    let j₀ : Fin tr.steps := ⟨0, hkpos⟩
    have hD0 : tr.partialSet j₀ = ∅ := by
      ext x
      simp [j₀]
    have hsub : tr.solution ⊆ tr.cand j₀ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact tr.consistent_if rfl j₀ j (Nat.zero_le _)
    have hcand0_mem : tr.cand j₀ ∈ I.feasible := by
      have h := tr.cand_mem_feasible j₀
      change tr.cand j₀ ∈ (I.deleteSet (tr.partialSet j₀)).feasible at h
      rwa [hD0, deleteSet_empty] at h
    have hcand0_approx :
        ∀ S, IsMinimalFeasible I S →
          biasedCost I β (tr.cand j₀) ≤ approx * biasedCost I β S := by
      intro S hSmin
      have hS : S ∈ I.feasible := ((isMinimalFeasible_iff I S).mp hSmin).1
      have h := tr.cand_approx j₀
      dsimp only at h
      change ∀ S ∈ (I.deleteSet (tr.partialSet j₀)).feasible,
        (av = true → IsMinimalFeasible (I.deleteSet (tr.partialSet j₀)) S) →
        (true = true → ∀ i : Fin tr.steps, i < j₀ → S ⊆ tr.cand i) →
        biasedCost (I.deleteSet (tr.partialSet j₀)) β (tr.cand j₀) ≤
          approx * biasedCost (I.deleteSet (tr.partialSet j₀)) β S at h
      rw [hD0, deleteSet_empty] at h
      exact h S hS (fun _ ↦ hSmin) (fun _ i hi ↦ (Nat.not_lt_zero i.1 hi).elim)
    calc
      cost I tr.solution ≤ cost I (tr.cand j₀) :=
        cost_le_cost_of_subset I (I.subset_ground (tr.cand j₀) hcand0_mem) hsub
      _ ≤ (approx / β) * optMin I :=
        biased_step_cost_le_of_minimal I hβ0 hβ1 hα hcand0_mem hcand0_approx

/-- **Theorem 3** (`\label{theo:consistent-is-almost-opt}`, ratio form): when `0 < opt(I)`, the
`approx`-approximative cost ratio of a consistent agent is at most `approx / β`. -/
theorem consistent_minPlan_cost_ratio_le (I : OptInstance α) {β approx : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx) {av : Bool}
    (tr : MinPlanTrace I β approx av true) (hopt : 0 < optMin I) :
    cost I tr.solution / optMin I ≤ approx / β := by
  rw [div_le_iff₀ hopt]
  exact consistent_minPlan_cost_le I hβ0 hβ1 hα tr

end Consistency

end Papers.arxiv_2012_14736
