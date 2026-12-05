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

public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2012_14736.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covering and Hitting Problems under Present Bias

This module formalizes Section 4 (`\label{sec:hitting}`) of Fomin, Fraigniaud, and Golovach
(`arXiv:2012.14736`):

- **The `d`-Set Cover Problem (`SetCoverInstance`) & Theorem 7 (`\label{d-cover}`)**:
  `dSetCover_opt_ge_card_div`, `dSetCover_steps_le_card`, `dSetCover_biased_cost_ratio_le`, and
  `dSetCover_biased_cost_ratio_le_div`, proving that when every available set has size at most `d`
  and integer weights are at least `1`, any `α`-approximate present-biased agent avoiding
  superfluous solutions incurs cost at most `α * d * opt(I) ^ 2` (cost ratio at most
  `α * d * opt(I)`).
- **The `d`-Hitting Set Problem (`HittingSetInstance`), Claim 4.1 (`\label{cl:step-a}`), &
  Theorem 8 (`\label{d-hitting}`)**: `exists_private_set_of_isMinimalFeasible`,
  `dHittingSet_steps_le_sunflower_bound`, `dHittingSet_biased_cost_ratio_le`, and
  `dHittingSet_biased_cost_ratio_le_div`, applying the Erdős–Rado sunflower lemma
  (`exists_sunflower_of_card_gt`) to private hyperedges of a
  minimal-solution-avoiding agent to bound the number of steps by `d! * ((α / β) * opt(I)) ^ d`
  and the total cost by `α * d! * ((α / β) * opt(I)) ^ d * opt(I)` (cost ratio at most
  `α * d! * ((α / β) * opt(I)) ^ d`).

## Main declarations

- `SetCoverInstance`, `SetCoverInstance.toMinimizationProblem`
- `dSetCover_opt_ge_card_div`, `dSetCover_steps_le_card`, `dSetCover_biased_cost_ratio_le`,
  `dSetCover_biased_cost_ratio_le_div`, `dSetCover_trace_nonempty_example`
- `HittingSetInstance`, `HittingSetInstance.toMinimizationProblem`
- `exists_private_set_of_isMinimalFeasible`, `dHittingSet_steps_le_sunflower_bound`,
  `dHittingSet_biased_cost_ratio_le`, `dHittingSet_biased_cost_ratio_le_div`,
  `dHittingSet_trace_nonempty_example`

## Source correspondence

From `Procrastination-arxiv.tex`, Section 4 (`\label{sec:hitting}`,
lines 641–760):

- `d`-set cover definition (lines 646–648): `SetCoverInstance`,
  `SetCoverInstance.toMinimizationProblem`.
- Theorem 7 (`\label{d-cover}`, lines 649–683): `dSetCover_opt_ge_card_div`,
  `dSetCover_steps_le_card`, `dSetCover_biased_cost_ratio_le`,
  `dSetCover_biased_cost_ratio_le_div`.
- `d`-hitting set definition (lines 685–686): `HittingSetInstance`,
  `HittingSetInstance.toMinimizationProblem`.
- Private hyperedge existence (lines 714–715): `exists_private_set_of_isMinimalFeasible`.
- Claim 4.1 (`\label{cl:step-a}`, lines 720–751): `dHittingSet_steps_le_sunflower_bound`.
- Theorem 8 (`\label{d-hitting}`, lines 695–760): `dHittingSet_biased_cost_ratio_le`,
  `dHittingSet_biased_cost_ratio_le_div`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_14736

section BiasedStepHelpers

variable {α : Type*} [DecidableEq α]

/-- Prefix `{x_0, ..., x_{m-1}}` of elements chosen in the first `m` steps of `tr`. -/
private def tracePrefix {I : OptInstance α} {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I β approx av co) (m : ℕ) : Finset α :=
  (Finset.univ.filter fun i : Fin tr.steps ↦ (i : ℕ) < m).image tr.elem

/-- Lemma 1(i) (`\label{lem:biased}`): a minimum-weight element `x` of an `approx`-approximate
`c_β`-minimal feasible solution `S*` (compared against minimal feasible solutions) satisfies
`w(x) ≤ approx * opt(I)`. -/
private lemma step_weight_le (I : OptInstance α) {β approx : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx)
    {S_star : Finset α} (hS_star : S_star ∈ I.feasible)
    {x : α} (hx : x ∈ S_star) (hmin : ∀ y ∈ S_star, I.weight x ≤ I.weight y)
    (happrox : ∀ S, IsMinimalFeasible I S → biasedCost I β S_star ≤ approx * biasedCost I β S) :
    I.weight x ≤ approx * optMin I := by
  obtain ⟨S_opt, hS_opt_min, hopt_eq⟩ := exists_optMin_isMinimalFeasible I ⟨S_star, hS_star⟩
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

/-- Lemma 1(ii) (`\label{lem:biased}`): an `approx`-approximate `c_β`-minimal feasible solution
`S*` (compared against minimal feasible solutions) satisfies `c(S*) ≤ (approx / β) * opt(I)`. -/
private lemma step_cost_le (I : OptInstance α) {β approx : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx)
    {S_star : Finset α} (hS_star : S_star ∈ I.feasible)
    (happrox : ∀ S, IsMinimalFeasible I S → biasedCost I β S_star ≤ approx * biasedCost I β S) :
    cost I S_star ≤ (approx / β) * optMin I := by
  obtain ⟨S_opt, hS_opt_min, hopt_eq⟩ := exists_optMin_isMinimalFeasible I ⟨S_star, hS_star⟩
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
  linarith

/-- Total cost of an inconsistent `MinPlanTrace` is at most `steps * (approx * opt(I))`. -/
private lemma minPlan_cost_le_steps_mul (I : OptInstance α) {β approx : ℝ} {av : Bool}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx)
    (tr : MinPlanTrace I β approx av false) :
    cost I tr.solution ≤ (tr.steps : ℝ) * (approx * optMin I) := by
  have hα0 : 0 ≤ approx := by linarith
  have hterm : ∀ j : Fin tr.steps, I.weight (tr.elem j) ≤ approx * optMin I := by
    intro j
    have hstep := step_weight_le (I.deleteSet (tracePrefix tr j)) hβ0 hβ1 hα
      (tr.cand_mem_feasible j) (tr.elem_mem_cand j) (tr.elem_isMin j)
      (fun S hSmin ↦ tr.cand_approx j S ((isMinimalFeasible_iff _ S).mp hSmin).1
        (fun _ ↦ hSmin) (fun h ↦ Bool.noConfusion h))
    have hopt_le : optMin (I.deleteSet (tracePrefix tr j)) ≤ optMin I :=
      optMin_deleteSet_le I (tracePrefix tr j)
    calc
      I.weight (tr.elem j) ≤ approx * optMin (I.deleteSet (tracePrefix tr j)) := hstep
      _ ≤ approx * optMin I := mul_le_mul_of_nonneg_left hopt_le hα0
  calc
    cost I tr.solution = ∑ j : Fin tr.steps, I.weight (tr.elem j) := tr.cost_solution
    _ ≤ ∑ _j : Fin tr.steps, approx * optMin I :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (tr.steps : ℝ) * (approx * optMin I) := by simp

end BiasedStepHelpers

section SetCover

/-- An instance of the set-cover problem (`\label{sec:hitting}`): a finite universe `«universe»`,
a collection `sets` of subsets covering `«universe»`, and a positive integer weight function
`weight : Finset V → ℕ`. -/
@[ext]
structure SetCoverInstance (V : Type*) [DecidableEq V] where
  /-- Finite universe of elements to be covered. -/
  «universe» : Finset V
  /-- Collection of available subsets of `«universe»`. -/
  sets : Finset (Finset V)
  /-- Every available set is a subset of `«universe»`. -/
  sets_subset : ∀ X ∈ sets, X ⊆ «universe»
  /-- Positive integer weight of each set. -/
  weight : Finset V → ℕ
  /-- Every available set has weight at least `1`. -/
  weight_pos : ∀ X ∈ sets, 1 ≤ weight X
  /-- The entire collection covers `«universe»`. -/
  universe_covered : sets.biUnion id = «universe»

/-- View a set-cover instance `sc` as an upward-closed `MinimizationProblem (Finset V)`. -/
def SetCoverInstance.toMinimizationProblem {V : Type*} [DecidableEq V]
    (sc : SetCoverInstance V) : MinimizationProblem (Finset V) where
  ground := sc.sets
  feasible := sc.sets.powerset.filter (fun S ↦ S.biUnion id = sc.«universe»)
  subset_ground := fun _ hS ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  weight := fun X ↦ (sc.weight X : ℝ)
  weight_nonneg := fun _ _ ↦ Nat.cast_nonneg _
  ground_feasible := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self sc.sets, sc.universe_covered⟩
  upward_closed := by
    intro S hS S' hS'sub hSS'
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨Finset.mem_powerset.mpr hS'sub, Finset.Subset.antisymm ?_ ?_⟩
    · rw [Finset.biUnion_subset]
      exact fun X hX ↦ sc.sets_subset X (hS'sub hX)
    · rw [← hS.2]
      exact Finset.biUnion_subset_biUnion_of_subset_left id hSS'

@[simp]
theorem SetCoverInstance.toMinimizationProblem_ground {V : Type*} [DecidableEq V]
    (sc : SetCoverInstance V) :
    sc.toMinimizationProblem.ground = sc.sets := by
  simp [SetCoverInstance.toMinimizationProblem]

@[simp]
theorem SetCoverInstance.toMinimizationProblem_weight {V : Type*} [DecidableEq V]
    (sc : SetCoverInstance V) (X : Finset V) :
    sc.toMinimizationProblem.weight X = (sc.weight X : ℝ) := by
  simp [SetCoverInstance.toMinimizationProblem]

@[simp]
theorem SetCoverInstance.mem_toMinimizationProblem_feasible_iff {V : Type*} [DecidableEq V]
    (sc : SetCoverInstance V) {S : Finset (Finset V)} :
    S ∈ sc.toMinimizationProblem.feasible ↔ S ⊆ sc.sets ∧ S.biUnion id = sc.«universe» := by
  simp [SetCoverInstance.toMinimizationProblem]

/-- Lower bound `|V| ≤ d * opt(I)` for any `d`-set cover instance with positive integer weights. -/
theorem dSetCover_opt_ge_card_div {V : Type*} [DecidableEq V] (sc : SetCoverInstance V)
    {d : ℕ} (hcard : ∀ X ∈ sc.sets, X.card ≤ d) :
    (sc.«universe».card : ℝ) ≤ (d : ℝ) * optMin sc.toMinimizationProblem.toOptInstance := by
  let I := sc.toMinimizationProblem.toOptInstance
  obtain ⟨S_opt, hS_opt, hopt_eq⟩ :=
    exists_optMin I ⟨sc.toMinimizationProblem.ground, sc.toMinimizationProblem.ground_feasible⟩
  rcases sc.mem_toMinimizationProblem_feasible_iff.mp hS_opt with ⟨hSsub, hScov⟩
  have huniv_le_sum : sc.«universe».card ≤ ∑ X ∈ S_opt, X.card := by
    rw [← hScov]
    exact Finset.card_biUnion_le
  have hsum_le_card : ∑ X ∈ S_opt, X.card ≤ S_opt.card * d := by
    calc
      ∑ X ∈ S_opt, X.card ≤ ∑ _X ∈ S_opt, d :=
        Finset.sum_le_sum fun X hX ↦ hcard X (hSsub hX)
      _ = S_opt.card * d := by simp
  have hcard_le_cost : (S_opt.card : ℝ) ≤ cost I S_opt := by
    calc
      (S_opt.card : ℝ) = ∑ _X ∈ S_opt, (1 : ℝ) := by simp
      _ ≤ ∑ X ∈ S_opt, I.weight X := by
        refine Finset.sum_le_sum fun X hX ↦ ?_
        have h1 : 1 ≤ sc.weight X := sc.weight_pos X (hSsub hX)
        simp only [I, SetCoverInstance.toMinimizationProblem_weight]
        exact_mod_cast h1
      _ = cost I S_opt := rfl
  have huniv_le_card_d : (sc.«universe».card : ℝ) ≤ (S_opt.card : ℝ) * (d : ℝ) := by
    have hcast : ((sc.«universe».card : ℕ) : ℝ) ≤ ((S_opt.card * d : ℕ) : ℝ) :=
      Nat.cast_le.mpr (huniv_le_sum.trans hsum_le_card)
    simpa [Nat.cast_mul] using hcast
  have hreal : (sc.«universe».card : ℝ) ≤ (d : ℝ) * cost I S_opt := by
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  rwa [hopt_eq] at hreal

/-- Any `MinPlanTrace` avoiding superfluous solutions (`avoidSuperfluous = true`) on a set-cover
instance performs at most `|V|` steps (`p ≤ n`), since each step covers at least one previously
uncovered universe element. -/
theorem dSetCover_steps_le_card {V : Type*} [DecidableEq V] (sc : SetCoverInstance V)
    {β approx : ℝ} {co : Bool}
    (tr : MinPlanTrace sc.toMinimizationProblem.toOptInstance β approx true co) :
    tr.steps ≤ sc.«universe».card := by
  let I := sc.toMinimizationProblem.toOptInstance
  let cov : ℕ → Finset V := fun m ↦ (tracePrefix tr m).biUnion id
  have hpartial_sub : ∀ m : ℕ, tracePrefix tr m ⊆ sc.sets := by
    intro m X hX
    rcases Finset.mem_image.mp hX with ⟨j, _, rfl⟩
    have hmem := (I.deleteSet (tracePrefix tr j)).subset_ground (tr.cand j)
      (tr.cand_mem_feasible j) (tr.elem_mem_cand j)
    exact (Finset.mem_sdiff.mp hmem).1
  have hcov_sub : ∀ m : ℕ, cov m ⊆ sc.«universe» := by
    intro m v hv
    rcases Finset.mem_biUnion.mp hv with ⟨X, hX, hvX⟩
    exact sc.sets_subset X (hpartial_sub m hX) hvX
  have hstep_grow : ∀ j : Fin tr.steps, (cov j).card + 1 ≤ (cov (j + 1)).card := by
    intro j
    have hpartial_succ : tracePrefix tr (j + 1) = insert (tr.elem j) (tracePrefix tr j) := by
      ext X
      simp only [tracePrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hij : (i : ℕ) = (j : ℕ)
        · exact Or.inl (congr_arg tr.elem (Fin.ext hij))
        · exact Or.inr ⟨i, by omega, rfl⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨j, Nat.lt_succ_self _, rfl⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    have hcov_succ : cov (j + 1) = tr.elem j ∪ cov j := by
      simp only [cov, hpartial_succ, Finset.biUnion_insert, id_eq]
    have hnot_sub : ¬ (tr.elem j ⊆ cov j) := by
      intro hsub
      let T : Finset (Finset V) := (tr.cand j).erase (tr.elem j)
      have hcand_sub_ground : tr.cand j ⊆ sc.sets \ tracePrefix tr j :=
        (I.deleteSet (tracePrefix tr j)).subset_ground (tr.cand j) (tr.cand_mem_feasible j)
      have hT_sub_diff : T ⊆ sc.sets \ tracePrefix tr j :=
        (Finset.erase_subset _ _).trans hcand_sub_ground
      rcases mem_deleteSet_feasible_iff.mp (tr.cand_mem_feasible j) with ⟨S, hS, hSdiff⟩
      rcases sc.mem_toMinimizationProblem_feasible_iff.mp hS with ⟨hS_sub, hS_cov⟩
      have hS_sub_union : S ⊆ tr.cand j ∪ tracePrefix tr j := by
        intro X hX
        by_cases hXD : X ∈ tracePrefix tr j
        · exact Finset.mem_union_right _ hXD
        · exact Finset.mem_union_left _ (hSdiff ▸ Finset.mem_sdiff.mpr ⟨hX, hXD⟩)
      have hcand_eq : tr.cand j = insert (tr.elem j) T :=
        (Finset.insert_erase (tr.elem_mem_cand j)).symm
      have hTD_cov : (T ∪ tracePrefix tr j).biUnion id = sc.«universe» := by
        apply Finset.Subset.antisymm
        · rw [Finset.biUnion_subset]
          intro X hX
          rcases Finset.mem_union.mp hX with hXT | hXD
          · exact sc.sets_subset X (Finset.mem_sdiff.mp (hT_sub_diff hXT)).1
          · exact sc.sets_subset X (hpartial_sub j hXD)
        · rw [← hS_cov]
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨X, hX, hvX⟩
          rcases Finset.mem_union.mp (hS_sub_union hX) with hXcand | hXD
          · rw [hcand_eq, Finset.mem_insert] at hXcand
            rcases hXcand with rfl | hXT
            · rcases Finset.mem_biUnion.mp (hsub hvX) with ⟨Y, hYD, hvY⟩
              exact Finset.mem_biUnion.mpr ⟨Y, Finset.mem_union_right _ hYD, hvY⟩
            · exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_union_left _ hXT, hvX⟩
          · exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_union_right _ hXD, hvX⟩
      have hTD_feas : T ∪ tracePrefix tr j ∈ I.feasible := by
        rw [sc.mem_toMinimizationProblem_feasible_iff]
        exact ⟨Finset.union_subset
          (fun X hX ↦ (Finset.mem_sdiff.mp (hT_sub_diff hX)).1) (hpartial_sub j), hTD_cov⟩
      have hTD_sdiff : (T ∪ tracePrefix tr j) \ tracePrefix tr j = T := by
        ext X
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_right hn,
          fun hXT ↦ ⟨Or.inl hXT, (Finset.mem_sdiff.mp (hT_sub_diff hXT)).2⟩⟩
      have hT_feas : T ∈ (I.deleteSet (tracePrefix tr j)).feasible :=
        mem_deleteSet_feasible_iff.mpr ⟨T ∪ tracePrefix tr j, hTD_feas, hTD_sdiff⟩
      exact ((isMinimalFeasible_iff _ _).mp (tr.minimal_if rfl j)).2 (tr.elem j)
        (tr.elem_mem_cand j) hT_feas
    rcases Finset.not_subset.mp hnot_sub with ⟨u, hu_elem, hu_not_cov⟩
    have hssub : cov j ⊂ cov (j + 1) := by
      rw [hcov_succ]
      exact ⟨Finset.subset_union_right,
        fun hrev ↦ hu_not_cov (hrev (Finset.mem_union_left _ hu_elem))⟩
    exact Finset.card_lt_card hssub
  have hind : ∀ m : ℕ, m ≤ tr.steps → m ≤ (cov m).card := by
    intro m hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm_lt : m < tr.steps := Nat.lt_of_succ_le hm
      have h1 : m ≤ (cov m).card := ih (Nat.le_of_lt hm_lt)
      have h2 : (cov m).card + 1 ≤ (cov (m + 1)).card := hstep_grow ⟨m, hm_lt⟩
      omega
  exact (hind tr.steps le_rfl).trans (Finset.card_le_card (hcov_sub tr.steps))

/-- **Theorem 7 (`\label{d-cover}`)**: on a `d`-set cover instance with positive integer weights,
any `α`-approximate present-biased agent avoiding superfluous solutions incurs cost at most
`α * d * opt(I) ^ 2`. -/
theorem dSetCover_biased_cost_ratio_le {V : Type*} [DecidableEq V] (sc : SetCoverInstance V)
    {β approx : ℝ} {d : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx)
    (hcard : ∀ X ∈ sc.sets, X.card ≤ d)
    (tr : MinPlanTrace sc.toMinimizationProblem.toOptInstance β approx true false) :
    cost sc.toMinimizationProblem.toOptInstance tr.solution ≤
      approx * (d : ℝ) * (optMin sc.toMinimizationProblem.toOptInstance) ^ 2 := by
  let I := sc.toMinimizationProblem.toOptInstance
  have hsteps : (tr.steps : ℝ) ≤ (sc.«universe».card : ℝ) :=
    Nat.cast_le.mpr (dSetCover_steps_le_card sc tr)
  have hcard_opt : (sc.«universe».card : ℝ) ≤ (d : ℝ) * optMin I :=
    dSetCover_opt_ge_card_div sc hcard
  have hcost_steps : cost I tr.solution ≤ (tr.steps : ℝ) * (approx * optMin I) :=
    minPlan_cost_le_steps_mul I hβ0 hβ1 hα tr
  have hα0 : 0 ≤ approx := by linarith
  have hmul0 : 0 ≤ approx * optMin I := mul_nonneg hα0 (optMin_nonneg I)
  calc
    cost I tr.solution ≤ (tr.steps : ℝ) * (approx * optMin I) := hcost_steps
    _ ≤ (sc.«universe».card : ℝ) * (approx * optMin I) :=
      mul_le_mul_of_nonneg_right hsteps hmul0
    _ ≤ ((d : ℝ) * optMin I) * (approx * optMin I) :=
      mul_le_mul_of_nonneg_right hcard_opt hmul0
    _ = approx * (d : ℝ) * (optMin I) ^ 2 := by ring

/-- Ratio form of **Theorem 7 (`\label{d-cover}`)**: when the universe is non-empty,
`cost(S) / opt(I) ≤ α * d * opt(I)`. -/
theorem dSetCover_biased_cost_ratio_le_div {V : Type*} [DecidableEq V] (sc : SetCoverInstance V)
    {β approx : ℝ} {d : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx)
    (huniv : sc.«universe».Nonempty)
    (hcard : ∀ X ∈ sc.sets, X.card ≤ d)
    (tr : MinPlanTrace sc.toMinimizationProblem.toOptInstance β approx true false) :
    cost sc.toMinimizationProblem.toOptInstance tr.solution /
        optMin sc.toMinimizationProblem.toOptInstance ≤
      approx * (d : ℝ) * optMin sc.toMinimizationProblem.toOptInstance := by
  let I := sc.toMinimizationProblem.toOptInstance
  obtain ⟨S_opt, hS_opt, hopt_eq⟩ :=
    exists_optMin I ⟨sc.toMinimizationProblem.ground, sc.toMinimizationProblem.ground_feasible⟩
  rcases sc.mem_toMinimizationProblem_feasible_iff.mp hS_opt with ⟨hSsub, hScov⟩
  have hS_ne : S_opt.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    rw [hS_empty, Finset.biUnion_empty] at hScov
    exact Finset.Nonempty.ne_empty huniv hScov.symm
  rcases hS_ne with ⟨X₀, hX₀⟩
  have hw_pos : (1 : ℝ) ≤ I.weight X₀ := by
    have h1 : 1 ≤ sc.weight X₀ := sc.weight_pos X₀ (hSsub hX₀)
    simp only [I, SetCoverInstance.toMinimizationProblem_weight]
    exact_mod_cast h1
  have hopt_pos : 0 < optMin I := by
    have hle : I.weight X₀ ≤ cost I S_opt := by
      rw [← cost_singleton I X₀]
      exact cost_le_cost_of_subset I (I.subset_ground S_opt hS_opt)
        (Finset.singleton_subset_iff.mpr hX₀)
    linarith
  rw [div_le_iff₀ hopt_pos]
  calc
    cost I tr.solution ≤ approx * (d : ℝ) * (optMin I) ^ 2 :=
      dSetCover_biased_cost_ratio_le sc hβ0 hβ1 hα hcard tr
    _ = (approx * (d : ℝ) * optMin I) * optMin I := by ring

/-- Non-vacuity witness for Theorem 7: on `V = Fin 2` with sets `{0}, {1}, {0, 1}` of weights
`1, 100, 10` and `β = 1 / 2`, `α = 1`, the superfluous cover `{{0}, {0, 1}}` has smaller biased
cost (`6 < 10`) than `{{0, 1}}`, yet `MinPlanTrace ... true false` admits the 1-step minimal
trace choosing `{0, 1}` of optimal cost `10`. -/
theorem dSetCover_trace_nonempty_example :
    ∃ (sc : SetCoverInstance (Fin 2)),
      sc.«universe» = Finset.univ ∧
      (∀ X ∈ sc.sets, X.card ≤ 2) ∧
      ∃ tr : MinPlanTrace sc.toMinimizationProblem.toOptInstance (1 / 2) 1 true false,
        tr.steps = 1 ∧
        tr.solution = {{0, 1}} ∧
        cost sc.toMinimizationProblem.toOptInstance tr.solution = 10 ∧
        optMin sc.toMinimizationProblem.toOptInstance = 10 := by
  let A : Finset (Fin 2) := {0}
  let B : Finset (Fin 2) := {1}
  let C : Finset (Fin 2) := {0, 1}
  let sc : SetCoverInstance (Fin 2) := {
    «universe» := Finset.univ
    sets := {A, B, C}
    sets_subset := fun _ _ ↦ Finset.subset_univ _
    weight := fun X ↦ if X = A then 1 else if X = B then 100 else 10
    weight_pos := by intro X _; split_ifs <;> omega
    universe_covered := by decide
  }
  let I := sc.toMinimizationProblem.toOptInstance
  have hAB : A ≠ B := by decide
  have hAC : A ≠ C := by decide
  have hBC : B ≠ C := by decide
  have hwA : I.weight A = 1 := by simp [I, sc]
  have hwB : I.weight B = 100 := by simp [I, sc, hAB.symm]
  have hwC : I.weight C = 10 := by simp [I, sc, hAC.symm, hBC.symm]
  have hC_feas : ({C} : Finset (Finset (Fin 2))) ∈ I.feasible := by
    rw [sc.mem_toMinimizationProblem_feasible_iff]
    decide
  have hEmpty_not_feas : (∅ : Finset (Finset (Fin 2))) ∉ I.feasible := by
    rw [sc.mem_toMinimizationProblem_feasible_iff]
    decide
  have hmin_class : ∀ S, IsMinimalFeasible I S → S = {C} ∨ S = {A, B} := by
    intro S hSmin
    rcases (isMinimalFeasible_iff I S).mp hSmin with ⟨hSfeas, hSer⟩
    rcases sc.mem_toMinimizationProblem_feasible_iff.mp hSfeas with ⟨hSsub, hScov⟩
    by_cases hC : C ∈ S
    · left
      apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hC)
      intro X hXS
      rw [Finset.mem_singleton]
      by_contra hXC
      have her_feas : S.erase X ∈ I.feasible :=
        sc.toMinimizationProblem.upward_closed {C} hC_feas (S.erase X)
          ((Finset.erase_subset X S).trans hSsub)
          (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨Ne.symm hXC, hC⟩))
      exact hSer X hXS her_feas
    · right
      have hA : A ∈ S := by
        have h0 : (0 : Fin 2) ∈ S.biUnion id := by rw [hScov]; exact Finset.mem_univ 0
        rcases Finset.mem_biUnion.mp h0 with ⟨X, hXS, h0X⟩
        have hXsets := hSsub hXS
        simp only [sc, Finset.mem_insert, Finset.mem_singleton] at hXsets
        rcases hXsets with rfl | rfl | rfl
        · exact hXS
        · exact absurd h0X (by decide)
        · exact absurd hXS hC
      have hB : B ∈ S := by
        have h1 : (1 : Fin 2) ∈ S.biUnion id := by rw [hScov]; exact Finset.mem_univ 1
        rcases Finset.mem_biUnion.mp h1 with ⟨X, hXS, h1X⟩
        have hXsets := hSsub hXS
        simp only [sc, Finset.mem_insert, Finset.mem_singleton] at hXsets
        rcases hXsets with rfl | rfl | rfl
        · exact absurd h1X (by decide)
        · exact hXS
        · exact absurd hXS hC
      ext X
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hXS
        have hXsets := hSsub hXS
        simp only [sc, Finset.mem_insert, Finset.mem_singleton] at hXsets
        rcases hXsets with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hXS hC
      · rintro (rfl | rfl)
        · exact hA
        · exact hB
  have hbcC : biasedCost I (1 / 2) {C} = 10 := by
    rw [biasedCost_singleton, hwC]
  have hbcAB : biasedCost I (1 / 2) {A, B} = 51 := by
    have hminA : ∀ Y ∈ ({A, B} : Finset (Finset (Fin 2))), I.weight A ≤ I.weight Y := by
      intro Y hY
      simp only [Finset.mem_insert, Finset.mem_singleton] at hY
      rcases hY with rfl | rfl
      · exact le_rfl
      · linarith [hwA, hwB]
    have her : ({A, B} : Finset (Finset (Fin 2))).erase A = {B} := by decide
    rw [biasedCost_of_isMin I (1 / 2) (Finset.mem_insert_self A {B}) hminA, her, cost_singleton,
      hwA, hwB]
    norm_num
  have hcostC : cost I {C} = 10 := by rw [cost_singleton, hwC]
  have hcostAB : cost I {A, B} = 101 := by
    rw [cost_def, Finset.sum_pair hAB, hwA, hwB]
    norm_num
  have hD_empty : ∀ j : Fin 1,
      (Finset.univ.filter fun i : Fin 1 ↦ i < j).image (fun _ ↦ C) = ∅ := by
    intro j
    simp [Fin.eq_zero j]
  let tr : MinPlanTrace I (1 / 2) 1 true false := {
    steps := 1
    elem := fun _ ↦ C
    cand := fun _ ↦ {C}
    cand_mem_feasible := fun j ↦ by rw [hD_empty j, deleteSet_empty]; exact hC_feas
    cand_nonempty := fun _ ↦ Finset.singleton_nonempty C
    cand_approx := fun j S _ hSmin _ ↦ by
      rw [hD_empty j, deleteSet_empty] at hSmin ⊢
      rcases hmin_class S (hSmin rfl) with rfl | rfl <;> linarith [hbcC, hbcAB]
    elem_mem_cand := fun _ ↦ Finset.mem_singleton_self C
    elem_isMin := fun _ y hy ↦ by rw [Finset.mem_singleton.mp hy]
    not_feasible_before := fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      have hflt : (Finset.univ.filter fun i : Fin 1 ↦ (i : ℕ) < 0) = ∅ := by
        ext i; simp
      simpa [hflt] using hEmpty_not_feas
    feasible_final := by
      have himg : (Finset.univ.image fun _ : Fin 1 ↦ C) = {C} := by
        ext X; simp
      rw [himg]
      exact hC_feas
    minimal_if := fun _ j ↦ by
      dsimp only
      rw [hD_empty j, deleteSet_empty, isMinimalFeasible_iff]
      refine ⟨hC_feas, fun X hX ↦ ?_⟩
      rw [Finset.mem_singleton.mp hX, Finset.erase_singleton]
      exact hEmpty_not_feas
    consistent_if := fun h ↦ Bool.noConfusion h
  }
  have hsol : tr.solution = {C} := by
    ext X; simp [tr, eq_comm]
  have hopt : optMin I = 10 := by
    apply le_antisymm
    · exact (optMin_le_cost I hC_feas).trans (le_of_eq hcostC)
    · obtain ⟨S, hSmin, hSopt⟩ := exists_optMin_isMinimalFeasible I ⟨{C}, hC_feas⟩
      rw [← hSopt]
      rcases hmin_class S hSmin with rfl | rfl <;> linarith [hcostC, hcostAB]
  refine ⟨sc, rfl, ?_, tr, rfl, hsol, ?_, hopt⟩
  · intro X hX
    simp only [sc, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> decide
  · rw [hsol, hcostC]

end SetCover

section HittingSet

/-- An instance of the hitting-set problem (`\label{sec:hitting}`): a finite universe `«universe»`,
a collection `sets` of non-empty subsets of `«universe»`, and a positive integer weight function
`weight : V → ℕ`. -/
@[ext]
structure HittingSetInstance (V : Type*) where
  /-- Finite universe of vertices. -/
  «universe» : Finset V
  /-- Collection of hyperedges (non-empty subsets of `«universe»`) to be hit. -/
  sets : Finset (Finset V)
  /-- Every hyperedge is a subset of `«universe»`. -/
  sets_subset : ∀ X ∈ sets, X ⊆ «universe»
  /-- Every hyperedge is non-empty (so `«universe»` is feasible). -/
  sets_nonempty : ∀ X ∈ sets, X.Nonempty
  /-- Positive integer weight of each element. -/
  weight : V → ℕ
  /-- Every element in `«universe»` has weight at least `1`. -/
  weight_pos : ∀ v ∈ «universe», 1 ≤ weight v

/-- View a hitting-set instance `hs` as an upward-closed `MinimizationProblem V`. -/
def HittingSetInstance.toMinimizationProblem {V : Type*} [DecidableEq V]
    (hs : HittingSetInstance V) : MinimizationProblem V where
  ground := hs.«universe»
  feasible := hs.«universe».powerset.filter (fun S ↦ ∀ X ∈ hs.sets, (S ∩ X).Nonempty)
  subset_ground := fun _ hS ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  weight := fun v ↦ (hs.weight v : ℝ)
  weight_nonneg := fun _ _ ↦ Nat.cast_nonneg _
  ground_feasible := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset_self hs.«universe», fun X hX ↦ ?_⟩
    rw [Finset.inter_eq_right.mpr (hs.sets_subset X hX)]
    exact hs.sets_nonempty X hX
  upward_closed := by
    intro S hS S' hS'sub hSS'
    rw [Finset.mem_filter] at hS ⊢
    exact ⟨Finset.mem_powerset.mpr hS'sub,
      fun X hX ↦ (hS.2 X hX).mono (Finset.inter_subset_inter_right hSS')⟩

@[simp]
theorem HittingSetInstance.toMinimizationProblem_ground {V : Type*} [DecidableEq V]
    (hs : HittingSetInstance V) :
    hs.toMinimizationProblem.ground = hs.«universe» := by
  simp [HittingSetInstance.toMinimizationProblem]

@[simp]
theorem HittingSetInstance.toMinimizationProblem_weight {V : Type*} [DecidableEq V]
    (hs : HittingSetInstance V) (v : V) :
    hs.toMinimizationProblem.weight v = (hs.weight v : ℝ) := by
  simp [HittingSetInstance.toMinimizationProblem]

@[simp]
theorem HittingSetInstance.mem_toMinimizationProblem_feasible_iff {V : Type*} [DecidableEq V]
    (hs : HittingSetInstance V) {S : Finset V} :
    S ∈ hs.toMinimizationProblem.feasible ↔
      S ⊆ hs.«universe» ∧ ∀ X ∈ hs.sets, (S ∩ X).Nonempty := by
  simp [HittingSetInstance.toMinimizationProblem]

/-- Characterization of feasible subsets in the residual hitting-set instance after committing
to `D`: `T` is feasible iff `T ⊆ hs.«universe» \ D` and `T` hits every hyperedge `X ∈ hs.sets`
disjoint from `D`. -/
private lemma mem_hittingSet_deleteSet_feasible_iff {V : Type*} [DecidableEq V]
    (hs : HittingSetInstance V) {D T : Finset V} :
    T ∈ (hs.toMinimizationProblem.toOptInstance.deleteSet D).feasible ↔
      T ⊆ hs.«universe» \ D ∧ ∀ X ∈ hs.sets, Disjoint X D → (T ∩ X).Nonempty := by
  constructor
  · intro hT
    rcases mem_deleteSet_feasible_iff.mp hT with ⟨S, hS, rfl⟩
    rcases hs.mem_toMinimizationProblem_feasible_iff.mp hS with ⟨hSsub, hShit⟩
    refine ⟨Finset.sdiff_subset_sdiff hSsub (Finset.Subset.refl D), fun X hX hdisj ↦ ?_⟩
    rcases hShit X hX with ⟨u, hu⟩
    rcases Finset.mem_inter.mp hu with ⟨huS, huX⟩
    have huD : u ∉ D := Finset.disjoint_left.mp hdisj huX
    exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨huS, huD⟩, huX⟩⟩
  · rintro ⟨hTsub, hThit⟩
    let S : Finset V := T ∪ (hs.«universe» ∩ D)
    have hSfeas : S ∈ hs.toMinimizationProblem.feasible := by
      rw [hs.mem_toMinimizationProblem_feasible_iff]
      refine ⟨Finset.union_subset (hTsub.trans Finset.sdiff_subset) Finset.inter_subset_left,
        fun X hX ↦ ?_⟩
      by_cases hdisj : Disjoint X D
      · exact (hThit X hX hdisj).mono (Finset.inter_subset_inter_right Finset.subset_union_left)
      · rcases Finset.not_disjoint_iff.mp hdisj with ⟨u, huX, huD⟩
        exact ⟨u, Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hs.sets_subset X hX huX, huD⟩), huX⟩⟩
    have hSdiff : S \ D = T := by
      ext u
      simp only [S, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_right fun h' ↦ hn h'.2,
        fun huT ↦ ⟨Or.inl huT, (Finset.mem_sdiff.mp (hTsub huT)).2⟩⟩
    exact mem_deleteSet_feasible_iff.mpr ⟨S, hSfeas, hSdiff⟩

/-- Existence of a private hyperedge (`\label{sec:hitting}`, lines 714–715): if `S` is a minimal
feasible hitting set in `I.deleteSet D` and `v ∈ S`, then there exists `X ∈ hs.sets` disjoint from
`D` such that `S ∩ X = {v}`. -/
theorem exists_private_set_of_isMinimalFeasible {V : Type*} [DecidableEq V]
    (hs : HittingSetInstance V) {D S : Finset V}
    (hmin : IsMinimalFeasible (hs.toMinimizationProblem.toOptInstance.deleteSet D) S)
    {v : V} (hv : v ∈ S) :
    ∃ X ∈ hs.sets, Disjoint X D ∧ S ∩ X = {v} := by
  by_contra hno
  push Not at hno
  rcases (isMinimalFeasible_iff _ _).mp hmin with ⟨hmin_feas, hmin_er⟩
  obtain ⟨hSsub, hShits⟩ := (mem_hittingSet_deleteSet_feasible_iff hs).mp hmin_feas
  have herase_feas : S.erase v ∈ (hs.toMinimizationProblem.toOptInstance.deleteSet D).feasible := by
    rw [mem_hittingSet_deleteSet_feasible_iff]
    refine ⟨(Finset.erase_subset v S).trans hSsub, fun X hX hdisj ↦ ?_⟩
    have hne : (S ∩ X).Nonempty := hShits X hX hdisj
    have hnot_sub : ¬ (S ∩ X ⊆ {v}) := by
      intro hsub
      apply hno X hX hdisj
      apply Finset.Subset.antisymm hsub
      rcases hne with ⟨w, hw⟩
      have hwv : w = v := Finset.mem_singleton.mp (hsub hw)
      subst hwv
      exact Finset.singleton_subset_iff.mpr hw
    rcases Finset.not_subset.mp hnot_sub with ⟨u, hu_inter, hu_neq⟩
    rcases Finset.mem_inter.mp hu_inter with ⟨huS, huX⟩
    exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr
      ⟨Finset.notMem_singleton.mp hu_neq, huS⟩, huX⟩⟩
  exact hmin_er v hv herase_feas

/-- Private hyperedges chosen at the steps of a minimal-solution-avoiding `MinPlanTrace` are
pairwise distinct. -/
private lemma privateSet_injective {V : Type*} [DecidableEq V] (hs : HittingSetInstance V)
    {β approx : ℝ} {co : Bool}
    (tr : MinPlanTrace hs.toMinimizationProblem.toOptInstance β approx true co)
    {X : Fin tr.steps → Finset V}
    (hdisj : ∀ j : Fin tr.steps, Disjoint (X j) (tracePrefix tr j))
    (hpriv : ∀ j : Fin tr.steps, tr.cand j ∩ X j = {tr.elem j}) :
    Function.Injective X := by
  intro i j hEq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hmem_partial : tr.elem i ∈ tracePrefix tr j :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, rfl⟩
    have hmem_Xi : tr.elem i ∈ X i := by
      have : tr.elem i ∈ tr.cand i ∩ X i := by
        rw [hpriv i]
        exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp this).2
    rw [hEq] at hmem_Xi
    exact Finset.disjoint_left.mp (hdisj j) hmem_Xi hmem_partial
  · rfl
  · exfalso
    have hmem_partial : tr.elem j ∈ tracePrefix tr i :=
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩, rfl⟩
    have hmem_Xj : tr.elem j ∈ X j := by
      have : tr.elem j ∈ tr.cand j ∩ X j := by
        rw [hpriv j]
        exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp this).2
    rw [← hEq] at hmem_Xj
    exact Finset.disjoint_left.mp (hdisj i) hmem_Xj hmem_partial

/-- Since every element in `hs.«universe»` has integer weight at least `1`, every subset
`U ⊆ hs.«universe»` has cost at least `U.card`. -/
private lemma hittingSet_card_le_cost {V : Type*} [DecidableEq V]
    (hs : HittingSetInstance V) {U : Finset V} (hU : U ⊆ hs.«universe») :
    (U.card : ℝ) ≤ cost hs.toMinimizationProblem.toOptInstance U := by
  calc
    (U.card : ℝ) = ∑ _v ∈ U, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ U, hs.toMinimizationProblem.toOptInstance.weight v := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have h1 : 1 ≤ hs.weight v := hs.weight_pos v (hU hv)
      simp only [HittingSetInstance.toMinimizationProblem_weight]
      exact_mod_cast h1
    _ = cost hs.toMinimizationProblem.toOptInstance U := rfl

/-- If `hs.sets` is non-empty, then `1 ≤ opt(I)`. -/
private lemma hittingSet_opt_ge_one {V : Type*} [DecidableEq V]
    (hs : HittingSetInstance V) (hsets : hs.sets.Nonempty) :
    1 ≤ optMin hs.toMinimizationProblem.toOptInstance := by
  let I := hs.toMinimizationProblem.toOptInstance
  obtain ⟨S_opt, hS_opt, hopt_eq⟩ :=
    exists_optMin I ⟨hs.toMinimizationProblem.ground, hs.toMinimizationProblem.ground_feasible⟩
  rcases hs.mem_toMinimizationProblem_feasible_iff.mp hS_opt with ⟨hSopt_sub, hSopt_hit⟩
  rcases hsets with ⟨X₀, hX₀⟩
  rcases hSopt_hit X₀ hX₀ with ⟨v₀, hv₀⟩
  have hv₀S : v₀ ∈ S_opt := (Finset.mem_inter.mp hv₀).1
  have h1 : (1 : ℝ) ≤ cost I {v₀} := by
    have h' := hittingSet_card_le_cost hs (Finset.singleton_subset_iff.mpr (hSopt_sub hv₀S))
    rw [Finset.card_singleton, Nat.cast_one] at h'
    exact h'
  have hle : cost I {v₀} ≤ cost I S_opt :=
    cost_le_cost_of_subset I (I.subset_ground S_opt hS_opt) (Finset.singleton_subset_iff.mpr hv₀S)
  linarith [hopt_eq]

/-- **Lemma 2** (`\label{lem:sunflower}`, Erdős–Rado sunflower lemma): any `d`-uniform family
`ℱ` of cardinality strictly greater than `d! * (k - 1) ^ d` (`k ≥ 1`) contains a sunflower `𝒮`
of `k` sets with common pairwise intersection `Y`. -/
private lemma exists_sunflower_of_card_gt {V : Type*} [DecidableEq V]
    (d k : ℕ) (hk : 1 ≤ k) (ℱ : Finset (Finset V))
    (hunif : ∀ A ∈ ℱ, A.card = d)
    (hcard : d.factorial * (k - 1) ^ d < ℱ.card) :
    ∃ 𝒮 ⊆ ℱ, 𝒮.card = k ∧ ∃ Y : Finset V, ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → A ∩ B = Y := by
  induction d generalizing ℱ with
  | zero =>
    simp only [Nat.factorial_zero, pow_zero, mul_one] at hcard
    obtain ⟨A, hA, B, hB, hne⟩ := Finset.one_lt_card.mp hcard
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (hunif A hA)
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (hunif B hB)
    exact (hne (hA0.trans hB0.symm)).elim
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · have hne : ℱ.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hcard)
      obtain ⟨A, hA⟩ := hne
      refine ⟨{A}, Finset.singleton_subset_iff.mpr hA, Finset.card_singleton A, ∅, ?_⟩
      intro B hB C hC hBC
      rw [Finset.mem_singleton.mp hB, Finset.mem_singleton.mp hC] at hBC
      exact (hBC rfl).elim
    · let disjFams := ℱ.powerset.filter fun ℳ ↦
        ∀ A ∈ ℳ, ∀ B ∈ ℳ, A ≠ B → Disjoint A B
      have hEmpty : (∅ : Finset (Finset V)) ∈ disjFams := by
        simp [disjFams]
      obtain ⟨ℳ, hℳ_mem, hℳ_max⟩ := Finset.exists_max_image disjFams Finset.card ⟨∅, hEmpty⟩
      have hℳ_sub : ℳ ⊆ ℱ := Finset.mem_powerset.mp (Finset.mem_filter.mp hℳ_mem).1
      have hℳ_disj : ∀ A ∈ ℳ, ∀ B ∈ ℳ, A ≠ B → Disjoint A B := (Finset.mem_filter.mp hℳ_mem).2
      by_cases hℳ_card : k ≤ ℳ.card
      · obtain ⟨𝒮, h𝒮_sub, h𝒮_card⟩ := Finset.exists_subset_card_eq hℳ_card
        refine ⟨𝒮, h𝒮_sub.trans hℳ_sub, h𝒮_card, ∅, fun A hA B hB hne ↦ ?_⟩
        exact Finset.disjoint_iff_inter_eq_empty.mp (hℳ_disj A (h𝒮_sub hA) B (h𝒮_sub hB) hne)
      · have hℳ_lt : ℳ.card ≤ k - 1 := by omega
        let U : Finset V := ℳ.biUnion id
        have hU_card : U.card ≤ (k - 1) * (d + 1) := by
          calc
            U.card ≤ ∑ B ∈ ℳ, B.card := Finset.card_biUnion_le
            _ = ∑ _B ∈ ℳ, (d + 1) := Finset.sum_congr rfl fun B hB ↦ hunif B (hℳ_sub hB)
            _ = ℳ.card * (d + 1) := by simp
            _ ≤ (k - 1) * (d + 1) := Nat.mul_le_mul_right _ hℳ_lt
        have hinter_ℳ : ∀ A ∈ ℱ, ∃ B ∈ ℳ, (A ∩ B).Nonempty := by
          intro A hA
          by_cases hAℳ : A ∈ ℳ
          · have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hunif A hA]; omega)
            exact ⟨A, hAℳ, by simpa using hAne⟩
          · by_contra hno
            push Not at hno
            have hins : insert A ℳ ∈ disjFams := by
              rw [Finset.mem_filter, Finset.mem_powerset]
              refine ⟨Finset.insert_subset hA hℳ_sub, fun X hX Y hY hXY ↦ ?_⟩
              simp only [Finset.mem_insert] at hX hY
              rcases hX with rfl | hXℳ <;> rcases hY with rfl | hYℳ
              · exact (hXY rfl).elim
              · exact Finset.disjoint_iff_inter_eq_empty.mpr (hno Y hYℳ)
              · exact (Finset.disjoint_iff_inter_eq_empty.mpr (hno X hXℳ)).symm
              · exact hℳ_disj X hXℳ Y hYℳ hXY
            have hle := hℳ_max (insert A ℳ) hins
            rw [Finset.card_insert_of_notMem hAℳ] at hle
            omega
        have hℱ_sub : ℱ ⊆ U.biUnion (fun x ↦ ℱ.filter (fun A ↦ x ∈ A)) := by
          intro A hA
          obtain ⟨B, hBℳ, x, hx⟩ := hinter_ℳ A hA
          rw [Finset.mem_inter] at hx
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨B, hBℳ, hx.2⟩,
            Finset.mem_filter.mpr ⟨hA, hx.1⟩⟩
        have hex_x : ∃ x ∈ U, d.factorial * (k - 1) ^ d < (ℱ.filter (fun A ↦ x ∈ A)).card := by
          by_contra hno
          push Not at hno
          have hℱ_le : ℱ.card ≤ (d + 1).factorial * (k - 1) ^ (d + 1) := by
            calc
              ℱ.card ≤ (U.biUnion (fun x ↦ ℱ.filter (fun A ↦ x ∈ A))).card :=
                Finset.card_le_card hℱ_sub
              _ ≤ ∑ x ∈ U, (ℱ.filter (fun A ↦ x ∈ A)).card := Finset.card_biUnion_le
              _ ≤ ∑ _x ∈ U, (d.factorial * (k - 1) ^ d) := Finset.sum_le_sum hno
              _ = U.card * (d.factorial * (k - 1) ^ d) := by simp
              _ ≤ ((k - 1) * (d + 1)) * (d.factorial * (k - 1) ^ d) :=
                Nat.mul_le_mul_right _ hU_card
              _ = (d + 1).factorial * (k - 1) ^ (d + 1) := by
                rw [Nat.factorial_succ, pow_succ]
                ring
          omega
        obtain ⟨x, _, hx_gt⟩ := hex_x
        let ℱx := ℱ.filter (fun A ↦ x ∈ A)
        let ℱ' := ℱx.image (fun A ↦ A.erase x)
        have hinj_erase : Set.InjOn (fun A : Finset V ↦ A.erase x) (ℱx : Set (Finset V)) := by
          intro A hA B hB hEq
          have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
          have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
          dsimp only at hEq
          rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, hEq]
        have hℱ'_card : d.factorial * (k - 1) ^ d < ℱ'.card := by
          rwa [Finset.card_image_of_injOn hinj_erase]
        have hℱ'_unif : ∀ A' ∈ ℱ', A'.card = d := by
          intro A' hA'
          rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
          have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
          have hAcard : A.card = d + 1 := hunif A (Finset.mem_filter.mp hA).1
          rw [Finset.card_erase_of_mem hxA, hAcard]
          rfl
        obtain ⟨𝒮', h𝒮'_sub, h𝒮'_card, Y', hY'⟩ := ih ℱ' hℱ'_unif hℱ'_card
        let 𝒮 := 𝒮'.image (insert x)
        have h𝒮_sub : 𝒮 ⊆ ℱ := by
          intro A hA
          rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
          rcases Finset.mem_image.mp (h𝒮'_sub hA') with ⟨B, hB, rfl⟩
          rw [Finset.insert_erase (Finset.mem_filter.mp hB).2]
          exact (Finset.mem_filter.mp hB).1
        have hinj_ins : Set.InjOn (insert x) (𝒮' : Set (Finset V)) := by
          intro A' hA' B' hB' hEq
          rcases Finset.mem_image.mp (h𝒮'_sub hA') with ⟨A, _, rfl⟩
          rcases Finset.mem_image.mp (h𝒮'_sub hB') with ⟨B, _, rfl⟩
          have hxA' : x ∉ A.erase x := Finset.notMem_erase x A
          have hxB' : x ∉ B.erase x := Finset.notMem_erase x B
          have h := congr_arg (fun S ↦ S.erase x) hEq
          simpa [Finset.erase_insert hxA', Finset.erase_insert hxB'] using h
        have h𝒮_card : 𝒮.card = k := by
          rw [Finset.card_image_of_injOn hinj_ins, h𝒮'_card]
        refine ⟨𝒮, h𝒮_sub, h𝒮_card, insert x Y', fun A hA B hB hne ↦ ?_⟩
        rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
        rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
        have hne' : A' ≠ B' := fun h ↦ hne (congr_arg (insert x) h)
        have hAB' : A' ∩ B' = Y' := hY' A' hA' B' hB' hne'
        rw [← hAB']
        ext v
        simp only [Finset.mem_inter, Finset.mem_insert]
        tauto

/-- **Claim 4.1 (`\label{cl:step-a}`)**: on a `d`-uniform hitting-set instance with positive
integer weights, any `α`-approximate present-biased agent avoiding superfluous solutions takes
at most `d! * ((α / β) * opt(I)) ^ d` steps. -/
theorem dHittingSet_steps_le_sunflower_bound {V : Type*} [DecidableEq V]
    (hs : HittingSetInstance V) {β approx : ℝ} {d : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx)
    (hunif : ∀ X ∈ hs.sets, X.card = d)
    (tr : MinPlanTrace hs.toMinimizationProblem.toOptInstance β approx true false) :
    (tr.steps : ℝ) ≤
      (d.factorial : ℝ) * ((approx / β) * optMin hs.toMinimizationProblem.toOptInstance) ^ d := by
  let I := hs.toMinimizationProblem.toOptInstance
  let opt := optMin I
  by_contra hgt_real
  push Not at hgt_real
  have hα0 : 0 ≤ approx := by linarith
  have hopt0 : 0 ≤ opt := optMin_nonneg I
  have hratio0 : 0 ≤ (approx / β) * opt := mul_nonneg (div_nonneg hα0 (le_of_lt hβ0)) hopt0
  let k : ℕ := Nat.floor ((approx / β) * opt) + 1
  have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (approx / β) * opt := by
    have hk_eq : k - 1 = Nat.floor ((approx / β) * opt) := Nat.add_sub_cancel _ 1
    rw [hk_eq]
    exact Nat.floor_le hratio0
  have hlt_k : (approx / β) * opt < (k : ℝ) := by
    simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((approx / β) * opt)
  have hnat_gt : d.factorial * (k - 1) ^ d < tr.steps := by
    have hpow : ((k - 1 : ℕ) : ℝ) ^ d ≤ ((approx / β) * opt) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk1_le d
    have hprod : ((d.factorial * (k - 1) ^ d : ℕ) : ℝ) < (tr.steps : ℝ) := by
      calc
        ((d.factorial * (k - 1) ^ d : ℕ) : ℝ)
            = (d.factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ d := by push_cast; rfl
        _ ≤ (d.factorial : ℝ) * ((approx / β) * opt) ^ d :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ < (tr.steps : ℝ) := hgt_real
    exact Nat.cast_lt.mp hprod
  have hex_priv : ∀ j : Fin tr.steps,
      ∃ X ∈ hs.sets, Disjoint X (tracePrefix tr j) ∧ tr.cand j ∩ X = {tr.elem j} :=
    fun j ↦ exists_private_set_of_isMinimalFeasible hs (tr.minimal_if rfl j) (tr.elem_mem_cand j)
  choose X hX_mem hX_disj hX_priv using hex_priv
  have hX_inj : Function.Injective X := privateSet_injective hs tr hX_disj hX_priv
  let ℱ : Finset (Finset V) := Finset.univ.image X
  have hℱ_card : ℱ.card = tr.steps := by
    rw [Finset.card_image_of_injective _ hX_inj, Finset.card_fin]
  have hℱ_unif : ∀ A ∈ ℱ, A.card = d := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨j, _, rfl⟩
    exact hunif (X j) (hX_mem j)
  obtain ⟨𝒮, h𝒮_sub, h𝒮_card, Y, hY⟩ :=
    exists_sunflower_of_card_gt d k (Nat.succ_le_succ (Nat.zero_le _)) ℱ hℱ_unif
      (by rw [hℱ_card]; exact hnat_gt)
  have hsteps_pos : 0 < tr.steps := Nat.lt_of_le_of_lt (Nat.zero_le _) hnat_gt
  have hopt_ge_one : 1 ≤ opt :=
    hittingSet_opt_ge_one hs ⟨X ⟨0, hsteps_pos⟩, hX_mem ⟨0, hsteps_pos⟩⟩
  have hk_ge_two : 2 ≤ k := by
    have h1 : 1 ≤ approx / β := (one_le_div hβ0).mpr (by linarith)
    have h2 : ((1 : ℕ) : ℝ) ≤ (approx / β) * opt := by push_cast; nlinarith
    have h3 : 1 ≤ Nat.floor ((approx / β) * opt) := Nat.le_floor h2
    omega
  let J : Finset (Fin tr.steps) := Finset.univ.filter (fun j ↦ X j ∈ 𝒮)
  have hJ_image : J.image X = 𝒮 := by
    ext A
    simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hj, hEq⟩ ↦ hEq ▸ hj, fun hA ↦ ?_⟩
    rcases Finset.mem_image.mp (h𝒮_sub hA) with ⟨j, _, rfl⟩
    exact ⟨j, hA, rfl⟩
  have hJ_card : J.card = k := by
    rw [← h𝒮_card, ← hJ_image, Finset.card_image_of_injective _ hX_inj]
  have hY_ne : Y.Nonempty := by
    by_contra hY_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hY_empty
    obtain ⟨S_opt, hS_opt, hopt_eq⟩ :=
      exists_optMin I ⟨hs.toMinimizationProblem.ground, hs.toMinimizationProblem.ground_feasible⟩
    rcases hs.mem_toMinimizationProblem_feasible_iff.mp hS_opt with ⟨hSopt_sub, hSopt_hit⟩
    have hhit_each : ∀ j ∈ J, ∃ w ∈ S_opt, w ∈ X j := by
      intro j _
      rcases hSopt_hit (X j) (hX_mem j) with ⟨w, hw⟩
      exact ⟨w, (Finset.mem_inter.mp hw).1, (Finset.mem_inter.mp hw).2⟩
    choose w hwS hwX using hhit_each
    let W : Finset V := J.attach.image (fun p ↦ w p.1 p.2)
    have hw_inj : Function.Injective (fun p : {j // j ∈ J} ↦ w p.1 p.2) := by
      intro p q hEq
      dsimp only at hEq
      by_contra hpq
      have hpq_val : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
      have hXp : X p.1 ∈ 𝒮 := (Finset.mem_filter.mp p.2).2
      have hXq : X q.1 ∈ 𝒮 := (Finset.mem_filter.mp q.2).2
      have hXneq : X p.1 ≠ X q.1 := fun h ↦ hpq_val (hX_inj h)
      have hmem_inter : w p.1 p.2 ∈ X p.1 ∩ X q.1 :=
        Finset.mem_inter.mpr ⟨hwX p.1 p.2, hEq ▸ hwX q.1 q.2⟩
      rw [hY (X p.1) hXp (X q.1) hXq hXneq, hY_empty] at hmem_inter
      exact Finset.notMem_empty _ hmem_inter
    have hW_card : W.card = k := by
      rw [Finset.card_image_of_injective _ hw_inj, Finset.card_attach, hJ_card]
    have hW_sub : W ⊆ S_opt := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩
      exact hwS p.1 p.2
    have hcost_ge_k : (k : ℝ) ≤ opt := by
      calc
        (k : ℝ) = (W.card : ℝ) := by rw [hW_card]
        _ ≤ cost I W := hittingSet_card_le_cost hs (hW_sub.trans hSopt_sub)
        _ ≤ cost I S_opt := cost_le_cost_of_subset I (I.subset_ground S_opt hS_opt) hW_sub
        _ = opt := hopt_eq
    have h1 : 1 ≤ approx / β := (one_le_div hβ0).mpr (by linarith)
    nlinarith
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
  let j₁ : Fin tr.steps := J.min' hJ_ne
  have hj₁_mem : j₁ ∈ J := Finset.min'_mem J hJ_ne
  have hJ_erase_ne : (J.erase j₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hj₁_mem, hJ_card]
    omega
  rcases hJ_erase_ne with ⟨j₂, hj₂_erase⟩
  have hj₂_ne : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂_erase).1
  have hj₂_mem : j₂ ∈ J := (Finset.mem_erase.mp hj₂_erase).2
  have hj₁_lt_j₂ : j₁ < j₂ :=
    lt_of_le_of_ne (Finset.min'_le J j₂ hj₂_mem) hj₂_ne.symm
  have hXj₁_mem : X j₁ ∈ 𝒮 := (Finset.mem_filter.mp hj₁_mem).2
  have hXj₂_mem : X j₂ ∈ 𝒮 := (Finset.mem_filter.mp hj₂_mem).2
  have hX₁_ne_X₂ : X j₁ ≠ X j₂ := fun h ↦ hj₂_ne (hX_inj h).symm
  have hY_eq_inter : X j₁ ∩ X j₂ = Y := hY (X j₁) hXj₁_mem (X j₂) hXj₂_mem hX₁_ne_X₂
  have helem₁_not_X₂ : tr.elem j₁ ∉ X j₂ := by
    have hmem_partial : tr.elem j₁ ∈ tracePrefix tr j₂ :=
      Finset.mem_image.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁_lt_j₂⟩, rfl⟩
    exact Finset.disjoint_right.mp (hX_disj j₂) hmem_partial
  have helem₁_not_Y : tr.elem j₁ ∉ Y := by
    rw [← hY_eq_inter, Finset.mem_inter]
    exact fun h ↦ helem₁_not_X₂ h.2
  have hcand₁_disj_Y : Disjoint (tr.cand j₁) Y := by
    rw [Finset.disjoint_left]
    intro y hy_cand hy_Y
    have hy_X₁ : y ∈ X j₁ := (Finset.mem_inter.mp (hY_eq_inter.symm ▸ hy_Y)).1
    have hy_inter : y ∈ tr.cand j₁ ∩ X j₁ := Finset.mem_inter.mpr ⟨hy_cand, hy_X₁⟩
    rw [hX_priv j₁, Finset.mem_singleton] at hy_inter
    subst hy_inter
    exact helem₁_not_Y hy_Y
  have hcand₁_hits_J : ∀ j ∈ J, ∃ u ∈ tr.cand j₁, u ∈ X j \ Y := by
    intro j hj
    have hj₁_le : j₁ ≤ j := Finset.min'_le J j hj
    have hpartial_sub : tracePrefix tr j₁ ⊆ tracePrefix tr j := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      have hi_lt : (i : ℕ) < (j₁ : ℕ) := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, lt_of_lt_of_le hi_lt hj₁_le⟩, rfl⟩
    have hdisj₁ : Disjoint (X j) (tracePrefix tr j₁) := (hX_disj j).mono_right hpartial_sub
    rcases ((mem_hittingSet_deleteSet_feasible_iff hs).mp (tr.cand_mem_feasible j₁)).2
      (X j) (hX_mem j) hdisj₁ with ⟨u, hu⟩
    rcases Finset.mem_inter.mp hu with ⟨hu_cand, hu_Xj⟩
    exact ⟨u, hu_cand, Finset.mem_sdiff.mpr
      ⟨hu_Xj, Finset.disjoint_left.mp hcand₁_disj_Y hu_cand⟩⟩
  choose u hu_cand hu_petal using hcand₁_hits_J
  let U : Finset V := J.attach.image (fun p ↦ u p.1 p.2)
  have hu_inj : Function.Injective (fun p : {j // j ∈ J} ↦ u p.1 p.2) := by
    intro p q hEq
    dsimp only at hEq
    by_contra hpq
    have hpq_val : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
    have hXp : X p.1 ∈ 𝒮 := (Finset.mem_filter.mp p.2).2
    have hXq : X q.1 ∈ 𝒮 := (Finset.mem_filter.mp q.2).2
    have hXneq : X p.1 ≠ X q.1 := fun h ↦ hpq_val (hX_inj h)
    have hp_mem := Finset.mem_sdiff.mp (hu_petal p.1 p.2)
    have hq_mem := Finset.mem_sdiff.mp (hu_petal q.1 q.2)
    have hmem_inter : u p.1 p.2 ∈ X p.1 ∩ X q.1 :=
      Finset.mem_inter.mpr ⟨hp_mem.1, hEq ▸ hq_mem.1⟩
    rw [hY (X p.1) hXp (X q.1) hXq hXneq] at hmem_inter
    exact hp_mem.2 hmem_inter
  have hU_card : U.card = k := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_attach, hJ_card]
  have hU_sub : U ⊆ tr.cand j₁ := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩
    exact hu_cand p.1 p.2
  have hcand₁_sub_U : tr.cand j₁ ⊆ hs.«universe» :=
    ((mem_hittingSet_deleteSet_feasible_iff hs).mp (tr.cand_mem_feasible j₁)).1.trans
      Finset.sdiff_subset
  have hcand₁_cost_ge : (k : ℝ) ≤ cost (I.deleteSet (tracePrefix tr j₁)) (tr.cand j₁) := by
    calc
      (k : ℝ) = (U.card : ℝ) := by rw [hU_card]
      _ ≤ cost I U := hittingSet_card_le_cost hs (hU_sub.trans hcand₁_sub_U)
      _ ≤ cost I (tr.cand j₁) := cost_le_cost_of_subset I hcand₁_sub_U hU_sub
      _ = cost (I.deleteSet (tracePrefix tr j₁)) (tr.cand j₁) := rfl
  have hcand₁_cost_le :
      cost (I.deleteSet (tracePrefix tr j₁)) (tr.cand j₁) ≤ (approx / β) * opt := by
    have hstep := step_cost_le (I.deleteSet (tracePrefix tr j₁)) hβ0 hβ1 hα
      (tr.cand_mem_feasible j₁)
      (fun S hSmin ↦ tr.cand_approx j₁ S ((isMinimalFeasible_iff _ S).mp hSmin).1
        (fun _ ↦ hSmin) (fun h ↦ Bool.noConfusion h))
    have hopt_le : optMin (I.deleteSet (tracePrefix tr j₁)) ≤ opt :=
      optMin_deleteSet_le I (tracePrefix tr j₁)
    calc
      cost (I.deleteSet (tracePrefix tr j₁)) (tr.cand j₁)
          ≤ (approx / β) * optMin (I.deleteSet (tracePrefix tr j₁)) := hstep
      _ ≤ (approx / β) * opt :=
        mul_le_mul_of_nonneg_left hopt_le (div_nonneg hα0 (le_of_lt hβ0))
  linarith

/-- **Theorem 8 (`\label{d-hitting}`)**: on a `d`-uniform hitting-set instance with positive
integer weights, any `α`-approximate present-biased agent avoiding superfluous solutions incurs
cost at most `α * d! * ((α / β) * opt(I)) ^ d * opt(I)`. -/
theorem dHittingSet_biased_cost_ratio_le {V : Type*} [DecidableEq V]
    (hs : HittingSetInstance V) {β approx : ℝ} {d : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx)
    (hunif : ∀ X ∈ hs.sets, X.card = d)
    (tr : MinPlanTrace hs.toMinimizationProblem.toOptInstance β approx true false) :
    cost hs.toMinimizationProblem.toOptInstance tr.solution ≤
      approx * (d.factorial : ℝ) *
        ((approx / β) * optMin hs.toMinimizationProblem.toOptInstance) ^ d *
        optMin hs.toMinimizationProblem.toOptInstance := by
  let I := hs.toMinimizationProblem.toOptInstance
  have hsteps : (tr.steps : ℝ) ≤ (d.factorial : ℝ) * ((approx / β) * optMin I) ^ d :=
    dHittingSet_steps_le_sunflower_bound hs hβ0 hβ1 hα hunif tr
  have hcost_steps : cost I tr.solution ≤ (tr.steps : ℝ) * (approx * optMin I) :=
    minPlan_cost_le_steps_mul I hβ0 hβ1 hα tr
  have hα0 : 0 ≤ approx := by linarith
  have hmul0 : 0 ≤ approx * optMin I := mul_nonneg hα0 (optMin_nonneg I)
  calc
    cost I tr.solution ≤ (tr.steps : ℝ) * (approx * optMin I) := hcost_steps
    _ ≤ ((d.factorial : ℝ) * ((approx / β) * optMin I) ^ d) * (approx * optMin I) :=
      mul_le_mul_of_nonneg_right hsteps hmul0
    _ = approx * (d.factorial : ℝ) * ((approx / β) * optMin I) ^ d * optMin I := by ring

/-- Ratio form of **Theorem 8 (`\label{d-hitting}`)**: when `hs.sets` is non-empty,
`cost(S) / opt(I) ≤ α * d! * ((α / β) * opt(I)) ^ d`. -/
theorem dHittingSet_biased_cost_ratio_le_div {V : Type*} [DecidableEq V]
    (hs : HittingSetInstance V) {β approx : ℝ} {d : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 1 ≤ approx)
    (hsets : hs.sets.Nonempty)
    (hunif : ∀ X ∈ hs.sets, X.card = d)
    (tr : MinPlanTrace hs.toMinimizationProblem.toOptInstance β approx true false) :
    cost hs.toMinimizationProblem.toOptInstance tr.solution /
        optMin hs.toMinimizationProblem.toOptInstance ≤
      approx * (d.factorial : ℝ) *
        ((approx / β) * optMin hs.toMinimizationProblem.toOptInstance) ^ d := by
  have hopt_pos : 0 < optMin hs.toMinimizationProblem.toOptInstance :=
    lt_of_lt_of_le zero_lt_one (hittingSet_opt_ge_one hs hsets)
  rw [div_le_iff₀ hopt_pos]
  exact dHittingSet_biased_cost_ratio_le hs hβ0 hβ1 hα hunif tr

/-- Non-vacuity witness for Claim 4.1 and Theorem 8: on `V = Fin 4` with 2-uniform hyperedges
`{0, 1}, {0, 2}, {0, 3}` and weights `w(0) = 10, w(1) = 100, w(2) = 100, w(3) = 1` at
`β = 1 / 2`, `α = 1`, the superfluous hitting set `{0, 3}` has smaller biased cost (`6 < 10`)
than `{0}`, yet `MinPlanTrace ... true false` admits the 1-step minimal trace choosing `{0}` of
optimal cost `10`. -/
theorem dHittingSet_trace_nonempty_example :
    ∃ (hs : HittingSetInstance (Fin 4)),
      hs.sets.Nonempty ∧
      (∀ X ∈ hs.sets, X.card = 2) ∧
      ∃ tr : MinPlanTrace hs.toMinimizationProblem.toOptInstance (1 / 2) 1 true false,
        tr.steps = 1 ∧
        tr.solution = {0} ∧
        cost hs.toMinimizationProblem.toOptInstance tr.solution = 10 ∧
        optMin hs.toMinimizationProblem.toOptInstance = 10 := by
  let hs : HittingSetInstance (Fin 4) := {
    «universe» := Finset.univ
    sets := {{0, 1}, {0, 2}, {0, 3}}
    sets_subset := fun _ _ ↦ Finset.subset_univ _
    sets_nonempty := by decide
    weight := fun v ↦ if v = 0 then 10 else if v = 3 then 1 else 100
    weight_pos := by intro v _; split_ifs <;> omega
  }
  let I := hs.toMinimizationProblem.toOptInstance
  have hw0 : I.weight 0 = 10 := by simp [I, hs]
  have hw1 : I.weight 1 = 100 := by simp [I, hs]
  have hw2 : I.weight 2 = 100 := by simp [I, hs]
  have hw3 : I.weight 3 = 1 := by simp [I, hs]
  have h0_feas : ({0} : Finset (Fin 4)) ∈ I.feasible := by
    rw [hs.mem_toMinimizationProblem_feasible_iff]
    decide
  have hEmpty_not_feas : (∅ : Finset (Fin 4)) ∉ I.feasible := by
    rw [hs.mem_toMinimizationProblem_feasible_iff]
    decide
  have hmin_class : ∀ S, IsMinimalFeasible I S → S = {0} ∨ S = {1, 2, 3} := by
    intro S hSmin
    rcases (isMinimalFeasible_iff I S).mp hSmin with ⟨hSfeas, hSer⟩
    rcases hs.mem_toMinimizationProblem_feasible_iff.mp hSfeas with ⟨_, hShit⟩
    by_cases h0 : (0 : Fin 4) ∈ S
    · left
      apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h0)
      intro v hvS
      rw [Finset.mem_singleton]
      by_contra hv0
      have her_feas : S.erase v ∈ I.feasible :=
        hs.toMinimizationProblem.upward_closed {0} h0_feas (S.erase v)
          (Finset.subset_univ _)
          (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨Ne.symm hv0, h0⟩))
      exact hSer v hvS her_feas
    · right
      have hhit : ∀ k : Fin 4, ({0, k} : Finset (Fin 4)) ∈ hs.sets → k ∈ S := by
        intro k hk
        rcases hShit {0, k} hk with ⟨u, hu⟩
        rcases Finset.mem_inter.mp hu with ⟨huS, huPair⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at huPair
        rcases huPair with rfl | rfl
        · exact absurd huS h0
        · exact huS
      have h1 : (1 : Fin 4) ∈ S := hhit 1 (by decide)
      have h2 : (2 : Fin 4) ∈ S := hhit 2 (by decide)
      have h3 : (3 : Fin 4) ∈ S := hhit 3 (by decide)
      ext v
      have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
        rcases v with ⟨_ | _ | _ | _ | n, hn⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · omega
      rcases hv with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]
  have hbc0 : biasedCost I (1 / 2) {0} = 10 := by
    rw [biasedCost_singleton, hw0]
  have hbc123 : biasedCost I (1 / 2) {1, 2, 3} = 101 := by
    have hmin3 : ∀ y ∈ ({1, 2, 3} : Finset (Fin 4)), I.weight 3 ≤ I.weight y := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> linarith [hw1, hw2, hw3]
    have h3mem : (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
    have her : ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} := by decide
    have hcost12 : cost I {1, 2} = 200 := by
      rw [cost_def, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hw1, hw2]
      norm_num
    rw [biasedCost_of_isMin I (1 / 2) h3mem hmin3, her, hcost12, hw3]
    norm_num
  have hcost0 : cost I {0} = 10 := by rw [cost_singleton, hw0]
  have hcost123 : cost I {1, 2, 3} = 201 := by
    have h3mem : (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
    have her : ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} := by decide
    have hcost12 : cost I {1, 2} = 200 := by
      rw [cost_def, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hw1, hw2]
      norm_num
    have hadd := cost_erase_add I h3mem
    rw [her, hw3, hcost12] at hadd
    linarith
  have hD_empty : ∀ j : Fin 1,
      (Finset.univ.filter fun i : Fin 1 ↦ i < j).image (fun _ ↦ (0 : Fin 4)) = ∅ := by
    intro j
    simp [Fin.eq_zero j]
  let tr : MinPlanTrace I (1 / 2) 1 true false := {
    steps := 1
    elem := fun _ ↦ 0
    cand := fun _ ↦ {0}
    cand_mem_feasible := fun j ↦ by rw [hD_empty j, deleteSet_empty]; exact h0_feas
    cand_nonempty := fun _ ↦ Finset.singleton_nonempty 0
    cand_approx := fun j S _ hSmin _ ↦ by
      rw [hD_empty j, deleteSet_empty] at hSmin ⊢
      rcases hmin_class S (hSmin rfl) with rfl | rfl <;> linarith [hbc0, hbc123]
    elem_mem_cand := fun _ ↦ Finset.mem_singleton_self 0
    elem_isMin := fun _ y hy ↦ by rw [Finset.mem_singleton.mp hy]
    not_feasible_before := fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      have hflt : (Finset.univ.filter fun i : Fin 1 ↦ (i : ℕ) < 0) = ∅ := by
        ext i; simp
      simpa [hflt] using hEmpty_not_feas
    feasible_final := by
      have himg : (Finset.univ.image fun _ : Fin 1 ↦ (0 : Fin 4)) = {0} := by
        ext v; simp
      rw [himg]
      exact h0_feas
    minimal_if := fun _ j ↦ by
      dsimp only
      rw [hD_empty j, deleteSet_empty, isMinimalFeasible_iff]
      refine ⟨h0_feas, fun v hv ↦ ?_⟩
      rw [Finset.mem_singleton.mp hv, Finset.erase_singleton]
      exact hEmpty_not_feas
    consistent_if := fun h ↦ Bool.noConfusion h
  }
  have hsol : tr.solution = {0} := by
    ext v; simp [tr, eq_comm]
  have hopt : optMin I = 10 := by
    apply le_antisymm
    · exact (optMin_le_cost I h0_feas).trans (le_of_eq hcost0)
    · obtain ⟨S, hSmin, hSopt⟩ := exists_optMin_isMinimalFeasible I ⟨{0}, h0_feas⟩
      rw [← hSopt]
      rcases hmin_class S hSmin with rfl | rfl <;> linarith [hcost0, hcost123]
  refine ⟨hs, by decide, ?_, tr, rfl, hsol, ?_, hopt⟩
  · intro X hX
    simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> decide
  · rw [hsol, hcost0]

end HittingSet

end Papers.arxiv_2012_14736
