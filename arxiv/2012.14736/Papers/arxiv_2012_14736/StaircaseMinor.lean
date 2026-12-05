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

public import Papers.arxiv_2012_14736.MinimizationBounds
public import Papers.arxiv_2012_14736.StaircaseSetCover

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Staircase Minor Theorem for Present-Biased Minimization

This module formalizes the minor relation, the canonical `n`-step staircase family `J^{(n)}`, and
Theorem 2 (`\label{theo:minor}`) from Section 2.2 (`\label{subsec:worst_case}`) of Fomin,
Fraigniaud, and Golovach (`arXiv:2012.14736`), together with a counterexample showing why the
minor feasibility condition must be one-way (`→`) rather than literal `↔`; see
`StaircaseSetCover.lean` for the explicit set-cover family `I_{SC}^{(n)}`.

## Main declarations

- `IsMinor`, `IsStaircaseFamily`: minor containment and canonical `n`-step staircase family
  `J^{(n)}`.
- `minorStaircaseInstance`, `exists_staircase_minor_of_cost_ratio` (**Theorem 2**,
  `\label{theo:minor}`): any minimization instance on which a present-biased agent (`0 < β < 1`)
  incurs cost `ratio * opt(I)` (`ratio > 1`) contains a staircase minor `J^{(n)}` with `n ≥ ratio`
  on which the agent incurs the same cost ratio `ratio`.
- `exists_staircase_minor_trace_witness`: unconditional non-vacuity witness instantiating the
  hypotheses of `exists_staircase_minor_of_cost_ratio` on `I_{SC}^{(3)}` (`c = 2`, `β = 1 / 4`).
- `minorStaircase_iff_counterexample`: refutes the literal `↔` feasibility condition on
  `I_{SC}^{(3)}` with `c = 2` (positive integer weights `1, 2`) and `β = 1 / 4`.

## Source correspondence

From `Procrastination-arxiv.tex`, Section 2.2
(`\label{subsec:worst_case}`):

- Minor definition and `J^{(n)}` (lines 357–380): `IsMinor`, `IsStaircaseFamily`,
  `minorStaircase_iff_counterexample`.
- Theorem 2 (`\label{theo:minor}`, lines 384–425): `minorStaircaseInstance`,
  `exists_staircase_minor_of_cost_ratio`.

## Formalization notes

In Section 2.2 (lines 361–368), a minor `J` is defined via `Sbar ∈ J.feasible ↔ Sbar.biUnion id ∈
I.feasible`. For `I_{SC}^{(3)}` (`c = 2`, `β = 1 / 4`), any `J^{(3)}` built as in Theorem 2
fails the `←` direction on `J^{(3)}.ground` (`minorStaircase_iff_counterexample`); Theorem 2 holds
under the one-way condition `IsMinor.feasible_union` (`→`).
-/

public section

namespace Papers.arxiv_2012_14736

section StaircaseDefinitions

variable {α : Type*} [DecidableEq α]

/-- Minor relation (`\label{subsec:worst_case}`, lines 357–373): `J` on `Finset α` is a minor of
`I` on `α` if every element `A ∈ J.ground` is a subset of `I.ground` with induced weight
`J.weight A = cost I A`, and every feasible solution of `J` expands to a feasible solution of
`I`. -/
structure IsMinor (I : OptInstance α) (J : OptInstance (Finset α)) : Prop where
  /-- Elements of `J` are subsets of `I.ground`. -/
  subset_ground : ∀ A ∈ J.ground, A ⊆ I.ground
  /-- Weights in `J` are induced additively from `I`. -/
  weight_eq : ∀ A ∈ J.ground, J.weight A = cost I A
  /-- Feasible solutions of `J` expand to feasible solutions of `I`. -/
  feasible_union : ∀ Sbar ∈ J.feasible, Sbar.biUnion id ∈ I.feasible

/-- Canonical `n`-step staircase family `J^{(n)}` (lines 373–380): ground set
`{x_1, ..., x_n} ∪ {y_1, ..., y_n}` where `x_1, ..., x_n` are distinct and the feasible sets
are `{y_1}, {x_1, y_2}, ..., {x_1, ..., x_{n-1}, y_n}, {x_1, ..., x_n}`. -/
def IsStaircaseFamily {γ : Type*} [DecidableEq γ] (n : ℕ) (J : OptInstance γ)
    (x y : Fin n → γ) : Prop :=
  Function.Injective x ∧
  J.ground = (Finset.univ.image x) ∪ (Finset.univ.image y) ∧
  J.feasible =
    (Finset.univ.image fun i : Fin n ↦
      insert (y i) ((Finset.univ.filter fun j : Fin n ↦ j < i).image x)) ∪
    {Finset.univ.image x}

/-- Build the staircase minor `J^{(n)}` from an `n`-step trace `tr` on `I : MinimizationProblem α`
(proof of Theorem 2, `\label{theo:minor}`, lines 390–405). -/
noncomputable def minorStaircaseInstance (I : MinimizationProblem α) {β approx : ℝ} {av co : Bool}
    (tr : MinPlanTrace I.toOptInstance β approx av co)
    (ybar : Fin tr.steps → Finset α)
    (hybar_sub : ∀ i : Fin tr.steps, ybar i ⊆ I.ground \ tr.partialSet i) :
    OptInstance (Finset α) where
  ground := (Finset.univ.image fun i : Fin tr.steps ↦ ({tr.elem i} : Finset α)) ∪
    (Finset.univ.image ybar)
  feasible :=
    (Finset.univ.image fun i : Fin tr.steps ↦
      insert (ybar i) ((Finset.univ.filter fun j : Fin tr.steps ↦ j < i).image
        fun j ↦ ({tr.elem j} : Finset α))) ∪
    {Finset.univ.image fun j : Fin tr.steps ↦ ({tr.elem j} : Finset α)}
  subset_ground := by
    intro Sbar hSbar
    rcases Finset.mem_union.mp hSbar with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · rcases Finset.mem_image.mp hA' with ⟨j, _, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · rcases Finset.mem_singleton.mp h2 with rfl
      intro A hA
      exact Finset.mem_union_left _ hA
  weight := cost I.toOptInstance
  weight_nonneg := by
    intro A hA
    apply cost_nonneg I.toOptInstance
    rcases Finset.mem_union.mp hA with hA1 | hA2
    · rcases Finset.mem_image.mp hA1 with ⟨i, _, rfl⟩
      exact Finset.singleton_subset_iff.mpr
        (I.subset_ground _ tr.feasible_final (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · rcases Finset.mem_image.mp hA2 with ⟨i, _, rfl⟩
      exact (hybar_sub i).trans Finset.sdiff_subset

end StaircaseDefinitions

section Theorem2Proof

variable {α : Type*} [DecidableEq α]

/-- Helper: in `J = minorStaircaseInstance I tr ybar hybar_sub`, every step `k` selects
`xbar k = {tr.elem k}`. -/
private lemma minorStaircase_step_choice (I : MinimizationProblem α) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (tr : MinPlanTrace I.toOptInstance β 1 false false)
    (ybar : Fin tr.steps → Finset α)
    (hybar_mem : ∀ i : Fin tr.steps,
      ybar i ∈ (I.toOptInstance.deleteSet (tr.partialSet i)).feasible)
    (hybar_cost : ∀ i : Fin tr.steps,
      cost I.toOptInstance (ybar i) = optMin (I.toOptInstance.deleteSet (tr.partialSet i)))
    (hybar_sub : ∀ i : Fin tr.steps, ybar i ⊆ I.ground \ tr.partialSet i)
    (hybar_ne : ∀ i : Fin tr.steps, (ybar i).Nonempty)
    (k : Fin tr.steps) :
    let J := minorStaircaseInstance I tr ybar hybar_sub
    let xbar : Fin tr.steps → Finset α := fun i ↦ {tr.elem i}
    let Dk := (Finset.univ.filter fun i : Fin tr.steps ↦ i < k).image xbar
    let candk := if hk1 : (k : ℕ) + 1 < tr.steps then
        {xbar k, ybar ⟨(k : ℕ) + 1, hk1⟩}
      else {xbar k}
    candk ∈ (J.deleteSet Dk).feasible ∧
    xbar k ∈ candk ∧
    (∀ A ∈ candk, J.weight (xbar k) ≤ J.weight A) ∧
    (∀ S ∈ (J.deleteSet Dk).feasible,
      biasedCost (J.deleteSet Dk) β candk ≤ 1 * biasedCost (J.deleteSet Dk) β S) := by
  intro J xbar Dk candk
  have hxbar_inj : Function.Injective xbar :=
    fun i j hij ↦ tr.elem_injective (Finset.singleton_injective hij)
  have hx_not_y : ∀ i j : Fin tr.steps, i < j → xbar i ≠ ybar j := by
    intro i j hij hEq
    have hmem : tr.elem i ∈ ybar j := hEq ▸ Finset.mem_singleton_self (tr.elem i)
    have hnot : tr.elem i ∉ tr.partialSet j := (Finset.mem_sdiff.mp (hybar_sub j hmem)).2
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩, rfl⟩)
  have hy_not_x_of_le : ∀ i j : Fin tr.steps, i ≤ j → (j : ℕ) + 1 < tr.steps → ybar i ≠ xbar j := by
    intro i j hij hj1 hEq
    have hmem : tr.elem j ∈ ybar i := hEq.symm ▸ Finset.mem_singleton_self (tr.elem j)
    have hfeas1 := I.union_inter_feasible_of_mem_deleteSet (hybar_mem i)
    have hsub : ybar i ∪ (I.ground ∩ tr.partialSet i) ⊆ tr.partialSet (j + 1) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzY | hzD
      · rw [hEq, Finset.mem_singleton] at hzY
        subst hzY
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.lt_succ_self j⟩, rfl⟩
      · rcases Finset.mem_image.mp (Finset.mem_inter.mp hzD).2 with ⟨r, hr, rfl⟩
        have hrlt : (r : ℕ) < (j : ℕ) + 1 :=
          Nat.lt_succ_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hij)
        exact Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrlt⟩, rfl⟩
    have hfeas2 := I.upward_closed _ hfeas1 (tr.partialSet (j + 1))
      (Finset.image_subset_iff.mpr fun r _ ↦
        I.subset_ground _ tr.feasible_final (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
      hsub
    exact tr.not_feasible_before ((j : ℕ) + 1) hj1 hfeas2
  have hcandI_sub : tr.cand k ⊆ I.ground \ tr.partialSet k :=
    (I.toOptInstance.deleteSet (tr.partialSet k)).subset_ground (tr.cand k) (tr.cand_mem_feasible k)
  have hcandI_bias :
      biasedCost (I.toOptInstance.deleteSet (tr.partialSet k)) β (tr.cand k) =
        I.weight (tr.elem k) + β * cost I.toOptInstance ((tr.cand k).erase (tr.elem k)) :=
    biasedCost_of_isMin _ β (tr.elem_mem_cand k) (tr.elem_isMin k)
  have herase_mem : (tr.cand k).erase (tr.elem k) ∈
      (I.toOptInstance.deleteSet (tr.partialSet (k + 1))).feasible := by
    rcases mem_deleteSet_feasible_iff.mp (tr.cand_mem_feasible k) with ⟨S, hS, hSD⟩
    refine mem_deleteSet_feasible_iff.mpr ⟨S, hS, ?_⟩
    ext z
    rw [Finset.mem_erase, Finset.mem_sdiff, MinPlanTrace.mem_partialSet_iff]
    constructor
    · rintro ⟨hzS, hznotk1⟩
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact hznotk1 ⟨k, Nat.lt_succ_self k, rfl⟩
      · have hzSD : z ∈ S \ Finset.image tr.elem {i | i < k} :=
          Finset.mem_sdiff.mpr ⟨hzS, fun hzk ↦ by
            rcases Finset.mem_image.mp hzk with ⟨r, hr, rfl⟩
            exact hznotk1 ⟨r, Nat.lt_succ_of_lt (Finset.mem_filter.mp hr).2, rfl⟩⟩
        rw [hSD] at hzSD
        exact hzSD
    · rintro ⟨hzne, hzT⟩
      have hzSD : z ∈ S \ Finset.image tr.elem {i | i < k} := by
        rw [hSD]
        exact hzT
      rcases Finset.mem_sdiff.mp hzSD with ⟨hzS, hznotk⟩
      refine ⟨hzS, ?_⟩
      rintro ⟨r, hrlt, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hrlt with hrlt' | hreq
      · exact hznotk (Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrlt'⟩, rfl⟩)
      · exact hzne (congr_arg tr.elem (Fin.ext hreq))
  have hw_step_le : ∀ hk1 : (k : ℕ) + 1 < tr.steps,
      J.weight (xbar k) ≤ J.weight (ybar ⟨(k : ℕ) + 1, hk1⟩) := by
    intro hk1
    change cost I.toOptInstance (xbar k) ≤ cost I.toOptInstance (ybar ⟨(k : ℕ) + 1, hk1⟩)
    rw [show cost I.toOptInstance (xbar k) = I.weight (tr.elem k) from
      cost_singleton I.toOptInstance _]
    have hins_mem : insert (tr.elem k) (ybar ⟨(k : ℕ) + 1, hk1⟩) ∈
        (I.toOptInstance.deleteSet (tr.partialSet k)).feasible := by
      have h1' := I.union_inter_feasible_of_mem_deleteSet (hybar_mem ⟨(k : ℕ) + 1, hk1⟩)
      refine mem_deleteSet_feasible_iff.mpr
        ⟨ybar ⟨(k : ℕ) + 1, hk1⟩ ∪ (I.ground ∩ tr.partialSet (k + 1)), h1', ?_⟩
      ext z
      rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, MinPlanTrace.mem_partialSet_iff,
        Finset.mem_insert]
      constructor
      · rintro ⟨hzY | ⟨_, r, hrk1, rfl⟩, hznk⟩
        · exact Or.inr hzY
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hrk1 with hrlt | hreq
          · exact (hznk (Finset.mem_image.mpr
              ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrlt⟩, rfl⟩)).elim
          · exact Or.inl (congr_arg tr.elem (Fin.ext hreq))
      · rintro (rfl | hzY)
        · refine ⟨Or.inr ⟨I.subset_ground _ tr.feasible_final
            (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
            ⟨k, Nat.lt_succ_self k, rfl⟩⟩, tr.elem_notMem_partialSet k⟩
        · have hzsub := hybar_sub ⟨(k : ℕ) + 1, hk1⟩ hzY
          refine ⟨Or.inl hzY, fun hzk ↦ (Finset.mem_sdiff.mp hzsub).2 ?_⟩
          rcases Finset.mem_image.mp hzk with ⟨r, hr, rfl⟩
          exact Finset.mem_image.mpr
            ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r,
              Nat.lt_succ_of_lt (Finset.mem_filter.mp hr).2⟩, rfl⟩
    have hstep_approx := tr.cand_approx k (insert (tr.elem k) (ybar ⟨(k : ℕ) + 1, hk1⟩)) hins_mem
      (fun h ↦ Bool.noConfusion h) (fun h ↦ Bool.noConfusion h)
    change biasedCost (I.toOptInstance.deleteSet (tr.partialSet k)) β (tr.cand k) ≤
      1 * biasedCost (I.toOptInstance.deleteSet (tr.partialSet k)) β
        (insert (tr.elem k) (ybar ⟨(k : ℕ) + 1, hk1⟩)) at hstep_approx
    rw [one_mul, hcandI_bias] at hstep_approx
    obtain ⟨z₀, hz₀_ne⟩ := hybar_ne ⟨(k : ℕ) + 1, hk1⟩
    have hne_z₀ : tr.elem k ∉ ybar ⟨(k : ℕ) + 1, hk1⟩ := by
      intro hmem
      exact (Finset.mem_sdiff.mp (hybar_sub ⟨(k : ℕ) + 1, hk1⟩ hmem)).2
        (Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, Nat.lt_succ_self k⟩, rfl⟩)
    have hcost_ins : cost I.toOptInstance (insert (tr.elem k) (ybar ⟨(k : ℕ) + 1, hk1⟩)) =
        I.weight (tr.elem k) + cost I.toOptInstance (ybar ⟨(k : ℕ) + 1, hk1⟩) := by
      simp [cost_def, Finset.sum_insert hne_z₀]
    have hz₀_le_cost : I.weight z₀ ≤ cost I.toOptInstance (ybar ⟨(k : ℕ) + 1, hk1⟩) := by
      have hsub_y : ybar ⟨(k : ℕ) + 1, hk1⟩ ⊆ I.ground :=
        (hybar_sub ⟨(k : ℕ) + 1, hk1⟩).trans Finset.sdiff_subset
      have h1 : cost I.toOptInstance ({z₀} : Finset α) ≤
          cost I.toOptInstance (ybar ⟨(k : ℕ) + 1, hk1⟩) :=
        cost_le_cost_of_subset I.toOptInstance hsub_y (Finset.singleton_subset_iff.mpr hz₀_ne)
      rwa [cost_singleton] at h1
    have hbias_ins :
        biasedCost (I.toOptInstance.deleteSet (tr.partialSet k)) β
          (insert (tr.elem k) (ybar ⟨(k : ℕ) + 1, hk1⟩)) ≤
          cost I.toOptInstance (ybar ⟨(k : ℕ) + 1, hk1⟩) + β * I.weight (tr.elem k) := by
      obtain ⟨m, hm_mem, hm_min⟩ :=
        (insert (tr.elem k) (ybar ⟨(k : ℕ) + 1, hk1⟩)).exists_min_image I.weight
          ⟨tr.elem k, Finset.mem_insert_self _ _⟩
      have hm_le_cost : I.weight m ≤ cost I.toOptInstance (ybar ⟨(k : ℕ) + 1, hk1⟩) :=
        (hm_min z₀ (Finset.mem_insert_of_mem hz₀_ne)).trans hz₀_le_cost
      have herase_m : cost I.toOptInstance
          ((insert (tr.elem k) (ybar ⟨(k : ℕ) + 1, hk1⟩)).erase m) =
          cost I.toOptInstance (insert (tr.elem k) (ybar ⟨(k : ℕ) + 1, hk1⟩)) - I.weight m := by
        linarith [cost_erase_add I.toOptInstance hm_mem]
      have hm_min' : ∀ x' ∈ insert (tr.elem k) (ybar ⟨(k : ℕ) + 1, hk1⟩),
          (I.toOptInstance.deleteSet (tr.partialSet k)).weight m ≤
            (I.toOptInstance.deleteSet (tr.partialSet k)).weight x' := hm_min
      rw [biasedCost_of_isMin _ β hm_mem hm_min']
      change I.weight m + β * cost I.toOptInstance
        ((insert (tr.elem k) (ybar ⟨(k : ℕ) + 1, hk1⟩)).erase m) ≤ _
      rw [herase_m, hcost_ins]
      nlinarith
    have hopt_le : cost I.toOptInstance (ybar ⟨(k : ℕ) + 1, hk1⟩) ≤
        cost I.toOptInstance ((tr.cand k).erase (tr.elem k)) := by
      rw [hybar_cost]
      exact optMin_le_cost _ herase_mem
    nlinarith
  have hcandk_bound :
      biasedCost (J.deleteSet Dk) β candk ≤
        biasedCost (I.toOptInstance.deleteSet (tr.partialSet k)) β (tr.cand k) := by
    by_cases hk1 : (k : ℕ) + 1 < tr.steps
    · have hcandk_eq : candk = {xbar k, ybar ⟨(k : ℕ) + 1, hk1⟩} := by
        dsimp only [candk]
        split_ifs
        rfl
      have hne_xy : xbar k ≠ ybar ⟨(k : ℕ) + 1, hk1⟩ :=
        hx_not_y k ⟨(k : ℕ) + 1, hk1⟩ (Nat.lt_succ_self k)
      have hopt_le : cost I.toOptInstance (ybar ⟨(k : ℕ) + 1, hk1⟩) ≤
          cost I.toOptInstance ((tr.cand k).erase (tr.elem k)) := by
        rw [hybar_cost]
        exact optMin_le_cost _ herase_mem
      have hcandk_min : ∀ A ∈ candk, (J.deleteSet Dk).weight (xbar k) ≤
          (J.deleteSet Dk).weight A := by
        rw [hcandk_eq]
        intro A hA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · exact le_rfl
        · exact hw_step_le hk1
      rw [biasedCost_of_isMin _ β (by rw [hcandk_eq]; exact Finset.mem_insert_self _ _) hcandk_min]
      have herase_candk : candk.erase (xbar k) = {ybar ⟨(k : ℕ) + 1, hk1⟩} := by
        rw [hcandk_eq, Finset.erase_insert (Finset.notMem_singleton.mpr hne_xy)]
      change J.weight (xbar k) + β * cost J (candk.erase (xbar k)) ≤ _
      rw [herase_candk, cost_singleton]
      change cost I.toOptInstance (xbar k) + β * cost I.toOptInstance (ybar ⟨(k : ℕ) + 1, hk1⟩) ≤ _
      rw [cost_singleton, hcandI_bias]
      nlinarith
    · have hcandk_eq : candk = {xbar k} := by
        dsimp only [candk]
        split_ifs
        rfl
      rw [hcandk_eq, biasedCost_singleton]
      change cost I.toOptInstance (xbar k) ≤ _
      rw [cost_singleton, hcandI_bias]
      have herase_nonneg : 0 ≤ cost I.toOptInstance ((tr.cand k).erase (tr.elem k)) :=
        cost_nonneg I.toOptInstance
          ((Finset.erase_subset _ (tr.cand k)).trans (hcandI_sub.trans Finset.sdiff_subset))
      nlinarith
  have hbiUnion_bias : ∀ Sbar : Finset (Finset α),
      (∀ A ∈ Sbar, A.Nonempty) →
      (∀ A ∈ Sbar, ∀ B ∈ Sbar, A ≠ B → Disjoint A B) →
      Sbar.biUnion id ⊆ (I.toOptInstance.deleteSet (tr.partialSet k)).ground →
      biasedCost (I.toOptInstance.deleteSet (tr.partialSet k)) β (Sbar.biUnion id) ≤
        biasedCost (J.deleteSet Dk) β Sbar := by
    intro Sbar hne hdisj hU_sub
    by_cases hSbar : Sbar.Nonempty
    · obtain ⟨A_min, hA_min, hA_min_le⟩ := Sbar.exists_min_image J.weight hSbar
      obtain ⟨z_min, hz_min⟩ := hne A_min hA_min
      have hz_U : z_min ∈ Sbar.biUnion id :=
        Finset.mem_biUnion.mpr ⟨A_min, hA_min, hz_min⟩
      obtain ⟨u_min, hu_min, hu_min_le⟩ :=
        (Sbar.biUnion id).exists_min_image I.weight ⟨z_min, hz_U⟩
      have hcost_U_eq : cost I.toOptInstance (Sbar.biUnion id) = cost J Sbar := by
        change ∑ z ∈ Sbar.biUnion (fun A ↦ A), I.weight z = ∑ A ∈ Sbar, cost I.toOptInstance A
        simp only [cost_def]
        rw [Finset.sum_biUnion (fun A hA B hB hne' ↦ hdisj A hA B hB hne')]
      have hmin_le : I.weight u_min ≤ J.weight A_min := by
        have h1 : I.weight u_min ≤ I.weight z_min := hu_min_le z_min hz_U
        have h2 : I.weight z_min ≤ cost I.toOptInstance A_min := by
          have hsubA : A_min ⊆ I.ground :=
            (Finset.subset_biUnion_of_mem id hA_min).trans (hU_sub.trans Finset.sdiff_subset)
          have h := cost_le_cost_of_subset I.toOptInstance hsubA
            (Finset.singleton_subset_iff.mpr hz_min)
          rwa [cost_singleton] at h
        exact h1.trans h2
      have hU_erase : cost I.toOptInstance ((Sbar.biUnion id).erase u_min) =
          cost I.toOptInstance (Sbar.biUnion id) - I.weight u_min := by
        linarith [cost_erase_add I.toOptInstance hu_min]
      have hSbar_erase : cost J (Sbar.erase A_min) = cost J Sbar - J.weight A_min := by
        linarith [cost_erase_add J hA_min]
      have hu_min_le' : ∀ x' ∈ Sbar.biUnion id,
          (I.toOptInstance.deleteSet (tr.partialSet k)).weight u_min ≤
            (I.toOptInstance.deleteSet (tr.partialSet k)).weight x' := hu_min_le
      have hA_min_le' : ∀ x' ∈ Sbar,
          (J.deleteSet Dk).weight A_min ≤ (J.deleteSet Dk).weight x' := hA_min_le
      rw [biasedCost_of_isMin _ β hu_min hu_min_le', biasedCost_of_isMin _ β hA_min hA_min_le']
      change I.weight u_min + β * cost I.toOptInstance ((Sbar.biUnion id).erase u_min) ≤
        J.weight A_min + β * cost J (Sbar.erase A_min)
      rw [hU_erase, hSbar_erase, hcost_U_eq]
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSbar
      subst hSbar
      simp [biasedCost_empty]
  have hcandk_mem_J : candk ∈ (J.deleteSet Dk).feasible := by
    by_cases hk1 : (k : ℕ) + 1 < tr.steps
    · have hcandk_eq : candk = {xbar k, ybar ⟨(k : ℕ) + 1, hk1⟩} := by
        dsimp only [candk]
        split_ifs
        rfl
      let k1 : Fin tr.steps := ⟨(k : ℕ) + 1, hk1⟩
      refine mem_deleteSet_feasible_iff.mpr ⟨insert (ybar k1)
        ((Finset.univ.filter fun j : Fin tr.steps ↦ j < k1).image xbar), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k1))
      · rw [hcandk_eq]
        ext A
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hA_in, hnotD⟩
          rcases hA_in with rfl | hA_img
          · exact Or.inr rfl
          · rcases Finset.mem_image.mp hA_img with ⟨r, hr, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_filter.mp hr).2 with hrlt' | hreq
            · exact (hnotD (Finset.mem_image.mpr
                ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrlt'⟩, rfl⟩)).elim
            · exact Or.inl (congr_arg xbar (Fin.ext hreq))
        · rintro (rfl | rfl)
          · refine ⟨Or.inr (Finset.mem_image.mpr
              ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, Nat.lt_succ_self k⟩, rfl⟩), fun hD ↦ ?_⟩
            rcases Finset.mem_image.mp hD with ⟨r, hr, hreq⟩
            exact ne_of_lt (Finset.mem_filter.mp hr).2 (hxbar_inj hreq)
          · refine ⟨Or.inl rfl, fun hD ↦ ?_⟩
            rcases Finset.mem_image.mp hD with ⟨r, hr, hreq⟩
            exact hx_not_y r k1 (lt_trans (Finset.mem_filter.mp hr).2 (Nat.lt_succ_self k)) hreq
    · have hcandk_eq : candk = {xbar k} := by
        dsimp only [candk]
        split_ifs
        rfl
      refine mem_deleteSet_feasible_iff.mpr
        ⟨Finset.univ.image xbar, Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
      rw [hcandk_eq]
      ext A
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hA_in, hnotD⟩
        rcases Finset.mem_image.mp hA_in with ⟨r, _, rfl⟩
        have hge : k ≤ r := not_lt.mp fun hrlt ↦ hnotD (Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrlt⟩, rfl⟩)
        have hlt : (r : ℕ) < (k : ℕ) + 1 := Nat.lt_of_lt_of_le r.isLt (not_lt.mp hk1)
        exact congr_arg xbar (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hlt) hge))
      · rintro rfl
        refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), fun hD ↦ ?_⟩
        rcases Finset.mem_image.mp hD with ⟨r, hr, hreq⟩
        exact ne_of_lt (Finset.mem_filter.mp hr).2 (hxbar_inj hreq)
  refine ⟨hcandk_mem_J, ?_, ?_, ?_⟩
  · dsimp only [candk]
    split_ifs with hk1
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_singleton_self _
  · intro A hA
    dsimp only [candk] at hA
    split_ifs at hA with hk1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact le_rfl
      · exact hw_step_le hk1
    · rw [Finset.mem_singleton.mp hA]
  · intro Sbar hSbar_mem
    rw [one_mul]
    rcases mem_deleteSet_feasible_iff.mp hSbar_mem with ⟨Fbar, hFbar_feas, hFbar_eq⟩
    rcases Finset.mem_union.mp hFbar_feas with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      by_cases hik : i ≤ k
      · have hSbar_sing : Sbar = {ybar i} := by
          rw [← hFbar_eq]
          ext A
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton, Dk]
          constructor
          · rintro ⟨rfl | ⟨j, hj, rfl⟩, hnotD⟩
            · rfl
            · exact (hnotD ⟨j, lt_of_lt_of_le hj hik, rfl⟩).elim
          · rintro rfl
            refine ⟨Or.inl rfl, ?_⟩
            rintro ⟨r, hrlt, hreq⟩
            by_cases hir : i ≤ r
            · exact hy_not_x_of_le i r hir (by omega) hreq.symm
            · exact hx_not_y r i (not_le.mp hir) hreq
        rw [hSbar_sing, biasedCost_singleton]
        change biasedCost (J.deleteSet Dk) β candk ≤ cost I.toOptInstance (ybar i)
        have hyi_mem_k : ybar i \ tr.partialSet k ∈
            (I.toOptInstance.deleteSet (tr.partialSet k)).feasible := by
          have h1' := I.union_inter_feasible_of_mem_deleteSet (hybar_mem i)
          refine mem_deleteSet_feasible_iff.mpr
            ⟨ybar i ∪ (I.ground ∩ tr.partialSet i), h1', ?_⟩
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro ⟨hzY | ⟨_, hzi⟩, hznk⟩
            · exact ⟨hzY, hznk⟩
            · exfalso
              apply hznk
              rcases Finset.mem_image.mp hzi with ⟨r, hr, rfl⟩
              exact Finset.mem_image.mpr
                ⟨r, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ r, lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hik⟩, rfl⟩
          · rintro ⟨hzY, hznk⟩
            exact ⟨Or.inl hzY, hznk⟩
        have hstep_k := tr.cand_approx k (ybar i \ tr.partialSet k) hyi_mem_k
          (fun h ↦ Bool.noConfusion h) (fun h ↦ Bool.noConfusion h)
        rw [one_mul] at hstep_k
        have hb_le : biasedCost (I.toOptInstance.deleteSet (tr.partialSet k)) β
            (ybar i \ tr.partialSet k) ≤ cost I.toOptInstance (ybar i \ tr.partialSet k) :=
          biasedCost_le_cost_of_le_one _ (le_of_lt hβ1)
            ((I.toOptInstance.deleteSet (tr.partialSet k)).subset_ground _ hyi_mem_k)
        have hsub_le :
            cost I.toOptInstance (ybar i \ tr.partialSet k) ≤ cost I.toOptInstance (ybar i) :=
          cost_le_cost_of_subset I.toOptInstance
            ((hybar_sub i).trans Finset.sdiff_subset) Finset.sdiff_subset
        exact hcandk_bound.trans (hstep_k.trans (hb_le.trans hsub_le))
      · have hki : k < i := not_le.mp hik
        have hSbar_ne : ∀ A ∈ Sbar, A.Nonempty := by
          intro A hA
          rw [← hFbar_eq] at hA
          rcases Finset.mem_sdiff.mp hA with ⟨hA', _⟩
          simp only [Finset.mem_insert, Finset.mem_image] at hA'
          rcases hA' with rfl | ⟨j, _, rfl⟩
          · exact hybar_ne i
          · exact Finset.singleton_nonempty _
        have hSbar_disj : ∀ A ∈ Sbar, ∀ B ∈ Sbar, A ≠ B → Disjoint A B := by
          intro A hA B hB hneAB
          rw [← hFbar_eq] at hA hB
          rcases Finset.mem_sdiff.mp hA with ⟨hA', _⟩
          rcases Finset.mem_sdiff.mp hB with ⟨hB', _⟩
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and] at hA' hB'
          rcases hA' with rfl | ⟨j₁, hj₁, rfl⟩ <;> rcases hB' with rfl | ⟨j₂, hj₂, rfl⟩
          · exact (hneAB rfl).elim
          · rw [Finset.disjoint_singleton_right]
            intro hmem
            exact (Finset.mem_sdiff.mp (hybar_sub i hmem)).2
              (Finset.mem_image.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂⟩, rfl⟩)
          · rw [Finset.disjoint_singleton_left]
            intro hmem
            exact (Finset.mem_sdiff.mp (hybar_sub i hmem)).2
              (Finset.mem_image.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩, rfl⟩)
          · rw [Finset.disjoint_singleton]
            intro heq
            exact hneAB (congr_arg singleton heq)
        have hU_mem : Sbar.biUnion id ∈ (I.toOptInstance.deleteSet (tr.partialSet k)).feasible := by
          have h1' := I.union_inter_feasible_of_mem_deleteSet (hybar_mem i)
          refine mem_deleteSet_feasible_iff.mpr ⟨ybar i ∪ (I.ground ∩ tr.partialSet i), h1', ?_⟩
          ext z
          rw [← hFbar_eq, Finset.mem_biUnion]
          constructor
          · intro hz_lhs
            rcases Finset.mem_sdiff.mp hz_lhs with ⟨hz_union, hznk⟩
            rcases Finset.mem_union.mp hz_union with hzY | hz_inter
            · refine ⟨ybar i, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun hD ↦ ?_⟩, hzY⟩
              rcases Finset.mem_image.mp hD with ⟨r, hr, hreq⟩
              exact hx_not_y r i (lt_trans (Finset.mem_filter.mp hr).2 hki) hreq
            · rcases Finset.mem_image.mp (Finset.mem_inter.mp hz_inter).2 with ⟨j, hj, rfl⟩
              refine ⟨xbar j, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩,
                  rfl⟩), fun hD ↦ ?_⟩, Finset.mem_singleton_self _⟩
              rcases Finset.mem_image.mp hD with ⟨r, hr, hreq⟩
              have hrj : r = j := hxbar_inj hreq
              subst hrj
              exact hznk (Finset.mem_image.mpr
                ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2⟩, rfl⟩)
          · rintro ⟨A, hA_sdiff, hzA⟩
            rcases Finset.mem_sdiff.mp hA_sdiff with ⟨hA_in, hA_notD⟩
            simp only [id_eq] at hzA
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and] at hA_in
            rcases hA_in with rfl | ⟨j, hji, rfl⟩
            · refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hzA, fun hzk ↦ ?_⟩
              apply (Finset.mem_sdiff.mp (hybar_sub i hzA)).2
              rcases Finset.mem_image.mp hzk with ⟨r, hr, rfl⟩
              exact Finset.mem_image.mpr
                ⟨r, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ r, lt_trans (Finset.mem_filter.mp hr).2 hki⟩, rfl⟩
            · rw [Finset.mem_singleton] at hzA
              subst hzA
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨I.subset_ground _ tr.feasible_final
                  (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
                  Finset.mem_image.mpr
                    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩, rfl⟩⟩), fun hzk ↦ ?_⟩
              rcases Finset.mem_image.mp hzk with ⟨r, hr, hreq⟩
              have hrj : r = j := tr.elem_injective hreq
              subst hrj
              exact hA_notD (Finset.mem_image.mpr
                ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2⟩, rfl⟩)
        have hU_sub := (I.toOptInstance.deleteSet (tr.partialSet k)).subset_ground _ hU_mem
        have hca : biasedCost (I.toOptInstance.deleteSet (tr.partialSet k)) β (tr.cand k) ≤
            biasedCost (I.toOptInstance.deleteSet (tr.partialSet k)) β (Sbar.biUnion id) := by
          have h := tr.cand_approx k (Sbar.biUnion id) hU_mem
            (fun h ↦ Bool.noConfusion h) (fun h ↦ Bool.noConfusion h)
          rw [one_mul] at h
          exact h
        exact hcandk_bound.trans (hca.trans (hbiUnion_bias Sbar hSbar_ne hSbar_disj hU_sub))
    · rcases Finset.mem_singleton.mp h2 with rfl
      have hSbar_ne : ∀ A ∈ Sbar, A.Nonempty := by
        intro A hA
        rw [← hFbar_eq] at hA
        rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hA).1 with ⟨j, _, rfl⟩
        exact Finset.singleton_nonempty _
      have hSbar_disj : ∀ A ∈ Sbar, ∀ B ∈ Sbar, A ≠ B → Disjoint A B := by
        intro A hA B hB hneAB
        rw [← hFbar_eq] at hA hB
        rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hA).1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hB).1 with ⟨j₂, _, rfl⟩
        rw [Finset.disjoint_singleton]
        intro heq
        exact hneAB (congr_arg singleton heq)
      have hU_mem : Sbar.biUnion id ∈ (I.toOptInstance.deleteSet (tr.partialSet k)).feasible := by
        refine mem_deleteSet_feasible_iff.mpr ⟨tr.solution, tr.feasible_final, ?_⟩
        ext z
        rw [← hFbar_eq, Finset.mem_biUnion]
        constructor
        · intro hz_lhs
          rcases Finset.mem_sdiff.mp hz_lhs with ⟨hz_sol, hznk⟩
          rcases Finset.mem_image.mp hz_sol with ⟨j, _, rfl⟩
          refine ⟨xbar j, Finset.mem_sdiff.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), fun hD ↦ ?_⟩,
            Finset.mem_singleton_self _⟩
          rcases Finset.mem_image.mp hD with ⟨r, hr, hreq⟩
          have hrj : r = j := hxbar_inj hreq
          subst hrj
          exact hznk (Finset.mem_image.mpr
            ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2⟩, rfl⟩)
        · rintro ⟨A, hA_sdiff, hzA⟩
          rcases Finset.mem_sdiff.mp hA_sdiff with ⟨hA_in, hA_notD⟩
          simp only [id_eq] at hzA
          rcases Finset.mem_image.mp hA_in with ⟨j, _, rfl⟩
          rw [Finset.mem_singleton] at hzA
          subst hzA
          refine Finset.mem_sdiff.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), fun hzk ↦ ?_⟩
          rcases Finset.mem_image.mp hzk with ⟨r, hr, hreq⟩
          have hrj : r = j := tr.elem_injective hreq
          subst hrj
          exact hA_notD (Finset.mem_image.mpr
            ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2⟩, rfl⟩)
      have hU_sub := (I.toOptInstance.deleteSet (tr.partialSet k)).subset_ground _ hU_mem
      have hca : biasedCost (I.toOptInstance.deleteSet (tr.partialSet k)) β (tr.cand k) ≤
          biasedCost (I.toOptInstance.deleteSet (tr.partialSet k)) β (Sbar.biUnion id) := by
        have h := tr.cand_approx k (Sbar.biUnion id) hU_mem
          (fun h ↦ Bool.noConfusion h) (fun h ↦ Bool.noConfusion h)
        rw [one_mul] at h
        exact h
      exact hcandk_bound.trans (hca.trans (hbiUnion_bias Sbar hSbar_ne hSbar_disj hU_sub))

/-- **Theorem 2** (`\label{theo:minor}`): if a present-biased agent with parameter `β ∈ (0, 1)`
computes a solution for a minimization instance `I` with cost `ratio * opt(I)` (`1 < ratio`),
then `I` contains a staircase minor `J^{(n)}` with `n ≥ ratio` on which the present-biased agent
with parameter `β` computes a solution of cost `ratio * opt(J^{(n)})`. -/
theorem exists_staircase_minor_of_cost_ratio (I : MinimizationProblem α) {β ratio : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hratio : 1 < ratio) (hopt : 0 < optMin I.toOptInstance)
    (tr : MinPlanTrace I.toOptInstance β 1 false false)
    (hcost : cost I.toOptInstance tr.solution = ratio * optMin I.toOptInstance) :
    ∃ (n : ℕ) (J : OptInstance (Finset α)) (xbar ybar : Fin n → Finset α)
      (trJ : MinPlanTrace J β 1 false false),
      ratio ≤ (n : ℝ) ∧
      IsMinor I.toOptInstance J ∧
      IsStaircaseFamily n J xbar ybar ∧
      cost J trJ.solution = ratio * optMin J := by
  have hn_ge : ratio ≤ (tr.steps : ℝ) := by
    have h1 := minPlan_cost_ratio_le_mul_steps I.toOptInstance hβ0 hβ1 le_rfl tr hopt
    rw [hcost, mul_div_cancel_right₀ _ (ne_of_gt hopt), one_mul] at h1
    exact h1
  have hy_exists : ∀ i : Fin tr.steps,
      ∃ Y ∈ (I.toOptInstance.deleteSet (tr.partialSet i)).feasible,
        cost I.toOptInstance Y = optMin (I.toOptInstance.deleteSet (tr.partialSet i)) := by
    intro i
    apply exists_optMin
    exact ⟨tr.cand i, tr.cand_mem_feasible i⟩
  choose ybar hybar_mem hybar_cost using hy_exists
  have hybar_sub : ∀ i : Fin tr.steps, ybar i ⊆ I.ground \ tr.partialSet i :=
    fun i ↦ (I.toOptInstance.deleteSet (tr.partialSet i)).subset_ground (ybar i) (hybar_mem i)
  have hybar_ne : ∀ i : Fin tr.steps, (ybar i).Nonempty := by
    intro i
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 := I.union_inter_feasible_of_mem_deleteSet (hybar_mem i)
    rw [hempty, Finset.empty_union] at h1
    have hfeas_i : tr.partialSet i ∈ I.feasible := by
      have heq : I.ground ∩ tr.partialSet i = tr.partialSet i := by
        ext z
        simp only [Finset.mem_inter, and_iff_right_iff_imp]
        intro hz
        rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
        exact I.subset_ground _ tr.feasible_final (Finset.mem_image_of_mem _ (Finset.mem_univ r))
      rwa [heq] at h1
    exact tr.not_feasible_before i i.isLt hfeas_i
  let J := minorStaircaseInstance I tr ybar hybar_sub
  let xbar : Fin tr.steps → Finset α := fun i ↦ {tr.elem i}
  have hxbar_inj : Function.Injective xbar :=
    fun i j hij ↦ tr.elem_injective (Finset.singleton_injective hij)
  have hx_not_y : ∀ i j : Fin tr.steps, i < j → xbar i ≠ ybar j := by
    intro i j hij hEq
    have hmem : tr.elem i ∈ ybar j := hEq ▸ Finset.mem_singleton_self (tr.elem i)
    exact (Finset.mem_sdiff.mp (hybar_sub j hmem)).2
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩, rfl⟩)
  have hy_not_x_of_le : ∀ i j : Fin tr.steps, i ≤ j → (j : ℕ) + 1 < tr.steps → ybar i ≠ xbar j := by
    intro i j hij hj1 hEq
    have hmem : tr.elem j ∈ ybar i := hEq.symm ▸ Finset.mem_singleton_self (tr.elem j)
    have hfeas1 := I.union_inter_feasible_of_mem_deleteSet (hybar_mem i)
    have hsub : ybar i ∪ (I.ground ∩ tr.partialSet i) ⊆ tr.partialSet (j + 1) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzY | hzD
      · rw [hEq, Finset.mem_singleton] at hzY; subst hzY
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.lt_succ_self j⟩, rfl⟩
      · rcases Finset.mem_image.mp (Finset.mem_inter.mp hzD).2 with ⟨r, hr, rfl⟩
        exact Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr
            ⟨Finset.mem_univ r, Nat.lt_succ_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hij)⟩,
            rfl⟩
    have hfeas2 := I.upward_closed _ hfeas1 (tr.partialSet (j + 1))
      (Finset.image_subset_iff.mpr fun r _ ↦
        I.subset_ground _ tr.feasible_final (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
      hsub
    exact tr.not_feasible_before ((j : ℕ) + 1) hj1 hfeas2
  have hminor : IsMinor I.toOptInstance J := by
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_union.mp hA with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        exact Finset.singleton_subset_iff.mpr
          (I.subset_ground _ tr.feasible_final (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
        exact (hybar_sub i).trans Finset.sdiff_subset
    · intro _ _; rfl
    · intro Sbar hSbar
      rcases Finset.mem_union.mp hSbar with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        have h1' := I.union_inter_feasible_of_mem_deleteSet (hybar_mem i)
        have heqU : (insert (ybar i)
            ((Finset.univ.filter fun j : Fin tr.steps ↦ j < i).image xbar)).biUnion id =
            ybar i ∪ (I.ground ∩ tr.partialSet i) := by
          ext z
          simp only [Finset.mem_biUnion, Finset.mem_insert, id_eq, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_inter,
            MinPlanTrace.mem_partialSet_iff]
          constructor
          · rintro ⟨A, rfl | ⟨j, hj, rfl⟩, hzA⟩
            · exact Or.inl hzA
            · rw [Finset.mem_singleton] at hzA; subst hzA
              exact Or.inr ⟨I.subset_ground _ tr.feasible_final
                (Finset.mem_image_of_mem _ (Finset.mem_univ j)), ⟨j, hj, rfl⟩⟩
          · rintro (hzY | ⟨_, j, hj, rfl⟩)
            · exact ⟨ybar i, Or.inl rfl, hzY⟩
            · exact ⟨xbar j, Or.inr ⟨j, hj, rfl⟩, Finset.mem_singleton_self _⟩
        rwa [heqU]
      · rcases Finset.mem_singleton.mp h2 with rfl
        have heqU : ((Finset.univ.image xbar).biUnion id) = tr.solution := by
          ext z; simp [xbar, eq_comm]
        rw [heqU]; exact tr.feasible_final
  have hstair : IsStaircaseFamily tr.steps J xbar ybar := ⟨hxbar_inj, rfl, rfl⟩
  have hstep := fun k ↦ minorStaircase_step_choice I hβ0 hβ1 tr ybar hybar_mem hybar_cost
    hybar_sub hybar_ne k
  let trJ : MinPlanTrace J β 1 false false :=
    { steps := tr.steps
      elem := xbar
      cand := fun k ↦ if hk1 : (k : ℕ) + 1 < tr.steps then
          {xbar k, ybar ⟨(k : ℕ) + 1, hk1⟩}
        else {xbar k}
      cand_mem_feasible := fun k ↦ (hstep k).1
      cand_nonempty := fun k ↦ ⟨xbar k, (hstep k).2.1⟩
      cand_approx := fun k S hS _ _ ↦ (hstep k).2.2.2 S hS
      elem_mem_cand := fun k ↦ (hstep k).2.1
      elem_isMin := fun k ↦ (hstep k).2.2.1
      not_feasible_before := by
        intro k hk hfeas
        simp only [J, minorStaircaseInstance, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_singleton] at hfeas
        rcases hfeas with ⟨i, hi_eq⟩ | hall_eq
        · have hyi_mem : ybar i ∈
              (Finset.univ.filter fun j : Fin tr.steps ↦ (j : ℕ) < k).image xbar := by
            rw [← hi_eq]; exact Finset.mem_insert_self _ _
          rcases Finset.mem_image.mp hyi_mem with ⟨r, hr, hreq⟩
          have hrlt : (r : ℕ) < k := (Finset.mem_filter.mp hr).2
          by_cases hir : i ≤ r
          · exact hy_not_x_of_le i r hir (by omega) hreq.symm
          · exact hx_not_y r i (not_le.mp hir) hreq
        · have hxk_mem : xbar ⟨k, hk⟩ ∈
              (Finset.univ.filter fun j : Fin tr.steps ↦ (j : ℕ) < k).image xbar := by
            have hall_eq' : (Finset.univ.filter fun j : Fin tr.steps ↦ (j : ℕ) < k).image xbar =
                Finset.univ.image xbar := hall_eq
            rw [hall_eq']
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          rcases Finset.mem_image.mp hxk_mem with ⟨r, hr, hreq⟩
          have hrlt : (r : ℕ) < k := (Finset.mem_filter.mp hr).2
          have hrk : r = ⟨k, hk⟩ := hxbar_inj hreq
          subst hrk; exact Nat.lt_irrefl _ hrlt
      feasible_final := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      minimal_if := by intro h; cases h
      consistent_if := by intro h; cases h }
  have hoptJ : optMin J = optMin I.toOptInstance := by
    apply le_antisymm
    · by_cases h0 : 0 < tr.steps
      · let i₀ : Fin tr.steps := ⟨0, h0⟩
        have hy0_mem : ({ybar i₀} : Finset (Finset α)) ∈ J.feasible := by
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, ?_⟩)
          have hemp : (Finset.univ.filter fun j : Fin tr.steps ↦ j < i₀) = ∅ := by
            ext j; simp [i₀, Fin.lt_def]
          simp [hemp]
        have hD0 : tr.partialSet i₀ = ∅ := by
          ext z; simp [i₀]
        calc
          optMin J ≤ cost J ({ybar i₀} : Finset (Finset α)) := optMin_le_cost J hy0_mem
          _ = cost I.toOptInstance (ybar i₀) := cost_singleton J (ybar i₀)
          _ = optMin (I.toOptInstance.deleteSet (tr.partialSet i₀)) := hybar_cost i₀
          _ = optMin I.toOptInstance := by rw [hD0, deleteSet_empty]
      · exfalso
        have hsteps0 : tr.steps = 0 := Nat.eq_zero_of_not_pos h0
        have hsol0 : tr.solution = ∅ := by
          ext z; simp [hsteps0]
        rw [hsol0, cost_empty] at hcost
        nlinarith
    · obtain ⟨Sbar, hSbar, hSbar_eq⟩ := exists_optMin J
        ⟨Finset.univ.image xbar, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
      rw [← hSbar_eq]
      rcases Finset.mem_union.mp hSbar with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
        have hdisj : ∀ A ∈ insert (ybar i)
            ((Finset.univ.filter fun j : Fin tr.steps ↦ j < i).image xbar),
            ∀ B ∈ insert (ybar i)
              ((Finset.univ.filter fun j : Fin tr.steps ↦ j < i).image xbar),
            A ≠ B → Disjoint A B := by
          intro A hA B hB hneAB
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and] at hA hB
          rcases hA with rfl | ⟨j₁, hj₁, rfl⟩ <;> rcases hB with rfl | ⟨j₂, hj₂, rfl⟩
          · exact (hneAB rfl).elim
          · rw [Finset.disjoint_singleton_right]
            intro hmem
            exact (Finset.mem_sdiff.mp (hybar_sub i hmem)).2
              (Finset.mem_image.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂⟩, rfl⟩)
          · rw [Finset.disjoint_singleton_left]
            intro hmem
            exact (Finset.mem_sdiff.mp (hybar_sub i hmem)).2
              (Finset.mem_image.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩, rfl⟩)
          · rw [Finset.disjoint_singleton]
            intro heq; exact hneAB (congr_arg singleton heq)
        have hcost_eq : cost J (insert (ybar i)
            ((Finset.univ.filter fun j : Fin tr.steps ↦ j < i).image xbar)) =
            cost I.toOptInstance ((insert (ybar i)
              ((Finset.univ.filter fun j : Fin tr.steps ↦ j < i).image xbar)).biUnion id) := by
          change ∑ A ∈ _, cost I.toOptInstance A =
            ∑ z ∈ (insert (ybar i)
              ((Finset.univ.filter fun j : Fin tr.steps ↦ j < i).image xbar)).biUnion (fun A ↦ A),
              I.weight z
          simp only [cost_def]
          rw [Finset.sum_biUnion hdisj]
        rw [hcost_eq]
        exact optMin_le_cost I.toOptInstance (hminor.feasible_union _ hSbar)
      · rcases Finset.mem_singleton.mp h2 with rfl
        have hcost_eq : cost J (Finset.univ.image xbar) = cost I.toOptInstance tr.solution := by
          rw [tr.solution_def]
          simp only [cost_def, xbar]
          rw [Finset.sum_image (fun i _ j _ h ↦ hxbar_inj h),
            Finset.sum_image (fun i _ j _ h ↦ tr.elem_injective h)]
          exact Finset.sum_congr rfl fun j _ ↦ cost_singleton I.toOptInstance (tr.elem j)
        rw [hcost_eq]
        exact optMin_le_cost I.toOptInstance tr.feasible_final
  have hcostJ : cost J trJ.solution = ratio * optMin J := by
    have hcost_eq : cost J trJ.solution = cost I.toOptInstance tr.solution := by
      rw [trJ.solution_def, tr.solution_def]
      simp only [cost_def]
      rw [Finset.sum_image (fun i _ j _ h ↦ hxbar_inj h),
        Finset.sum_image (fun i _ j _ h ↦ tr.elem_injective h)]
      exact Finset.sum_congr rfl fun j _ ↦ cost_singleton I.toOptInstance (tr.elem j)
    rw [hcost_eq, hcost, hoptJ]
  exact ⟨tr.steps, J, xbar, ybar, trJ, hn_ge, hminor, hstair, hcostJ⟩

/-- **Counterexample to the literal `↔` minor condition** (`\label{subsec:worst_case}`,
lines 361–368): on `I = staircaseSetCover 3 2 _` (natural-number weights `1, 2 ∈ ℕ` satisfying
§2.1(iii)), a `β = 1 / 4` minimal-solution-avoiding agent constructs a `3`-step trace `tr` with
cost `3` and optimal cost `2`, and for every choice of optimal residual completions `ybar` in
`J = minorStaircaseInstance I tr ybar hybar_sub`, the subset `Sbar = J.ground` expands to
`Sbar.biUnion id ∈ I.feasible` while `Sbar ∉ J.feasible`, refuting
`Sbar ∈ J.feasible ↔ Sbar.biUnion id ∈ I.feasible`. -/
theorem minorStaircase_iff_counterexample :
    let I := staircaseSetCover 3 2 (by norm_num)
    (∀ z, ∃ w : ℕ, 1 ≤ w ∧ I.weight z = (w : ℝ)) ∧
    ∃ tr : MinPlanTrace I.toOptInstance (1 / 4) 1 true false,
      tr.steps = 3 ∧
      cost I.toOptInstance tr.solution = 3 ∧
      optMin I.toOptInstance = 2 ∧
      ∀ (ybar : Fin tr.steps → Finset (Fin 3 ⊕ Fin 3)),
        (∀ i : Fin tr.steps,
          ybar i ∈ (I.toOptInstance.deleteSet (tr.partialSet i)).feasible) →
        (∀ i : Fin tr.steps,
          cost I.toOptInstance (ybar i) = optMin (I.toOptInstance.deleteSet (tr.partialSet i))) →
        ∀ (hybar_sub : ∀ i : Fin tr.steps, ybar i ⊆ I.ground \ tr.partialSet i),
        let J := minorStaircaseInstance I tr ybar hybar_sub
        ∃ Sbar ⊆ J.ground, Sbar.biUnion id ∈ I.feasible ∧ Sbar ∉ J.feasible := by
  intro I
  have hnat : ∀ z : Fin 3 ⊕ Fin 3, ∃ w : ℕ, 1 ≤ w ∧ I.weight z = (w : ℝ) := by
    intro z
    cases z with
    | inl _ => exact ⟨1, le_rfl, by simp [I]⟩
    | inr _ => exact ⟨2, by decide, by simp [I]⟩
  obtain ⟨tr, hsteps, hcost, hopt, _⟩ := staircaseSetCover_procrastination (n := 3) (by decide)
    (c := 2) (by norm_num) (by norm_num) (β := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hnat, tr, hsteps, hcost, hopt, fun ybar hybar_mem hybar_cost hybar_sub ↦ ?_⟩
  intro J
  let i₀ : Fin tr.steps := ⟨0, by omega⟩
  let i₁ : Fin tr.steps := ⟨1, by omega⟩
  let i₂ : Fin tr.steps := ⟨2, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have hv := congr_arg Fin.val h; simp [i₀, i₁] at hv
  have hi₀₂ : i₀ ≠ i₂ := fun h ↦ by
    have hv := congr_arg Fin.val h; simp [i₀, i₂] at hv
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by
    have hv := congr_arg Fin.val h; simp [i₁, i₂] at hv
  have hw_ge_one : ∀ z : Fin 3 ⊕ Fin 3, 1 ≤ I.weight z := by
    intro z; cases z <;> simp [I]
  have huniv_tr : (Finset.univ : Finset (Fin tr.steps)) = {i₀, i₁, i₂} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hj : (j : ℕ) < 3 := by have := j.isLt; omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj2 | hj2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hj1 | hj1
      · left; exact Fin.ext (by dsimp [i₀]; omega)
      · right; left; exact Fin.ext (by dsimp [i₁]; exact hj1)
    · right; right; exact Fin.ext (by dsimp [i₂]; exact hj2)
  have hsum3 : I.weight (tr.elem i₀) + I.weight (tr.elem i₁) + I.weight (tr.elem i₂) = 3 := by
    have h := hcost
    rw [tr.cost_solution] at h
    change ∑ j : Fin tr.steps, I.weight (tr.elem j) = 3 at h
    rw [huniv_tr, Finset.sum_insert (by simp [hi₀₁, hi₀₂]),
      Finset.sum_insert (by simp [hi₁₂]), Finset.sum_singleton] at h
    linarith
  have hw_elem : ∀ i : Fin tr.steps, I.weight (tr.elem i) = 1 := by
    intro i
    have h0 := hw_ge_one (tr.elem i₀)
    have h1 := hw_ge_one (tr.elem i₁)
    have h2 := hw_ge_one (tr.elem i₂)
    have hi_mem : i ∈ ({i₀, i₁, i₂} : Finset (Fin tr.steps)) := by
      rw [← huniv_tr]; exact Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
    rcases hi_mem with rfl | rfl | rfl <;> linarith
  have h_elem_inl : ∀ i : Fin tr.steps, ∃ a : Fin 3, tr.elem i = Sum.inl a := by
    intro i
    cases h : tr.elem i with
    | inl a => exact ⟨a, rfl⟩
    | inr a =>
      have hw1 := hw_elem i
      rw [h] at hw1
      simp [I] at hw1
  obtain ⟨a₀, ha₀⟩ := h_elem_inl i₀
  obtain ⟨a₁, ha₁⟩ := h_elem_inl i₁
  have ha₀₁ : a₀ ≠ a₁ := fun h ↦
    hi₀₁ (tr.elem_injective (by rw [ha₀, ha₁, h]))
  have hD0 : tr.partialSet i₀ = ∅ := by ext z; simp [i₀]
  have hy0_feas : ybar i₀ ∈ I.feasible := by
    have h := hybar_mem i₀
    rwa [hD0, deleteSet_empty] at h
  have hcost_y0 : cost I.toOptInstance (ybar i₀) = 2 := by
    rw [hybar_cost i₀, hD0, deleteSet_empty, hopt]
  have hcost_elem : ∀ j : Fin tr.steps, cost I.toOptInstance ({tr.elem j} : Finset _) = 1 := by
    intro j
    rw [cost_singleton, hw_elem j]
  have hD2 : tr.partialSet i₂ = {tr.elem i₀, tr.elem i₁} := by
    ext z
    simp only [MinPlanTrace.mem_partialSet_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj2 : (j : ℕ) < 2 := by simpa [i₂] using hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hj1 | hj1
      · left; exact congr_arg tr.elem (Fin.ext (by dsimp [i₀]; omega))
      · right; exact congr_arg tr.elem (Fin.ext (by dsimp [i₁]; exact hj1))
    · rintro (rfl | rfl)
      · exact ⟨i₀, by simp [i₀, i₂], rfl⟩
      · exact ⟨i₁, by simp [i₁, i₂], rfl⟩
  have hcost_y2_le : cost I.toOptInstance (ybar i₂) ≤ 1 := by
    have hcomp_ne : (Finset.univ \ ({a₀, a₁} : Finset (Fin 3))).Nonempty := by
      rw [← Finset.card_pos]
      have hcard : ({a₀, a₁} : Finset (Fin 3)).card = 2 := Finset.card_pair ha₀₁
      have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 3)) {a₀, a₁}
      rw [Finset.univ_inter, Finset.card_fin, hcard] at hsdiff
      omega
    obtain ⟨a₂, ha₂_mem⟩ := hcomp_ne
    have ha₂₀ : a₂ ≠ a₀ := by
      intro h; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha₂_mem
      exact ha₂_mem.2 (Or.inl h)
    have ha₂₁ : a₂ ≠ a₁ := by
      intro h; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha₂_mem
      exact ha₂_mem.2 (Or.inr h)
    have htriple_feas :
        ({Sum.inl a₀, Sum.inl a₁, Sum.inl a₂} : Finset (Fin 3 ⊕ Fin 3)) ∈ I.feasible := by
      rw [mem_staircaseSetCover_feasible_iff]
      intro u
      have hu_mem : u ∈ ({a₀, a₁, a₂} : Finset (Fin 3)) := by
        have huniv3 : ({a₀, a₁, a₂} : Finset (Fin 3)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_insert_of_notMem (by simp [ha₀₁, ha₂₀.symm]),
            Finset.card_pair ha₂₁.symm, Fintype.card_fin]
        rw [huniv3]; exact Finset.mem_univ u
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl | rfl
      · exact Or.inl ⟨u, Finset.mem_insert_self _ _, rfl⟩
      · exact Or.inl ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
      · exact Or.inl ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)), rfl⟩
    have ha₂_mem_del : ({Sum.inl a₂} : Finset (Fin 3 ⊕ Fin 3)) ∈
        (I.toOptInstance.deleteSet (tr.partialSet i₂)).feasible := by
      refine mem_deleteSet_feasible_iff.mpr
        ⟨{Sum.inl a₀, Sum.inl a₁, Sum.inl a₂}, htriple_feas, ?_⟩
      rw [hD2, ha₀, ha₁]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact (hne (Or.inl rfl)).elim
        · exact (hne (Or.inr rfl)).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), fun h ↦ by
          rcases h with h | h
          · exact ha₂₀ (Sum.inl.inj h)
          · exact ha₂₁ (Sum.inl.inj h)⟩
    calc
      cost I.toOptInstance (ybar i₂)
          = optMin (I.toOptInstance.deleteSet (tr.partialSet i₂)) := hybar_cost i₂
      _ ≤ cost (I.toOptInstance.deleteSet (tr.partialSet i₂)) {Sum.inl a₂} :=
        optMin_le_cost _ ha₂_mem_del
      _ = 1 := by simp [I]
  have hy0_ne_elem : ∀ j : Fin tr.steps, ybar i₀ ≠ {tr.elem j} := by
    intro j hEq
    have hc1 := hcost_y0
    rw [hEq, hcost_elem j] at hc1
    norm_num at hc1
  have hy0_ne_y2 : ybar i₀ ≠ ybar i₂ := by
    intro hEq
    have hc1 := hcost_y0
    rw [hEq] at hc1
    linarith
  have hJ_union_feas : J.ground.biUnion id ∈ I.feasible := by
    have hy0_in_J : ybar i₀ ∈ J.ground :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
    have hy0_sub_union : ybar i₀ ⊆ J.ground.biUnion id := Finset.subset_biUnion_of_mem id hy0_in_J
    have hJ_sub_ground : J.ground.biUnion id ⊆ I.ground := by
      rw [Finset.biUnion_subset]
      intro A hA
      rcases Finset.mem_union.mp hA with hA1 | hA2
      · rcases Finset.mem_image.mp hA1 with ⟨j, _, rfl⟩
        exact Finset.singleton_subset_iff.mpr
          (I.subset_ground _ tr.feasible_final (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      · rcases Finset.mem_image.mp hA2 with ⟨j, _, rfl⟩
        exact (hybar_sub j).trans Finset.sdiff_subset
    exact I.upward_closed (ybar i₀) hy0_feas _ hJ_sub_ground hy0_sub_union
  have hcard_J : 4 ≤ J.ground.card := by
    let Q : Finset (Finset (Fin 3 ⊕ Fin 3)) :=
      {{tr.elem i₀}, {tr.elem i₁}, {tr.elem i₂}, ybar i₀}
    have hQ_sub : Q ⊆ J.ground := by
      intro A hA
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₁))
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₂))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
    have hQ_card : Q.card = 4 := by
      have h01 : ({tr.elem i₀} : Finset _) ≠ {tr.elem i₁} :=
        fun h ↦ hi₀₁ (tr.elem_injective (Finset.singleton_injective h))
      have h02 : ({tr.elem i₀} : Finset _) ≠ {tr.elem i₂} :=
        fun h ↦ hi₀₂ (tr.elem_injective (Finset.singleton_injective h))
      have h12 : ({tr.elem i₁} : Finset _) ≠ {tr.elem i₂} :=
        fun h ↦ hi₁₂ (tr.elem_injective (Finset.singleton_injective h))
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, (hy0_ne_elem i₀).symm]),
        Finset.card_insert_of_notMem (by simp [h12, (hy0_ne_elem i₁).symm]),
        Finset.card_insert_of_notMem (by simp [(hy0_ne_elem i₂).symm]),
        Finset.card_singleton]
    exact hQ_card ▸ Finset.card_le_card hQ_sub
  refine ⟨J.ground, Finset.Subset.refl _, hJ_union_feas, fun hfeas ↦ ?_⟩
  simp only [J, minorStaircaseInstance, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_singleton] at hfeas
  have hy0_mem_J : ybar i₀ ∈ J.ground :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
  rcases hfeas with ⟨i, hi_eq⟩ | hall_eq
  · have hi_mem : i ∈ ({i₀, i₁, i₂} : Finset (Fin tr.steps)) := by
      rw [← huniv_tr]; exact Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
    rcases hi_mem with rfl | rfl | rfl
    · have hcard_le : J.ground.card ≤ 1 := by
        dsimp only [J, minorStaircaseInstance]
        rw [← hi_eq]
        exact (Finset.card_insert_le _ _).trans (by simp [i₀, Fin.lt_def])
      omega
    · have hfilt : (Finset.univ.filter fun j : Fin tr.steps ↦ j < i₁) = {i₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.lt_def]
        constructor
        · intro hj; exact Fin.ext (by simp [i₀, i₁] at hj ⊢; omega)
        · rintro rfl; simp [i₀, i₁]
      have hcard_le : J.ground.card ≤ 2 := by
        dsimp only [J, minorStaircaseInstance]
        rw [← hi_eq, hfilt, Finset.image_singleton]
        exact (Finset.card_insert_le _ _).trans (by simp)
      omega
    · have hy0_mem_ins : ybar i₀ ∈ insert (ybar i₂)
          ((Finset.univ.filter fun j : Fin tr.steps ↦ j < i₂).image
            fun j ↦ ({tr.elem j} : Finset _)) := hi_eq ▸ hy0_mem_J
      simp only [Finset.mem_insert, Finset.mem_image] at hy0_mem_ins
      rcases hy0_mem_ins with hEq | ⟨j, _, hEq⟩
      · exact hy0_ne_y2 hEq
      · exact hy0_ne_elem j hEq.symm
  · have hy0_mem_all :
        ybar i₀ ∈ Finset.univ.image fun j : Fin tr.steps ↦ ({tr.elem j} : Finset _) :=
      hall_eq ▸ hy0_mem_J
    rcases Finset.mem_image.mp hy0_mem_all with ⟨j, _, hEq⟩
    exact hy0_ne_elem j hEq.symm

/-- Non-vacuity witness for Theorem 2 (`exists_staircase_minor_of_cost_ratio`): on
`I = staircaseSetCover 3 2 _` with `β = 1 / 4` and `approx = 1`, there exists an inconsistent
trace `tr : MinPlanTrace I.toOptInstance (1 / 4) 1 false false` with `tr.steps = 3`,
`cost = 3`, `optMin = 2`, and `cost = (3 / 2) * optMin` (`1 < 3 / 2`, `0 < optMin`). -/
theorem exists_staircase_minor_trace_witness :
    let I := staircaseSetCover 3 2 (by norm_num)
    ∃ tr : MinPlanTrace I.toOptInstance (1 / 4) 1 false false,
      tr.steps = 3 ∧
      cost I.toOptInstance tr.solution = (3 / 2 : ℝ) * optMin I.toOptInstance ∧
      0 < optMin I.toOptInstance := by
  intro I
  obtain ⟨_, _, _, hopt, _⟩ := staircaseSetCover_procrastination (n := 3) (by decide)
    (c := 2) (by norm_num) (by norm_num) (β := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  let tail : Fin 3 → Finset (Fin 3 ⊕ Fin 3) :=
    fun k ↦ (Finset.univ.filter fun j : Fin 3 ↦ k ≤ j).image Sum.inl
  have hall_feas : Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) ∈ I.feasible := by
    rw [mem_staircaseSetCover_feasible_iff]
    exact fun u ↦ Or.inl ⟨u, Finset.mem_image_of_mem _ (Finset.mem_univ u), rfl⟩
  have htail_mem : ∀ k : Fin 3,
      tail k ∈ (I.toOptInstance.deleteSet
        ((Finset.univ.filter fun i : Fin 3 ↦ i < k).image Sum.inl)).feasible := by
    intro k
    refine mem_deleteSet_feasible_iff.mpr ⟨Finset.univ.image Sum.inl, hall_feas, ?_⟩
    ext z
    simp only [tail, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨j, rfl⟩, hnot⟩
      refine ⟨j, ?_, rfl⟩
      by_contra hlt
      exact hnot ⟨j, lt_of_not_ge hlt, rfl⟩
    · rintro ⟨j, hkj, rfl⟩
      refine ⟨⟨j, rfl⟩, ?_⟩
      rintro ⟨i, hik, hreq⟩
      exact not_lt_of_ge hkj (Sum.inl.inj hreq ▸ hik)
  have hground : I.toOptInstance.ground = Finset.univ := staircaseSetCover_ground _ _ _
  have htail_bias_le : ∀ k : Fin 3,
      let Dk := (Finset.univ.filter fun i : Fin 3 ↦ i < k).image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)
      biasedCost (I.toOptInstance.deleteSet Dk) (1 / 4) (tail k) ≤ 3 / 2 := by
    intro k Dk
    have hk_mem : Sum.inl k ∈ tail k :=
      Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩
    have hk_min : ∀ y ∈ tail k,
        (I.toOptInstance.deleteSet Dk).weight (Sum.inl k) ≤
          (I.toOptInstance.deleteSet Dk).weight y := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      simp [I]
    rw [biasedCost_of_isMin _ (1 / 4) hk_mem hk_min]
    change I.weight (Sum.inl k) + (1 / 4 : ℝ) * cost I.toOptInstance ((tail k).erase (Sum.inl k)) ≤
      3 / 2
    have hsub : (tail k).erase (Sum.inl k) ⊆
        (Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)).erase (Sum.inl k) := by
      refine Finset.erase_subset_erase _ ?_
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hcard : ((tail k).erase (Sum.inl k)).card ≤ 2 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
        Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin] at h1
      exact h1
    have hcost_le : cost I.toOptInstance ((tail k).erase (Sum.inl k)) ≤ 2 := by
      rw [cost_def]
      have hsum : ∑ z ∈ (tail k).erase (Sum.inl k), I.weight z =
          ∑ _z ∈ (tail k).erase (Sum.inl k), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hz) with ⟨j, _, rfl⟩
        simp [I]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard
    have hw1 : I.weight (Sum.inl k) = 1 := by simp [I]
    linarith
  let tr : MinPlanTrace I.toOptInstance (1 / 4) 1 false false :=
    { steps := 3
      elem := Sum.inl
      cand := tail
      cand_mem_feasible := htail_mem
      cand_nonempty := fun k ↦
        ⟨Sum.inl k, Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩⟩
      cand_approx := by
        intro k Dk S hS _ _
        rw [one_mul]
        by_cases h_inr : ∃ i : Fin 3, Sum.inr i ∈ S
        · rcases h_inr with ⟨i, hiS⟩
          obtain ⟨m, hm_mem, hm_min⟩ := S.exists_min_image I.weight ⟨Sum.inr i, hiS⟩
          have hm_min' : ∀ y ∈ S,
              (I.toOptInstance.deleteSet Dk).weight m ≤
                (I.toOptInstance.deleteSet Dk).weight y := hm_min
          rw [biasedCost_of_isMin _ (1 / 4) hm_mem hm_min']
          change _ ≤ I.weight m + (1 / 4 : ℝ) * cost I.toOptInstance (S.erase m)
          have h32 :
              (3 / 2 : ℝ) ≤ I.weight m + (1 / 4 : ℝ) * cost I.toOptInstance (S.erase m) := by
            by_cases hmeq : m = Sum.inr i
            · subst hmeq
              have hnn : 0 ≤ cost I.toOptInstance (S.erase (Sum.inr i)) :=
                cost_nonneg I.toOptInstance (by rw [hground]; exact Finset.subset_univ _)
              have hw : I.weight (Sum.inr i) = 2 := by simp [I]
              linarith
            · have hm1 : 1 ≤ I.weight m := by cases m <;> simp [I]
              have hi_er : Sum.inr i ∈ S.erase m := Finset.mem_erase.mpr ⟨Ne.symm hmeq, hiS⟩
              have h2 : 2 ≤ cost I.toOptInstance (S.erase m) := by
                have h := cost_le_cost_of_subset I.toOptInstance
                  (by rw [hground]; exact Finset.subset_univ _)
                  (Finset.singleton_subset_iff.mpr hi_er)
                rw [cost_singleton] at h
                simpa [I] using h
              linarith
          exact (htail_bias_le k).trans h32
        · push Not at h_inr
          rcases mem_deleteSet_feasible_iff.mp hS with ⟨F, hF, hFD⟩
          rw [mem_staircaseSetCover_feasible_iff] at hF
          have htail_sub : tail k ⊆ S := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
            have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
            rcases hF j with ⟨i, hiF, rfl⟩ | ⟨i, hiF, _⟩
            · rw [← hFD]
              refine Finset.mem_sdiff.mpr ⟨hiF, fun hiD ↦ ?_⟩
              rcases Finset.mem_image.mp hiD with ⟨r, hr, hreq⟩
              exact not_lt_of_ge hkj (Sum.inl.inj hreq ▸ (Finset.mem_filter.mp hr).2)
            · exfalso
              apply h_inr i
              rw [← hFD]
              refine Finset.mem_sdiff.mpr ⟨hiF, fun hiD ↦ ?_⟩
              rcases Finset.mem_image.mp hiD with ⟨r, _, hreq⟩
              cases hreq
          have hk_mem_tail : Sum.inl k ∈ tail k :=
            Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩
          have hk_min_all : ∀ y : Fin 3 ⊕ Fin 3,
              (I.toOptInstance.deleteSet Dk).weight (Sum.inl k) ≤
                (I.toOptInstance.deleteSet Dk).weight y := by
            intro y; cases y <;> simp [I]
          rw [biasedCost_of_isMin _ (1 / 4) hk_mem_tail (fun y _ ↦ hk_min_all y),
            biasedCost_of_isMin _ (1 / 4) (htail_sub hk_mem_tail) (fun y _ ↦ hk_min_all y)]
          have hsub_er : (tail k).erase (Sum.inl k) ⊆ S.erase (Sum.inl k) :=
            Finset.erase_subset_erase _ htail_sub
          have hle_er := cost_le_cost_of_subset I.toOptInstance
            (by rw [hground]; exact Finset.subset_univ _) hsub_er
          change I.weight (Sum.inl k) +
              (1 / 4 : ℝ) * cost I.toOptInstance ((tail k).erase (Sum.inl k)) ≤
            I.weight (Sum.inl k) + (1 / 4 : ℝ) * cost I.toOptInstance (S.erase (Sum.inl k))
          linarith
      elem_mem_cand := fun k ↦
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩
      elem_isMin := fun k y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        simp [I]
      not_feasible_before := by
        intro k hk hfeas
        rw [mem_staircaseSetCover_feasible_iff] at hfeas
        rcases hfeas ⟨k, hk⟩ with ⟨i, hi, heq⟩ | ⟨i, hi, _⟩
        · rcases Finset.mem_image.mp hi with ⟨r, hr, hreq⟩
          have hri : r = i := Sum.inl.inj hreq
          subst hri
          subst heq
          exact Nat.lt_irrefl k (Finset.mem_filter.mp hr).2
        · rcases Finset.mem_image.mp hi with ⟨r, _, hreq⟩
          cases hreq
      feasible_final := hall_feas
      minimal_if := by intro h; cases h
      consistent_if := by intro h; cases h }
  have hcost_tr : cost I.toOptInstance tr.solution = 3 := by
    rw [tr.cost_solution]
    change ∑ x : Fin 3, I.weight (Sum.inl x) = 3
    simp [I]
  exact ⟨tr, rfl, by rw [hcost_tr, hopt]; norm_num, by linarith⟩

end Theorem2Proof

end Papers.arxiv_2012_14736
