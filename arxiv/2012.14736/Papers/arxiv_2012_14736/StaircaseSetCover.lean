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
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2012_14736.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Staircase Set-Cover Procrastination Lower Bound

This module formalizes the explicit set-cover family `I_{SC}^{(n)}` from Section 2.2
(`\label{subsec:worst_case}`, lines 291–297) of Fomin, Fraigniaud, and Golovach
(`arXiv:2012.14736`):

- `staircaseSetCover`: `2n` subsets of `Fin n` consisting of singletons `x_i = {i}` of weight `1`
  and suffixes `y_i = {j | i ≤ j}` of weight `c ≥ 0`.
- `staircaseSetCover_procrastination`: when `n ≥ 1`, `c > 1`, `0 < β < 1`, and `1 + β * c < c`, a
  minimal-solution-avoiding present-biased agent constructs `{x_0, ..., x_{n-1}}` of cost `n`,
  incurring cost ratio `n / c` for `c ≤ n`.
- `staircaseSetCover_consistent_trace_nonempty`: explicit non-vacuity witness for consistent
  minimal planning (`avoidSuperfluous = true`, `consistent = true`) on `I_{SC}^{(20)}`.

## Main declarations

- `staircaseSetCover`
- `staircaseSetCover_procrastination`
- `staircaseSetCover_consistent_trace_nonempty`

## Source correspondence

From `Procrastination-arxiv.tex`, Section 2.2
(`\label{subsec:worst_case}`, lines 291–297):

- Instance `I_{SC}^{(n)}`: `staircaseSetCover`, `staircaseSetCover_procrastination`,
  `staircaseSetCover_consistent_trace_nonempty`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2012_14736

section StaircaseLowerBound

/-- Staircase set-cover instance `I_{SC}^{(n)}` (Section 2.2, lines 293–297): `2n` subsets of
`Fin n` given by `Sum.inl i ↦ {i}` (weight `1`) and `Sum.inr i ↦ {j | i ≤ j}` (weight `c`). -/
def staircaseSetCover (n : ℕ) (c : ℝ) (hc : 0 ≤ c) : MinimizationProblem (Fin n ⊕ Fin n) where
  ground := Finset.univ
  feasible := Finset.univ.powerset.filter fun S ↦
    ∀ u : Fin n, (∃ i : Fin n, Sum.inl i ∈ S ∧ i = u) ∨
      (∃ i : Fin n, Sum.inr i ∈ S ∧ i ≤ u)
  subset_ground := fun _ _ ↦ Finset.subset_univ _
  weight := fun z ↦ match z with
    | Sum.inl _ => 1
    | Sum.inr _ => c
  weight_nonneg := by
    intro z _
    cases z <;> linarith
  ground_feasible := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      fun u ↦ Or.inl ⟨u, Finset.mem_univ _, rfl⟩⟩
  upward_closed := by
    intro S hS S' _ hSS'
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun u ↦ ?_⟩
    rcases hS.2 u with ⟨i, hi, rfl⟩ | ⟨i, hi, hiu⟩
    · exact Or.inl ⟨i, hSS' hi, rfl⟩
    · exact Or.inr ⟨i, hSS' hi, hiu⟩

@[simp]
theorem staircaseSetCover_ground (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (staircaseSetCover n c hc).ground = Finset.univ := by
  simp [staircaseSetCover]

theorem mem_staircaseSetCover_feasible_iff (n : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (S : Finset (Fin n ⊕ Fin n)) :
    S ∈ (staircaseSetCover n c hc).feasible ↔
      ∀ u : Fin n, (∃ i : Fin n, Sum.inl i ∈ S ∧ i = u) ∨
        (∃ i : Fin n, Sum.inr i ∈ S ∧ i ≤ u) := by
  simp [staircaseSetCover]

@[simp]
theorem staircaseSetCover_weight_inl (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (i : Fin n) :
    (staircaseSetCover n c hc).weight (Sum.inl i) = 1 := by
  simp [staircaseSetCover]

@[simp]
theorem staircaseSetCover_weight_inr (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (i : Fin n) :
    (staircaseSetCover n c hc).weight (Sum.inr i) = c := by
  simp [staircaseSetCover]

/-- Section 2.2 procrastination lower bound on `I_{SC}^{(n)}`: for `n ≥ 1`, `c > 1`, `0 < β < 1`,
and `1 + β * c < c`, a minimal-solution-avoiding present-biased agent (`approx = 1`,
`avoidSuperfluous = true`) constructs `{x_0, ..., x_{n-1}}` of cost `n`; when `c ≤ n`,
`opt(I_{SC}^{(n)}) = c` and the agent incurs cost ratio `n / c`. -/
theorem staircaseSetCover_procrastination {n : ℕ} (hn : 1 ≤ n) {c β : ℝ}
    (hc : 1 < c) (hcn : c ≤ (n : ℝ)) (hβ0 : 0 < β) (hβ1 : β < 1) (hproc : 1 + β * c < c) :
    let I := staircaseSetCover n c (by linarith)
    ∃ tr : MinPlanTrace I.toOptInstance β 1 true false,
      tr.steps = n ∧
      cost I.toOptInstance tr.solution = (n : ℝ) ∧
      optMin I.toOptInstance = c ∧
      cost I.toOptInstance tr.solution / optMin I.toOptInstance = (n : ℝ) / c := by
  intro I
  let tail : Fin n → Finset (Fin n ⊕ Fin n) :=
    fun k ↦ (Finset.univ.filter fun j : Fin n ↦ k ≤ j).image Sum.inl
  let candFn : Fin n → Finset (Fin n ⊕ Fin n) := fun k ↦
    if hk1 : (k : ℕ) + 1 < n ∧ c ≤ ((n - 1 - (k : ℕ) : ℕ) : ℝ) then
      {Sum.inl k, Sum.inr ⟨(k : ℕ) + 1, hk1.1⟩}
    else tail k
  have hcand_mem : ∀ k : Fin n,
      candFn k ∈ (I.toOptInstance.deleteSet
        ((Finset.univ.filter fun i : Fin n ↦ i < k).image Sum.inl)).feasible := by
    intro k
    let Dk := (Finset.univ.filter fun i : Fin n ↦ i < k).image (Sum.inl : Fin n → Fin n ⊕ Fin n)
    refine mem_deleteSet_feasible_iff.mpr ⟨Dk ∪ candFn k, ?_, ?_⟩
    · rw [mem_staircaseSetCover_feasible_iff]
      intro u
      by_cases huk : u < k
      · exact Or.inl ⟨u, Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huk⟩, rfl⟩), rfl⟩
      · by_cases hueq : u = k
        · subst hueq
          refine Or.inl ⟨u, Finset.mem_union_right _ ?_, rfl⟩
          dsimp only [candFn]
          split_ifs with hk1
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_rfl⟩, rfl⟩
        · have hk_lt_u : k < u := lt_of_le_of_ne (not_lt.mp huk) (Ne.symm hueq)
          dsimp only [candFn]
          split_ifs with hk1
          · refine Or.inr ⟨⟨(k : ℕ) + 1, hk1.1⟩, Finset.mem_union_right _ ?_, ?_⟩
            · simp
            · exact Nat.succ_le_of_lt hk_lt_u
          · refine Or.inl ⟨u, Finset.mem_union_right _ ?_, rfl⟩
            exact Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_of_lt hk_lt_u⟩, rfl⟩
    · ext z
      rw [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hzD | hzC, hznD⟩
        · exact (hznD hzD).elim
        · exact hzC
      · intro hz
        refine ⟨Or.inr hz, fun hzD ↦ ?_⟩
        rcases Finset.mem_image.mp hzD with ⟨r, hr, rfl⟩
        have hrlt : r < k := (Finset.mem_filter.mp hr).2
        dsimp only [candFn] at hz
        split_ifs at hz with hk1
        · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
            or_false] at hz
          subst hz; exact lt_irrefl _ hrlt
        · rcases Finset.mem_image.mp hz with ⟨j, hj, hjeq⟩
          have hj_eq : j = r := Sum.inl.inj hjeq
          subst hj_eq
          exact not_le_of_gt hrlt (Finset.mem_filter.mp hj).2
  have hcand_min : ∀ k : Fin n, ∀ y ∈ candFn k, I.weight (Sum.inl k) ≤ I.weight y := by
    intro k y hy
    dsimp only [candFn] at hy
    split_ifs at hy with hk1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact le_rfl
      · dsimp only [I]; simp; linarith
    · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact le_rfl
  have hcard_tail_sub : ∀ k : Fin n, ((tail k).erase (Sum.inl k)).card = n - 1 - (k : ℕ) := by
    intro k
    have hk_mem_tail : Sum.inl k ∈ tail k :=
      Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩
    rw [Finset.card_erase_of_mem hk_mem_tail]
    have hcard : (tail k).card = n - (k : ℕ) := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective]
      symm
      calc
        n - (k : ℕ) = (Finset.univ : Finset (Fin (n - (k : ℕ)))).card :=
          (Finset.card_fin _).symm
        _ = (Finset.univ.filter fun j : Fin n ↦ k ≤ j).card := by
          refine Finset.card_bij
            (fun (i : Fin (n - (k : ℕ))) _ ↦ (⟨(k : ℕ) + i.1, by omega⟩ : Fin n))
            (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change (k : ℕ) ≤ (k : ℕ) + i.1; omega⟩)
            (fun i₁ _ i₂ _ h ↦ Fin.ext (by
              have hv : (k : ℕ) + i₁.1 = (k : ℕ) + i₂.1 := congr_arg Fin.val h
              omega))
            (fun j hj ↦ ?_)
          have hkj : (k : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
          refine ⟨⟨(j : ℕ) - (k : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
          change (k : ℕ) + ((j : ℕ) - (k : ℕ)) = (j : ℕ)
          omega
    omega
  have hcand_approx : ∀ k : Fin n,
      let Dk := (Finset.univ.filter fun i : Fin n ↦ i < k).image (Sum.inl : Fin n → Fin n ⊕ Fin n)
      ∀ S ∈ (I.toOptInstance.deleteSet Dk).feasible,
        biasedCost (I.toOptInstance.deleteSet Dk) β (candFn k) ≤
          1 * biasedCost (I.toOptInstance.deleteSet Dk) β S := by
    intro k Dk S hS
    rw [one_mul]
    rcases mem_deleteSet_feasible_iff.mp hS with ⟨F, hF, hFD⟩
    rw [mem_staircaseSetCover_feasible_iff] at hF
    have hcand_le_cases :
        biasedCost (I.toOptInstance.deleteSet Dk) β (candFn k) ≤
          min (1 + β * c) (1 + β * ((n - 1 - (k : ℕ) : ℕ) : ℝ)) := by
      dsimp only [candFn]
      split_ifs with hk1
      · have hne_pair : (Sum.inl k : Fin n ⊕ Fin n) ≠ Sum.inr ⟨(k : ℕ) + 1, hk1.1⟩ := by simp
        rw [biasedCost_of_isMin _ β (Finset.mem_insert_self _ _) (by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact le_rfl
          · dsimp only [I]; simp; linarith)]
        have herase : ({Sum.inl k, Sum.inr ⟨(k : ℕ) + 1, hk1.1⟩} : Finset (Fin n ⊕ Fin n)).erase
            (Sum.inl k) = {Sum.inr ⟨(k : ℕ) + 1, hk1.1⟩} :=
          Finset.erase_insert (Finset.notMem_singleton.mpr hne_pair)
        change I.weight (Sum.inl k) + β * cost I.toOptInstance _ ≤ _
        rw [herase, cost_singleton]
        dsimp only [I]
        simp only [staircaseSetCover_weight_inl, staircaseSetCover_weight_inr]
        refine le_min le_rfl ?_
        have hbeta_nonneg : 0 ≤ β := le_of_lt hβ0
        nlinarith [hk1.2]
      · have hk_mem_tail : Sum.inl k ∈ tail k :=
          Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩
        rw [biasedCost_of_isMin _ β hk_mem_tail (by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact le_rfl)]
        have hcost_tail : cost I.toOptInstance ((tail k).erase (Sum.inl k)) =
            ((n - 1 - (k : ℕ) : ℕ) : ℝ) := by
          simp only [cost_def]
          have hsum : ∑ x ∈ (tail k).erase (Sum.inl k), I.weight x =
              ∑ _x ∈ (tail k).erase (Sum.inl k), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hx) with ⟨j, _, rfl⟩
            simp [I]
          rw [hsum, Finset.sum_const, hcard_tail_sub k, nsmul_eq_mul, mul_one]
        change I.weight (Sum.inl k) + β * cost I.toOptInstance ((tail k).erase (Sum.inl k)) ≤ _
        rw [hcost_tail]
        dsimp only [I]
        simp only [staircaseSetCover_weight_inl]
        refine le_min ?_ le_rfl
        have hk_not_both : ¬ ((k : ℕ) + 1 < n ∧ c ≤ ((n - 1 - (k : ℕ) : ℕ) : ℝ)) := hk1
        by_cases hk1_lt : (k : ℕ) + 1 < n
        · have hc_gt : ((n - 1 - (k : ℕ) : ℕ) : ℝ) < c := by
            by_contra hle; exact hk_not_both ⟨hk1_lt, not_lt.mp hle⟩
          nlinarith
        · have hsub0 : n - 1 - (k : ℕ) = 0 := by omega
          rw [hsub0, Nat.cast_zero, mul_zero]
          nlinarith
    have hcov_k := hF k
    by_cases h_inr_le : ∃ i : Fin n, Sum.inr i ∈ S ∧ i ≤ k
    · rcases h_inr_le with ⟨i, hiS, _⟩
      have hS_ne : S.Nonempty := ⟨Sum.inr i, hiS⟩
      obtain ⟨m, hm_mem, hm_min⟩ := S.exists_min_image I.weight hS_ne
      have hm_ge1 : 1 ≤ I.weight m := by
        cases m with
        | inl _ => exact le_rfl
        | inr _ => exact le_of_lt hc
      have hc_le_cost : c ≤ cost I.toOptInstance S := by
        have h1 : cost I.toOptInstance ({Sum.inr i} : Finset _) ≤ cost I.toOptInstance S :=
          cost_le_cost_of_subset I.toOptInstance (Finset.subset_univ S)
            (Finset.singleton_subset_iff.mpr hiS)
        rw [cost_singleton] at h1
        simpa [I] using h1
      have hm_min' : ∀ x' ∈ S, (I.toOptInstance.deleteSet Dk).weight m ≤
          (I.toOptInstance.deleteSet Dk).weight x' := hm_min
      rw [biasedCost_of_isMin _ β hm_mem hm_min']
      change _ ≤ I.weight m + β * cost I.toOptInstance (S.erase m)
      have hS_bias : 1 + β * c ≤ I.weight m + β * cost I.toOptInstance (S.erase m) := by
        by_cases hmeq : m = Sum.inr i
        · subst hmeq
          have hw_inr : I.weight (Sum.inr i) = c := rfl
          have hnonneg_erase : 0 ≤ cost I.toOptInstance (S.erase (Sum.inr i)) :=
            cost_nonneg I.toOptInstance ((Finset.erase_subset _ S).trans (Finset.subset_univ S))
          nlinarith
        · have hi_erase : Sum.inr i ∈ S.erase m :=
            Finset.mem_erase.mpr ⟨Ne.symm hmeq, hiS⟩
          have hc_le_erase : c ≤ cost I.toOptInstance (S.erase m) := by
            have h1' : cost I.toOptInstance ({Sum.inr i} : Finset _) ≤
                cost I.toOptInstance (S.erase m) :=
              cost_le_cost_of_subset I.toOptInstance
                ((Finset.erase_subset m S).trans (Finset.subset_univ S))
                (Finset.singleton_subset_iff.mpr hi_erase)
            rw [cost_singleton] at h1'
            simpa [I] using h1'
          nlinarith
      exact hcand_le_cases.trans ((min_le_left _ _).trans hS_bias)
    · push Not at h_inr_le
      have h_inlk : Sum.inl k ∈ S := by
        rcases hcov_k with ⟨i, hiF, rfl⟩ | ⟨i, hiF, hik⟩
        · rw [← hFD]
          refine Finset.mem_sdiff.mpr ⟨hiF, fun hiD ↦ ?_⟩
          rcases Finset.mem_image.mp hiD with ⟨r, hr, hreq⟩
          have hrk : r = i := Sum.inl.inj hreq
          subst hrk; exact lt_irrefl _ (Finset.mem_filter.mp hr).2
        · exfalso
          have hiS : Sum.inr i ∈ S := by
            rw [← hFD]
            refine Finset.mem_sdiff.mpr ⟨hiF, fun hiD ↦ ?_⟩
            rcases Finset.mem_image.mp hiD with ⟨r, _, hreq⟩
            cases hreq
          exact not_le_of_gt (h_inr_le i hiS) hik
      have h_inlk_min : ∀ y ∈ S, (I.toOptInstance.deleteSet Dk).weight (Sum.inl k) ≤
          (I.toOptInstance.deleteSet Dk).weight y := by
        intro y hy
        cases y with
        | inl _ => exact le_rfl
        | inr _ => exact le_of_lt hc
      rw [biasedCost_of_isMin _ β h_inlk h_inlk_min]
      change _ ≤ I.weight (Sum.inl k) + β * cost I.toOptInstance (S.erase (Sum.inl k))
      by_cases h_any_inr : ∃ i : Fin n, Sum.inr i ∈ S
      · rcases h_any_inr with ⟨i, hiS⟩
        have hi_ne : Sum.inr i ≠ Sum.inl k := by simp
        have hi_erase : Sum.inr i ∈ S.erase (Sum.inl k) := Finset.mem_erase.mpr ⟨hi_ne, hiS⟩
        have hc_le : c ≤ cost I.toOptInstance (S.erase (Sum.inl k)) := by
          have h1 : cost I.toOptInstance ({Sum.inr i} : Finset _) ≤
              cost I.toOptInstance (S.erase (Sum.inl k)) :=
            cost_le_cost_of_subset I.toOptInstance (Finset.subset_univ _)
              (Finset.singleton_subset_iff.mpr hi_erase)
          rw [cost_singleton] at h1
          simpa [I] using h1
        have hS_bias : 1 + β * c ≤
            I.weight (Sum.inl k) + β * cost I.toOptInstance (S.erase (Sum.inl k)) := by
          dsimp only [I]; simp; nlinarith
        exact hcand_le_cases.trans ((min_le_left _ _).trans hS_bias)
      · push Not at h_any_inr
        have htail_sub : (tail k).erase (Sum.inl k) ⊆ S.erase (Sum.inl k) := by
          intro z hz
          rcases Finset.mem_erase.mp hz with ⟨hzne, hztail⟩
          rcases Finset.mem_image.mp hztail with ⟨j, hj, rfl⟩
          refine Finset.mem_erase.mpr ⟨hzne, ?_⟩
          rcases hF j with ⟨i, hiF, rfl⟩ | ⟨i, hiF, _⟩
          · rw [← hFD]
            refine Finset.mem_sdiff.mpr ⟨hiF, fun hiD ↦ ?_⟩
            rcases Finset.mem_image.mp hiD with ⟨r, hr, hreq⟩
            have hri : r = i := Sum.inl.inj hreq
            subst hri
            exact not_le_of_gt (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hj).2
          · exfalso
            apply h_any_inr i
            rw [← hFD]
            refine Finset.mem_sdiff.mpr ⟨hiF, fun hiD ↦ ?_⟩
            rcases Finset.mem_image.mp hiD with ⟨r, _, hreq⟩
            cases hreq
        have htail_le : ((n - 1 - (k : ℕ) : ℕ) : ℝ) ≤
            cost I.toOptInstance (S.erase (Sum.inl k)) := by
          have h1 := cost_le_cost_of_subset I.toOptInstance (Finset.subset_univ _) htail_sub
          have hcost_tail : cost I.toOptInstance ((tail k).erase (Sum.inl k)) =
              ((n - 1 - (k : ℕ) : ℕ) : ℝ) := by
            simp only [cost_def]
            have hsum : ∑ x ∈ (tail k).erase (Sum.inl k), I.weight x =
                ∑ _x ∈ (tail k).erase (Sum.inl k), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hx) with ⟨j, _, rfl⟩
              simp [I]
            rw [hsum, Finset.sum_const, hcard_tail_sub k, nsmul_eq_mul, mul_one]
          rwa [hcost_tail] at h1
        have hS_bias : 1 + β * ((n - 1 - (k : ℕ) : ℕ) : ℝ) ≤
            I.weight (Sum.inl k) + β * cost I.toOptInstance (S.erase (Sum.inl k)) := by
          dsimp only [I]; simp; nlinarith
        exact hcand_le_cases.trans ((min_le_right _ _).trans hS_bias)
  let tr : MinPlanTrace I.toOptInstance β 1 true false :=
    { steps := n
      elem := Sum.inl
      cand := candFn
      cand_mem_feasible := hcand_mem
      cand_nonempty := by
        intro k
        refine ⟨Sum.inl k, ?_⟩
        dsimp only [candFn]
        split_ifs with hk1
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩
      cand_approx := fun k S hS _ _ ↦ hcand_approx k S hS
      elem_mem_cand := by
        intro k
        dsimp only [candFn]
        split_ifs with hk1
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩, rfl⟩
      elem_isMin := hcand_min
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
      feasible_final := by
        rw [mem_staircaseSetCover_feasible_iff]
        exact fun u ↦ Or.inl ⟨u, Finset.mem_image_of_mem _ (Finset.mem_univ u), rfl⟩
      minimal_if := by
        intro _ k
        refine (isMinimalFeasible_iff _ _).mpr ⟨hcand_mem k, fun x hx hErase ↦ ?_⟩
        rcases mem_deleteSet_feasible_iff.mp hErase with ⟨F, hF, hFD⟩
        rw [mem_staircaseSetCover_feasible_iff] at hF
        dsimp only [candFn] at hx
        split_ifs at hx with hk1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · rcases hF k with ⟨i, hiF, hik⟩ | ⟨i, hiF, hik⟩
            · subst hik
              have hi_mem : Sum.inl i ∈ (candFn i).erase (Sum.inl i) := by
                rw [← hFD]
                refine Finset.mem_sdiff.mpr ⟨hiF, fun hiD ↦ ?_⟩
                rcases Finset.mem_image.mp hiD with ⟨r, hr, hreq⟩
                have hri : r = i := Sum.inl.inj hreq
                subst hri; exact lt_irrefl _ (Finset.mem_filter.mp hr).2
              exact (Finset.ne_of_mem_erase hi_mem) rfl
            · have hi_mem : Sum.inr i ∈ (candFn k).erase (Sum.inl k) := by
                rw [← hFD]
                refine Finset.mem_sdiff.mpr ⟨hiF, fun hiD ↦ ?_⟩
                rcases Finset.mem_image.mp hiD with ⟨r, _, hreq⟩
                cases hreq
              dsimp only [candFn] at hi_mem
              split_ifs at hi_mem
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
                Sum.inr.injEq, false_or] at hi_mem
              have heq_i : i = ⟨(k : ℕ) + 1, hk1.1⟩ := hi_mem.2
              subst heq_i
              exact Nat.not_succ_le_self (k : ℕ) hik
          · let k1 : Fin n := ⟨(k : ℕ) + 1, hk1.1⟩
            rcases hF k1 with ⟨i, hiF, hik1⟩ | ⟨i, hiF, hik1⟩
            · have hi_mem : Sum.inl i ∈ (candFn k).erase (Sum.inr k1) := by
                rw [← hFD]
                refine Finset.mem_sdiff.mpr ⟨hiF, fun hiD ↦ ?_⟩
                rcases Finset.mem_image.mp hiD with ⟨r, hr, hreq⟩
                have hri : r = i := Sum.inl.inj hreq
                have hval_lt : (i : ℕ) < (k : ℕ) := hri ▸ (Finset.mem_filter.mp hr).2
                have hval_eq : (i : ℕ) = (k : ℕ) + 1 := congr_arg Fin.val hik1
                omega
              dsimp only [candFn] at hi_mem
              split_ifs at hi_mem
              simp only [Finset.mem_erase, reduceCtorEq, Finset.mem_insert,
                Sum.inl.injEq, Finset.mem_singleton, or_false] at hi_mem
              have heq_i : i = k := hi_mem.2
              subst heq_i
              exact Nat.ne_of_lt (Nat.lt_succ_self (i : ℕ)) (congr_arg Fin.val hik1)
            · have hi_mem : Sum.inr i ∈ (candFn k).erase (Sum.inr k1) := by
                rw [← hFD]
                refine Finset.mem_sdiff.mpr ⟨hiF, fun hiD ↦ ?_⟩
                rcases Finset.mem_image.mp hiD with ⟨r, _, hreq⟩
                cases hreq
              dsimp only [candFn] at hi_mem
              split_ifs at hi_mem
              simp only [Finset.mem_erase, Sum.inr.injEq, Finset.mem_insert, reduceCtorEq,
                Finset.mem_singleton, false_or] at hi_mem
              exact hi_mem.1 (congr_arg Sum.inr hi_mem.2)
        · rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rcases hF j with ⟨i, hiF, rfl⟩ | ⟨i, hiF, _⟩
          · have hi_mem : Sum.inl i ∈ (candFn k).erase (Sum.inl i) := by
              rw [← hFD]
              refine Finset.mem_sdiff.mpr ⟨hiF, fun hiD ↦ ?_⟩
              rcases Finset.mem_image.mp hiD with ⟨r, hr, hreq⟩
              have hri : r = i := Sum.inl.inj hreq
              subst hri
              exact lt_irrefl _ (lt_of_lt_of_le (Finset.mem_filter.mp hr).2
                (Finset.mem_filter.mp hj).2)
            exact (Finset.ne_of_mem_erase hi_mem) rfl
          · have hi_mem : Sum.inr i ∈ (candFn k).erase (Sum.inl j) := by
              rw [← hFD]
              refine Finset.mem_sdiff.mpr ⟨hiF, fun hiD ↦ ?_⟩
              rcases Finset.mem_image.mp hiD with ⟨r, _, hreq⟩
              cases hreq
            dsimp only [candFn] at hi_mem
            rw [dite_eq_right fun h ↦ (hk1 h).elim] at hi_mem
            rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hi_mem) with ⟨r, _, hreq⟩
            cases hreq
      consistent_if := by intro h; cases h }
  have hcost_tr : cost I.toOptInstance tr.solution = (n : ℝ) := by
    rw [tr.cost_solution]
    change ∑ x : Fin n, I.weight (Sum.inl x) = (n : ℝ)
    simp [I]
  have hopt_eq : optMin I.toOptInstance = c := by
    apply le_antisymm
    · let i₀ : Fin n := ⟨0, hn⟩
      have h_inr0 : ({Sum.inr i₀} : Finset (Fin n ⊕ Fin n)) ∈ I.feasible := by
        rw [mem_staircaseSetCover_feasible_iff]
        exact fun u ↦ Or.inr ⟨i₀, Finset.mem_singleton_self _, Nat.zero_le _⟩
      calc
        optMin I.toOptInstance ≤ cost I.toOptInstance ({Sum.inr i₀} : Finset _) :=
          optMin_le_cost _ h_inr0
        _ = c := by rw [cost_singleton]; simp [I]
    · obtain ⟨S, hS, hSeq⟩ := exists_optMin I.toOptInstance ⟨I.ground, I.ground_feasible⟩
      rw [← hSeq]
      rw [mem_staircaseSetCover_feasible_iff] at hS
      by_cases h_any_inr : ∃ r : Fin n, Sum.inr r ∈ S
      · rcases h_any_inr with ⟨r, hrS⟩
        have h1 : cost I.toOptInstance ({Sum.inr r} : Finset _) ≤ cost I.toOptInstance S :=
          cost_le_cost_of_subset I.toOptInstance (Finset.subset_univ S)
            (Finset.singleton_subset_iff.mpr hrS)
        rw [cost_singleton] at h1
        simpa [I] using h1
      · push Not at h_any_inr
        have hall_inl : ∀ u : Fin n, Sum.inl u ∈ S := by
          intro u
          rcases hS u with ⟨i, hiS, rfl⟩ | ⟨i, hiS, _⟩
          · exact hiS
          · exact (h_any_inr i hiS).elim
        have hsub_all : Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n) ⊆ S := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
          exact hall_inl u
        have h1 := cost_le_cost_of_subset I.toOptInstance (Finset.subset_univ S) hsub_all
        have hcost_all : cost I.toOptInstance
            (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n)) = (n : ℝ) := by
          rw [cost_def, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
          simp [I]
        rw [hcost_all] at h1
        exact hcn.trans h1
  exact ⟨tr, rfl, hcost_tr, hopt_eq, by rw [hcost_tr, hopt_eq]⟩

/-- Non-vacuity witness for consistent minimal planning (`avoidSuperfluous = true`,
`consistent = true`): on `I = staircaseSetCover 20 10 _` with `β = 1 / 4` and `approx = 1`, there
exists a 2-step consistent trace with solution cost `11` and `opt(I) = 10`. -/
theorem staircaseSetCover_consistent_trace_nonempty :
    let I := staircaseSetCover 20 10 (by norm_num)
    ∃ tr : MinPlanTrace I.toOptInstance (1 / 4) 1 true true,
      tr.steps = 2 ∧
      cost I.toOptInstance tr.solution = 11 ∧
      optMin I.toOptInstance = 10 := by
  intro I
  let i0 : Fin 20 := ⟨0, by decide⟩
  let i1 : Fin 20 := ⟨1, by decide⟩
  let x0 : Fin 20 ⊕ Fin 20 := Sum.inl i0
  let y1 : Fin 20 ⊕ Fin 20 := Sum.inr i1
  let elemFn : Fin 2 → Fin 20 ⊕ Fin 20 := fun j ↦ if j.1 = 0 then x0 else y1
  let candFn : Fin 2 → Finset (Fin 20 ⊕ Fin 20) := fun j ↦ if j.1 = 0 then {x0, y1} else {y1}
  have hx0_ne_y1 : x0 ≠ y1 := by simp [x0, y1]
  have hpair_feas : ({x0, y1} : Finset (Fin 20 ⊕ Fin 20)) ∈ I.feasible := by
    rw [mem_staircaseSetCover_feasible_iff]
    intro u
    by_cases hu : u.1 = 0
    · exact Or.inl ⟨i0, Finset.mem_insert_self _ _, Fin.ext hu.symm⟩
    · exact Or.inr ⟨i1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        Nat.one_le_iff_ne_zero.mpr hu⟩
  have hD0 :
      (Finset.univ.filter fun i : Fin 2 ↦ i < (⟨0, by decide⟩ : Fin 2)).image elemFn = ∅ := by
    ext z
    simp
  have hD1 :
      (Finset.univ.filter fun i : Fin 2 ↦ i < (⟨1, by decide⟩ : Fin 2)).image elemFn = {x0} := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · rfl
      · exact (lt_irrefl _ hi).elim
    · rintro rfl
      exact ⟨⟨0, by decide⟩, by decide, rfl⟩
  have hnot_sub_x0 : ∀ F ∈ I.feasible, ¬ F ⊆ {x0} := by
    intro F hF hsub
    rw [mem_staircaseSetCover_feasible_iff] at hF
    rcases hF i1 with ⟨i, hi, heq⟩ | ⟨i, hi, _⟩
    · have hi0 : i = i0 := Sum.inl.inj (Finset.mem_singleton.mp (hsub hi))
      subst hi0
      exact absurd heq (by decide)
    · exact absurd (Finset.mem_singleton.mp (hsub hi)) (by simp [x0])
  have hnot_empty_del : ∅ ∉ (I.toOptInstance.deleteSet {x0}).feasible := by
    intro h
    rcases mem_deleteSet_feasible_iff.mp h with ⟨F, hF, hFD⟩
    exact hnot_sub_x0 F hF (Finset.sdiff_eq_empty_iff_subset.mp hFD)
  have hdel1_feas :
      ({y1} : Finset (Fin 20 ⊕ Fin 20)) ∈ (I.toOptInstance.deleteSet {x0}).feasible := by
    refine mem_deleteSet_feasible_iff.mpr ⟨{x0, y1}, hpair_feas, ?_⟩
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact (h rfl).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hx0_ne_y1.symm⟩
  have hbias0 : biasedCost I.toOptInstance (1 / 4) {x0, y1} = 7 / 2 := by
    rw [biasedCost_of_isMin _ _ (Finset.mem_insert_self _ _) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact le_rfl
      · simp [I, x0, y1])]
    rw [Finset.erase_insert (Finset.notMem_singleton.mpr hx0_ne_y1), cost_singleton]
    simp only [I, x0, y1, staircaseSetCover_weight_inl, staircaseSetCover_weight_inr]
    norm_num
  have h0_opt : ∀ S ∈ I.feasible,
      biasedCost I.toOptInstance (1 / 4) {x0, y1} ≤
        1 * biasedCost I.toOptInstance (1 / 4) S := by
    intro S hS
    rw [one_mul, hbias0]
    by_cases h_inr : ∃ r : Fin 20, Sum.inr r ∈ S
    · rcases h_inr with ⟨r, hrS⟩
      obtain ⟨m, hm_mem, hm_min⟩ := S.exists_min_image I.weight ⟨Sum.inr r, hrS⟩
      rw [biasedCost_of_isMin _ _ hm_mem hm_min]
      by_cases hmeq : m = Sum.inr r
      · subst hmeq
        have hnn : 0 ≤ cost I.toOptInstance (S.erase (Sum.inr r)) :=
          cost_nonneg I.toOptInstance ((Finset.erase_subset _ S).trans (Finset.subset_univ S))
        have hw : I.weight (Sum.inr r) = 10 := by simp [I]
        linarith
      · have hm_ge1 : 1 ≤ I.weight m := by
          cases m with
          | inl _ => simp [I]
          | inr _ => simp [I]
        have hr_er : Sum.inr r ∈ S.erase m := Finset.mem_erase.mpr ⟨Ne.symm hmeq, hrS⟩
        have h10 : 10 ≤ cost I.toOptInstance (S.erase m) := by
          have h := cost_le_cost_of_subset I.toOptInstance (Finset.subset_univ _)
            (Finset.singleton_subset_iff.mpr hr_er)
          rw [cost_singleton] at h
          simpa [I] using h
        linarith
    · push Not at h_inr
      have hall : ∀ u : Fin 20, Sum.inl u ∈ S := by
        intro u
        rcases (mem_staircaseSetCover_feasible_iff _ _ _ _).mp hS u with
          ⟨i, hi, rfl⟩ | ⟨i, hi, _⟩
        · exact hi
        · exact (h_inr i hi).elim
      have hx0S : x0 ∈ S := hall i0
      have hx0_min : ∀ y ∈ S, I.weight x0 ≤ I.weight y := by
        intro y _
        cases y with
        | inl _ => simp [I, x0]
        | inr _ => simp [I, x0]
      rw [biasedCost_of_isMin _ _ hx0S hx0_min]
      have hsub : (Finset.univ.image (Sum.inl : Fin 20 → Fin 20 ⊕ Fin 20)).erase x0 ⊆
          S.erase x0 := by
        intro z hz
        rcases Finset.mem_erase.mp hz with ⟨hzne, hzim⟩
        rcases Finset.mem_image.mp hzim with ⟨u, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hzne, hall u⟩
      have hcost_sub : 19 ≤ cost I.toOptInstance (S.erase x0) := by
        have h1 := cost_le_cost_of_subset I.toOptInstance (Finset.subset_univ _) hsub
        have hcard :
            ((Finset.univ.image (Sum.inl : Fin 20 → Fin 20 ⊕ Fin 20)).erase x0).card = 19 := by
          rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
        have hsum :
            cost I.toOptInstance
              ((Finset.univ.image (Sum.inl : Fin 20 → Fin 20 ⊕ Fin 20)).erase x0) = 19 := by
          rw [cost_def]
          have heq :
              ∑ z ∈ (Finset.univ.image (Sum.inl : Fin 20 → Fin 20 ⊕ Fin 20)).erase x0,
                  I.weight z =
                ∑ _z ∈ (Finset.univ.image (Sum.inl : Fin 20 → Fin 20 ⊕ Fin 20)).erase x0,
                  (1 : ℝ) := by
            refine Finset.sum_congr rfl fun z hz ↦ ?_
            rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hz) with ⟨u, _, rfl⟩
            simp [I]
          rw [heq, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
          norm_num
        linarith
      have hw : I.weight x0 = 1 := by simp [I, x0]
      linarith
  let tr : MinPlanTrace I.toOptInstance (1 / 4) 1 true true :=
    { steps := 2
      elem := elemFn
      cand := candFn
      cand_mem_feasible := by
        intro j
        fin_cases j
        · change {x0, y1} ∈ _
          rw [hD0, deleteSet_empty]
          exact hpair_feas
        · change {y1} ∈ _
          rw [hD1]
          exact hdel1_feas
      cand_nonempty := by
        intro j
        fin_cases j
        · exact ⟨x0, Finset.mem_insert_self _ _⟩
        · exact ⟨y1, Finset.mem_singleton_self _⟩
      cand_approx := by
        intro j
        dsimp only
        intro S hS _ hcons
        fin_cases j
        · change biasedCost _ _ {x0, y1} ≤ _
          rw [hD0, deleteSet_empty] at hS ⊢
          exact h0_opt S hS
        · change biasedCost _ _ {y1} ≤ _
          rw [hD1] at hS ⊢
          have hsub0 : S ⊆ {x0, y1} := hcons rfl ⟨0, by decide⟩ (by decide)
          have hnot_x0 : x0 ∉ S := by
            have hgr := (I.toOptInstance.deleteSet {x0}).subset_ground S hS
            intro hx0S
            exact (Finset.mem_sdiff.mp (hgr hx0S)).2 (Finset.mem_singleton_self x0)
          have hsub1 : S ⊆ {y1} := by
            intro z hz
            have hmem := hsub0 hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
            rcases hmem with rfl | rfl
            · exact (hnot_x0 hz).elim
            · rfl
          have hne : S.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            subst hempty
            exact hnot_empty_del hS
          rcases hne with ⟨z, hzS⟩
          have hzy : z = y1 := Finset.mem_singleton.mp (hsub1 hzS)
          subst hzy
          have hSeq : S = {y1} :=
            Finset.Subset.antisymm hsub1 (Finset.singleton_subset_iff.mpr hzS)
          rw [hSeq, one_mul]
      elem_mem_cand := by
        intro j
        fin_cases j
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_singleton_self _
      elem_isMin := by
        intro j y hy
        fin_cases j
        · simp only [candFn, elemFn, ↓reduceIte, Finset.mem_insert,
            Finset.mem_singleton] at hy ⊢
          rcases hy with rfl | rfl
          · exact le_rfl
          · simp [I, x0, y1]
        · simp only [candFn, elemFn, one_ne_zero, ↓reduceIte,
            Finset.mem_singleton] at hy ⊢
          subst hy
          exact le_rfl
      not_feasible_before := by
        intro k hk hfeas
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · have hempty :
              ((Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 0).image elemFn) = ∅ := by
            ext z; simp
          rw [hempty] at hfeas
          exact hnot_sub_x0 ∅ hfeas (Finset.empty_subset _)
        · have hsing :
              ((Finset.univ.filter fun i : Fin 2 ↦ (i : ℕ) < 1).image elemFn) = {x0} := hD1
          rw [hsing] at hfeas
          exact hnot_sub_x0 {x0} hfeas Finset.Subset.rfl
      feasible_final := by
        have himg : Finset.univ.image elemFn = {x0, y1} := by
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩
            fin_cases i
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨⟨0, by decide⟩, rfl⟩
            · exact ⟨⟨1, by decide⟩, rfl⟩
        rw [himg]
        exact hpair_feas
      minimal_if := by
        intro _ j
        fin_cases j
        · change IsMinimalFeasible _ {x0, y1}
          rw [hD0, deleteSet_empty, isMinimalFeasible_iff]
          refine ⟨hpair_feas, fun x hx hErase ↦ ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · rw [Finset.erase_insert (Finset.notMem_singleton.mpr hx0_ne_y1)] at hErase
            rw [mem_staircaseSetCover_feasible_iff] at hErase
            rcases hErase i0 with ⟨i, hi, _⟩ | ⟨i, hi, hi0⟩
            · exact absurd (Finset.mem_singleton.mp hi) (by simp [y1])
            · have hii1 : i = i1 := Sum.inr.inj (Finset.mem_singleton.mp hi)
              subst hii1
              exact absurd hi0 (by decide)
          · have her : ({x0, y1} : Finset (Fin 20 ⊕ Fin 20)).erase y1 = {x0} := by
              ext z
              simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨h, rfl | rfl⟩
                · rfl
                · exact (h rfl).elim
              · rintro rfl
                exact ⟨hx0_ne_y1, Or.inl rfl⟩
            rw [her] at hErase
            exact hnot_sub_x0 {x0} hErase Finset.Subset.rfl
        · change IsMinimalFeasible _ {y1}
          rw [hD1, isMinimalFeasible_iff]
          refine ⟨hdel1_feas, fun x hx hErase ↦ ?_⟩
          have hxy : x = y1 := Finset.mem_singleton.mp hx
          subst hxy
          rw [Finset.erase_singleton] at hErase
          exact hnot_empty_del hErase
      consistent_if := by
        intro _ j₁ j₂ hle
        fin_cases j₁ <;> fin_cases j₂
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact absurd hle (by decide)
        · exact Finset.mem_singleton_self _ }
  have hcost_tr : cost I.toOptInstance tr.solution = 11 := by
    have hsol : tr.solution = {x0, y1} := by
      change Finset.univ.image elemFn = {x0, y1}
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by decide⟩, rfl⟩
        · exact ⟨⟨1, by decide⟩, rfl⟩
    rw [hsol, cost_def, Finset.sum_pair hx0_ne_y1]
    simp only [I, x0, y1, staircaseSetCover_weight_inl, staircaseSetCover_weight_inr]
    norm_num
  obtain ⟨_, _, _, hopt, _⟩ :=
    staircaseSetCover_procrastination (n := 20) (c := 10) (β := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨tr, rfl, hcost_tr, hopt⟩

end StaircaseLowerBound

end Papers.arxiv_2012_14736
