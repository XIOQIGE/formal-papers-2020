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

public import Papers.arxiv_2011_04925.FormulationProps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compact Dualized Linear Programs for Static Assignment Policies

This module formalizes the exact linear-programming duality identity over the budget-`k`
uncertainty set $\mathcal{C}^k$ (Equation (2)) and proves the equivalence between the
exponential-scenario static assignment formulation `(Static-URFL)` and its compact linear
program (Equation (3)), the equivalence between `(Static-SCRFL)` and the intermediate 6-variable
compact LP (Equation (5), `samplepaper.tex` lines 811–821), and both the upper bound and strict
separation for the reduced 5-variable compact LP (Equation (6), `samplepaper.tex` lines 822–833).

## Main declarations

- `budgetSimplexSet`, `maxBudgetLP`, `dualCoverSet`, `minDualCover`: primal fractional
  $k$-ones polytope maximization and dual covering LP over $\mathcal{C}^k$.
- `worstCaseScenarioValue_eq_maxBudgetLP`, `worstCaseScenarioValue_eq_minDualCover`:
  proof of the three-way duality identity (Equation (2)).
- `optStaticURFL_eq_optCompactLP1`: exact equivalence between `(Static-URFL)` and Equation (3).
- `optStaticSCRFL_le_optCompactLP2`: upper bound from Equation (6) to `(Static-SCRFL)`.
- `optStaticSCRFL_eq_optCompactLP2WithY`: exact equivalence between `(Static-SCRFL)` and the
  intermediate 6-variable compact LP (Equation (5), `samplepaper.tex` lines 811–821).
- `exists_optStaticSCRFL_lt_optCompactLP2`: concrete counterexample demonstrating strict separation
  `optStaticSCRFL < optCompactLP2` and `optCompactLP2WithY < optCompactLP2`.

## Source correspondence

- `samplepaper.tex` (`arXiv:2011.04925v1`):
  - Section 2.2 (Equation (2), Equation (3), lines 384–402).
  - Section 3.2 (Equation (5), lines 805–821; Equation (6), lines 822–833).

## Formalization notes

- Section 3.2 (Equation (6), `samplepaper.tex` lines 822–833): eliminating the static assignment
  variables $y_{ij}$ by substituting $\eta_i + \lambda_{ij}$ yields a valid upper bound
  (`optStaticSCRFL_le_optCompactLP2`), but strict separation can occur
  (`exists_optStaticSCRFL_lt_optCompactLP2`) because $y_{ij} \le \eta_i + \lambda_{ij}$ may be
  strict when $\eta_i > 0$. Retaining explicit variables $y_{ij}$ as in Equation (5)
  (`optCompactLP2WithY`) yields exact equivalence (`optStaticSCRFL_eq_optCompactLP2WithY`), so all
  downstream approximation results (Theorems 1–4) are unaffected. See `README.md`.
-/

public section

namespace Papers.arxiv_2011_04925

open scoped BigOperators

section BudgetDuality

/-- The continuous $k$-ones polytope $\{ h \in [0, 1]^{\mathcal{C}} \mid \sum_j h_j \le k \}$. -/
def budgetSimplexSet (C : Type*) [Fintype C] (k : ℕ) : Set (C → ℝ) :=
  { h : C → ℝ | (∀ j : C, 0 ≤ h j ∧ h j ≤ 1) ∧ ∑ j : C, h j ≤ (k : ℝ) }

/-- Continuous maximum $\max_{h \in [0, 1]^{\mathcal{C}}, \sum_j h_j \le k} \sum_j a_j h_j$. -/
noncomputable def maxBudgetLP {C : Type*} [Fintype C] (k : ℕ) (a : C → ℝ) : ℝ :=
  sSup ((fun h : C → ℝ => ∑ j : C, a j * h j) '' budgetSimplexSet C k)

/-- Dual feasible region $\{ (\mu, \omega) \ge 0 \mid \mu + \omega_j \ge a_j \}$
for the inner worst-case $k$-subset maximization. -/
def dualCoverSet {C : Type*} (a : C → ℝ) : Set (ℝ × (C → ℝ)) :=
  { p : ℝ × (C → ℝ) | 0 ≤ p.1 ∧ (∀ j : C, 0 ≤ p.2 j) ∧ ∀ j : C, a j ≤ p.1 + p.2 j }

/-- Dual minimum $\min_{\mu, \omega \ge 0 : \mu + \omega_j \ge a_j} (k \mu + \sum_j \omega_j)$. -/
noncomputable def minDualCover {C : Type*} [Fintype C] (k : ℕ) (a : C → ℝ) : ℝ :=
  sInf ((fun p : ℝ × (C → ℝ) => (k : ℝ) * p.1 + ∑ j : C, p.2 j) '' dualCoverSet a)

lemma zero_mem_budgetSimplexSet (C : Type*) [Fintype C] (k : ℕ) :
    (0 : C → ℝ) ∈ budgetSimplexSet C k := by
  refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp

lemma bddAbove_budgetSimplex_image {C : Type*} [Fintype C] (k : ℕ) {a : C → ℝ}
    (ha : ∀ j : C, 0 ≤ a j) :
    BddAbove ((fun h : C → ℝ => ∑ j : C, a j * h j) '' budgetSimplexSet C k) := by
  refine ⟨∑ j : C, a j, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  refine Finset.sum_le_sum fun j _ => ?_
  calc a j * h j ≤ a j * 1 := mul_le_mul_of_nonneg_left (hh.1 j).2 (ha j)
    _ = a j := mul_one _

lemma dualCoverSet_nonempty {C : Type*} {a : C → ℝ} (ha : ∀ j : C, 0 ≤ a j) :
    (dualCoverSet a).Nonempty :=
  ⟨(0, a), le_rfl, ha, fun j => by simp⟩

lemma bddBelow_dualCover_image {C : Type*} [Fintype C] (k : ℕ) (a : C → ℝ) :
    BddBelow ((fun p : ℝ × (C → ℝ) => (k : ℝ) * p.1 + ∑ j : C, p.2 j) '' dualCoverSet a) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.1)
    (Finset.sum_nonneg fun j _ => hp.2.1 j)

lemma worstCaseScenarioValue_le_maxBudgetLP {C : Type*} [Fintype C] (k : ℕ) {a : C → ℝ}
    (ha : ∀ j : C, 0 ≤ a j) :
    worstCaseScenarioValue k (fun S => ∑ j ∈ S, a j) ≤ maxBudgetLP k a := by
  classical
  rw [worstCaseScenarioValue_le_iff]
  intro S hS
  let h : C → ℝ := fun j => if j ∈ S then 1 else 0
  have hh : h ∈ budgetSimplexSet C k := by
    refine ⟨fun j => ?_, ?_⟩
    · dsimp only [h]
      split_ifs <;> norm_num
    · have hsum : ∑ j : C, h j = (S.card : ℝ) := by
        simp [h]
      rw [hsum]
      exact Nat.cast_le.2 hS
  have heq : ∑ j : C, a j * h j = ∑ j ∈ S, a j := by
    simp [h, Finset.sum_ite_mem]
  rw [← heq]
  exact le_csSup (bddAbove_budgetSimplex_image k ha) ⟨h, hh, rfl⟩

lemma maxBudgetLP_le_minDualCover {C : Type*} [Fintype C] (k : ℕ) {a : C → ℝ}
    (ha : ∀ j : C, 0 ≤ a j) :
    maxBudgetLP k a ≤ minDualCover k a := by
  have hne : ((fun h : C → ℝ => ∑ j : C, a j * h j) '' budgetSimplexSet C k).Nonempty :=
    ⟨_, 0, zero_mem_budgetSimplexSet C k, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨h, hh, rfl⟩
  refine le_csInf ((dualCoverSet_nonempty ha).image _) ?_
  rintro _ ⟨⟨μ, ω⟩, hp, rfl⟩
  calc ∑ j : C, a j * h j
      ≤ ∑ j : C, (μ + ω j) * h j := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_right (hp.2.2 j) (hh.1 j).1
    _ = ∑ j : C, (μ * h j + ω j * h j) := by
        refine Finset.sum_congr rfl fun j _ => add_mul _ _ _
    _ = μ * (∑ j : C, h j) + ∑ j : C, ω j * h j := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ μ * (k : ℝ) + ∑ j : C, ω j := by
        refine add_le_add (mul_le_mul_of_nonneg_left hh.2 hp.1) ?_
        refine Finset.sum_le_sum fun j _ => ?_
        calc ω j * h j ≤ ω j * 1 := mul_le_mul_of_nonneg_left (hh.1 j).2 (hp.2.1 j)
          _ = ω j := mul_one _
    _ = (k : ℝ) * μ + ∑ j : C, ω j := by ring

private lemma exists_top_subset {C : Type*} [Fintype C] (a : C → ℝ) :
    ∀ r : ℕ, r ≤ Fintype.card C →
      ∃ T : Finset C, T.card = r ∧ ∀ j₁ ∈ T, ∀ j₂ ∉ T, a j₂ ≤ a j₁
  | 0, _ => ⟨∅, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | r + 1, hr => by
      classical
      obtain ⟨T, hcard, hdom⟩ := exists_top_subset a r (Nat.le_of_succ_le hr)
      have hrem : (Finset.univ \ T).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset C) ⊆ T := Finset.sdiff_eq_empty_iff_subset.1 hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, hcard] at hle
        omega
      obtain ⟨jStar, hjStar_mem, hjStar_max⟩ := Finset.exists_max_image (Finset.univ \ T) a hrem
      have hjStar_not_T : jStar ∉ T := (Finset.mem_sdiff.1 hjStar_mem).2
      refine ⟨insert jStar T, (Finset.card_insert_of_notMem hjStar_not_T).trans (by omega), ?_⟩
      intro j₁ hj₁ j₂ hj₂
      have hj₂_not_T : j₂ ∉ T := fun h => hj₂ (Finset.mem_insert_of_mem h)
      have hj₂_rem : j₂ ∈ Finset.univ \ T := Finset.mem_sdiff.2 ⟨Finset.mem_univ j₂, hj₂_not_T⟩
      rcases Finset.mem_insert.1 hj₁ with rfl | hj₁_T
      · exact hjStar_max j₂ hj₂_rem
      · exact hdom j₁ hj₁_T j₂ hj₂_not_T

private lemma exists_dualCover_le {C : Type*} [Fintype C] (k : ℕ) {a : C → ℝ}
    (ha : ∀ j : C, 0 ≤ a j) :
    ∃ p ∈ dualCoverSet a,
      (k : ℝ) * p.1 + ∑ j : C, p.2 j ≤ worstCaseScenarioValue k (fun S => ∑ j ∈ S, a j) := by
  classical
  let m := Fintype.card C
  by_cases hm : m = 0
  · have hC : IsEmpty C := Fintype.card_eq_zero_iff.1 hm
    refine ⟨((0 : ℝ), (0 : C → ℝ)),
      ⟨le_rfl, fun j => isEmptyElim j, fun j => isEmptyElim j⟩, ?_⟩
    simp only [mul_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    exact worstCaseScenarioValue_nonneg fun S _ => Finset.sum_nonneg fun j _ => ha j
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hC_nonempty : Nonempty C := Fintype.card_pos_iff.1 hm_pos
    by_cases hk : k = 0
    · subst hk
      let j₀ := Classical.arbitrary C
      let μ := Finset.univ.sup' Finset.univ_nonempty a
      have hμ : 0 ≤ μ := le_trans (ha j₀) (Finset.le_sup' a (Finset.mem_univ j₀))
      refine ⟨(μ, (0 : C → ℝ)), ⟨hμ, fun _ => le_rfl, fun j => ?_⟩, ?_⟩
      · simp only [Pi.zero_apply, add_zero]
        exact Finset.le_sup' a (Finset.mem_univ j)
      · simp only [Nat.cast_zero, zero_mul, Pi.zero_apply, Finset.sum_const_zero, add_zero]
        exact worstCaseScenarioValue_nonneg fun S _ => Finset.sum_nonneg fun j _ => ha j
    · by_cases hmk : m ≤ k
      · refine ⟨((0 : ℝ), a), ⟨le_rfl, ha, fun j => by simp⟩, ?_⟩
        simp only [mul_zero, zero_add]
        have huniv : (Finset.univ : Finset C).card ≤ k := by simpa [m] using hmk
        exact le_worstCaseScenarioValue (fun S => ∑ j ∈ S, a j) huniv
      · push Not at hmk
        obtain ⟨T, hT_card, hT_dom⟩ := exists_top_subset a (k - 1)
          (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hmk))
        have hrem : (Finset.univ \ T).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : (Finset.univ : Finset C) ⊆ T := Finset.sdiff_eq_empty_iff_subset.1 hemp
          have hle := Finset.card_le_card hsub
          rw [Finset.card_univ, hT_card] at hle
          omega
        obtain ⟨jStar, hjStar_mem, hjStar_max⟩ := Finset.exists_max_image (Finset.univ \ T) a hrem
        have hjStar_not_T : jStar ∉ T := (Finset.mem_sdiff.1 hjStar_mem).2
        let μ : ℝ := a jStar
        let ω : C → ℝ := fun j => max (a j - μ) 0
        have hp : (μ, ω) ∈ dualCoverSet a := by
          refine ⟨ha jStar, fun _ => le_max_right _ _, fun j => ?_⟩
          dsimp only [ω]
          have hle : a j - μ ≤ max (a j - μ) 0 := le_max_left _ _
          linarith
        let S : Finset C := insert jStar T
        have hS_card : S.card ≤ k := by
          rw [Finset.card_insert_of_notMem hjStar_not_T, hT_card]
          omega
        have hω_sum : ∑ j : C, ω j = (∑ j ∈ T, a j) - ((k - 1 : ℕ) : ℝ) * μ := by
          have hsplit : ∑ j : C, ω j = ∑ j ∈ T, ω j + ∑ j ∈ Tᶜ, ω j :=
            (Finset.sum_add_sum_compl T ω).symm
          have hT_sum : ∑ j ∈ T, ω j = ∑ j ∈ T, (a j - μ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            exact max_eq_left (sub_nonneg.2 (hT_dom j hj jStar hjStar_not_T))
          have hcompl_sum : ∑ j ∈ Tᶜ, ω j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hj_not_T : j ∉ T := Finset.mem_compl.1 hj
            have hj_rem : j ∈ Finset.univ \ T := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj_not_T⟩
            exact max_eq_right (sub_nonpos.2 (hjStar_max j hj_rem))
          rw [hsplit, hT_sum, hcompl_sum, add_zero, Finset.sum_sub_distrib, Finset.sum_const,
            hT_card, nsmul_eq_mul]
        have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
          have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk)
          have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
          conv_lhs => rw [this]
          push_cast
          ring
        have hobj : (k : ℝ) * μ + ∑ j : C, ω j = ∑ j ∈ S, a j := by
          rw [hω_sum, hk_cast, Finset.sum_insert hjStar_not_T]
          dsimp only [μ]
          ring
        refine ⟨(μ, ω), hp, ?_⟩
        dsimp only
        rw [hobj]
        exact le_worstCaseScenarioValue (fun S' => ∑ j ∈ S', a j) hS_card

lemma minDualCover_le_worstCaseScenarioValue {C : Type*} [Fintype C] (k : ℕ) {a : C → ℝ}
    (ha : ∀ j : C, 0 ≤ a j) :
    minDualCover k a ≤ worstCaseScenarioValue k (fun S => ∑ j ∈ S, a j) := by
  obtain ⟨p, hp, hle⟩ := exists_dualCover_le k ha
  exact le_trans (csInf_le (bddBelow_dualCover_image k a) ⟨p, hp, rfl⟩) hle

/-- Three-way strong duality identity over the budget-`k` uncertainty set $\mathcal{C}^k$:
worst-case $k$-subset sum equals both the continuous $k$-ones polytope maximum and the dual
covering minimum. -/
theorem worstCaseScenarioValue_eq_maxBudgetLP {C : Type*} [Fintype C] (k : ℕ) {a : C → ℝ}
    (ha : ∀ j : C, 0 ≤ a j) :
    worstCaseScenarioValue k (fun S => ∑ j ∈ S, a j) = maxBudgetLP k a :=
  le_antisymm (worstCaseScenarioValue_le_maxBudgetLP k ha)
    (le_trans (maxBudgetLP_le_minDualCover k ha) (minDualCover_le_worstCaseScenarioValue k ha))

/-- Strong duality identity equating the worst-case $k$-subset sum
$\max_{S \in \mathcal{C}^k} \sum_{j \in S} a_j$ with the compact dual minimization
$\min_{\mu, \omega \ge 0 : \mu + \omega_j \ge a_j} (k \mu + \sum_j \omega_j)$. -/
theorem worstCaseScenarioValue_eq_minDualCover {C : Type*} [Fintype C] (k : ℕ) {a : C → ℝ}
    (ha : ∀ j : C, 0 ≤ a j) :
    worstCaseScenarioValue k (fun S => ∑ j ∈ S, a j) = minDualCover k a :=
  le_antisymm
    (le_trans (worstCaseScenarioValue_le_maxBudgetLP k ha) (maxBudgetLP_le_minDualCover k ha))
    (minDualCover_le_worstCaseScenarioValue k ha)

end BudgetDuality

section CompactLPEquivalences

/-- Exact equivalence between `Static-URFL` and its compact dualized linear program (`LP1`). -/
theorem optStaticURFL_eq_optCompactLP1 {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) (k : ℕ) :
    optStaticURFL cost locF locC k = optCompactLP1 cost locF locC k := by
  rw [optStaticURFL_def, optCompactLP1_def]
  apply le_antisymm
  · obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticURFLFeasible (F := F) (C := C)
    rw [isStaticURFLFeasible_iff] at h₀
    have hlp1_nonempty :
        { v : ℝ | ∃ x y μ ω, IsCompactLP1Feasible locF locC x y μ ω ∧
          v = compactLP1Obj cost k x μ ω }.Nonempty := by
      refine ⟨compactLP1Obj cost k x₀ 0 (fun j => clientStaticCost locF locC y₀ j),
        x₀, y₀, 0, fun j => clientStaticCost locF locC y₀ j, ?_, rfl⟩
      rw [isCompactLP1Feasible_iff]
      exact ⟨fun j => by simp, h₀.2.1, fun i j => (h₀.2.2 i j).2, h₀.1,
        fun i j => (h₀.2.2 i j).1,
        fun j => clientStaticCost_nonneg locF locC (fun i j => (h₀.2.2 i j).1) j, le_rfl⟩
    refine le_csInf hlp1_nonempty ?_
    rintro v ⟨x, y, μ, ω, hfeas, rfl⟩
    rw [isCompactLP1Feasible_iff] at hfeas
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hfeas
    have hstatic : IsStaticURFLFeasible x y :=
      (isStaticURFLFeasible_iff x y).2 ⟨h4, h2, fun i j => ⟨h5 i j, h3 i j⟩⟩
    have hwc : worstCaseStaticAssignCost locF locC y k ≤ (k : ℝ) * μ + ∑ j : C, ω j := by
      rw [worstCaseStaticAssignCost_def, worstCaseScenarioValue_eq_minDualCover k
        (fun j => clientStaticCost_nonneg locF locC h5 j)]
      exact csInf_le (bddBelow_dualCover_image k _) ⟨(μ, ω), ⟨h7, h6, h1⟩, rfl⟩
    calc sInf { w : ℝ | ∃ x' y', IsStaticURFLFeasible x' y' ∧
          w = staticUrflObj cost locF locC k x' y' }
        ≤ staticUrflObj cost locF locC k x y := by
          refine csInf_le ⟨0, ?_⟩ ⟨x, y, hstatic, rfl⟩
          rintro w ⟨x', y', h', rfl⟩
          exact staticUrflObj_nonneg hcost locF locC k h'
      _ = firstStageCost cost x + worstCaseStaticAssignCost locF locC y k :=
          staticUrflObj_def cost locF locC k x y
      _ ≤ firstStageCost cost x + ((k : ℝ) * μ + ∑ j : C, ω j) := add_le_add_right hwc _
      _ = compactLP1Obj cost k x μ ω := by
          rw [compactLP1Obj_def]
          ring
  · obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticURFLFeasible (F := F) (C := C)
    have hstatic_nonempty :
        { v : ℝ | ∃ x y, IsStaticURFLFeasible x y ∧
          v = staticUrflObj cost locF locC k x y }.Nonempty :=
      ⟨staticUrflObj cost locF locC k x₀ y₀, x₀, y₀, h₀, rfl⟩
    refine le_csInf hstatic_nonempty ?_
    rintro v ⟨x, y, hfeas, rfl⟩
    rw [isStaticURFLFeasible_iff] at hfeas
    have ha : ∀ j : C, 0 ≤ clientStaticCost locF locC y j :=
      fun j => clientStaticCost_nonneg locF locC (fun i j => (hfeas.2.2 i j).1) j
    have hdual := worstCaseScenarioValue_eq_minDualCover k ha
    rw [← worstCaseStaticAssignCost_def] at hdual
    have hlp1_bdd : BddBelow { w : ℝ | ∃ x' y' μ ω,
        IsCompactLP1Feasible locF locC x' y' μ ω ∧ w = compactLP1Obj cost k x' μ ω } := by
      refine ⟨0, ?_⟩
      rintro w ⟨x', y', μ, ω, hcf, rfl⟩
      rw [isCompactLP1Feasible_iff] at hcf
      rw [compactLP1Obj_def]
      exact add_nonneg (add_nonneg (firstStageCost_nonneg hcost hcf.2.2.2.1)
        (mul_nonneg (Nat.cast_nonneg _) hcf.2.2.2.2.2.2))
        (Finset.sum_nonneg fun j _ => hcf.2.2.2.2.2.1 j)
    have hle_inf : sInf { w : ℝ | ∃ x' y' μ ω,
          IsCompactLP1Feasible locF locC x' y' μ ω ∧ w = compactLP1Obj cost k x' μ ω } -
        firstStageCost cost x ≤
        minDualCover k (fun j => clientStaticCost locF locC y j) := by
      refine le_csInf ((dualCoverSet_nonempty ha).image _) ?_
      rintro _ ⟨⟨μ, ω⟩, hp, rfl⟩
      have hfeas1 : IsCompactLP1Feasible locF locC x y μ ω :=
        (isCompactLP1Feasible_iff locF locC x y μ ω).2
          ⟨hp.2.2, hfeas.2.1, fun i j => (hfeas.2.2 i j).2, hfeas.1,
            fun i j => (hfeas.2.2 i j).1, hp.2.1, hp.1⟩
      have h1 := csInf_le hlp1_bdd ⟨x, y, μ, ω, hfeas1, rfl⟩
      rw [compactLP1Obj_def] at h1
      linarith
    rw [← hdual] at hle_inf
    rw [staticUrflObj_def]
    linarith

/-- Upper bound from the reduced 5-variable compact linear program (`LP2`) to `Static-SCRFL`:
any feasible solution `(x, η, lam, μ, ω)` of `LP2` induces a static assignment
`y i j = η i + lam i j` feasible for `Static-SCRFL` with objective value at most
`compactLP2Obj cost k x μ ω`. -/
theorem optStaticSCRFL_le_optCompactLP2 {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) (k : ℕ) :
    optStaticSCRFL cost locF locC k ≤ optCompactLP2 cost locF locC k := by
  classical
  rw [optStaticSCRFL_def, optCompactLP2_def]
  let i₀ : F := Classical.arbitrary F
  have hlp2_nonempty :
      { v : ℝ | ∃ x η lam μ ω, IsCompactLP2Feasible locF locC k x η lam μ ω ∧
        v = compactLP2Obj cost k x μ ω }.Nonempty := by
    let x₀ : F → ℝ := fun i => if i = i₀ then (k : ℝ) else 0
    let η₀ : F → ℝ := fun i => if i = i₀ then 1 else 0
    let ω₀ : C → ℝ := fun j => distFC locF locC i₀ j
    refine ⟨compactLP2Obj cost k x₀ 0 ω₀, x₀, η₀, 0, 0, ω₀, ?_, rfl⟩
    rw [isCompactLP2Feasible_iff]
    refine ⟨fun j => ?_, fun j => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
      fun _ _ => le_rfl, fun j => distFC_nonneg locF locC i₀ j, le_rfl⟩
    · dsimp only [η₀, ω₀]
      simp only [Pi.zero_apply, add_zero, zero_add]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [hi]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
    · dsimp only [η₀]
      simp only [Pi.zero_apply, add_zero]
      rw [Finset.sum_eq_single i₀] <;> simp
    · dsimp only [x₀, η₀]
      simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
      split_ifs <;> ring_nf <;> exact le_rfl
    · dsimp only [x₀]
      split_ifs <;> positivity
    · dsimp only [η₀]
      split_ifs <;> norm_num
  refine le_csInf hlp2_nonempty ?_
  rintro v ⟨x, η, lam, μ, ω, hfeas, rfl⟩
  rw [isCompactLP2Feasible_iff] at hfeas
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfeas
  let y : F → C → ℝ := fun i j => η i + lam i j
  have hy_nonneg : ∀ i j, 0 ≤ y i j := fun i j => add_nonneg (h5 i) (h6 i j)
  have hstatic : IsStaticSCRFLFeasible k x y := by
    rw [isStaticSCRFLFeasible_iff]
    refine ⟨h2, fun i => ?_, h4, hy_nonneg⟩
    rw [worstCaseScenarioValue_eq_minDualCover k (fun j => hy_nonneg i j)]
    have hp : (η i, lam i) ∈ dualCoverSet (y i) := ⟨h5 i, h6 i, fun _ => le_rfl⟩
    exact le_trans (csInf_le (bddBelow_dualCover_image k (y i)) ⟨(η i, lam i), hp, rfl⟩) (h3 i)
  have hwc : worstCaseStaticAssignCost locF locC y k ≤ (k : ℝ) * μ + ∑ j : C, ω j := by
    rw [worstCaseStaticAssignCost_def, worstCaseScenarioValue_eq_minDualCover k
      (fun j => clientStaticCost_nonneg locF locC hy_nonneg j)]
    refine csInf_le (bddBelow_dualCover_image k _) ⟨(μ, ω), ⟨h8, h7, fun j => ?_⟩, rfl⟩
    rw [clientStaticCost_def]
    exact h1 j
  calc sInf { w : ℝ | ∃ x' y', IsStaticSCRFLFeasible k x' y' ∧
        w = staticScrflObj cost locF locC k x' y' }
      ≤ staticScrflObj cost locF locC k x y := by
        refine csInf_le ⟨0, ?_⟩ ⟨x, y, hstatic, rfl⟩
        rintro w ⟨x', y', h', rfl⟩
        exact staticScrflObj_nonneg hcost locF locC k h'
    _ = firstStageCost cost x + worstCaseStaticAssignCost locF locC y k :=
        staticScrflObj_def cost locF locC k x y
    _ ≤ firstStageCost cost x + ((k : ℝ) * μ + ∑ j : C, ω j) := add_le_add_right hwc _
    _ = compactLP2Obj cost k x μ ω := by
        rw [compactLP2Obj_def]
        ring

private lemma exists_compactLP2WithY_of_staticSCRFL {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (k : ℕ)
    {x : F → ℝ} {y : F → C → ℝ} (hfeas : IsStaticSCRFLFeasible k x y) :
    ∃ η lam μ ω,
      IsCompactLP2WithYFeasible locF locC k x y η lam μ ω ∧
      compactLP2Obj cost k x μ ω ≤ staticScrflObj cost locF locC k x y := by
  classical
  rw [isStaticSCRFLFeasible_iff] at hfeas
  obtain ⟨hcov, hcap, hx, hy⟩ := hfeas
  have hDualY : ∀ i : F, ∃ p ∈ dualCoverSet (y i),
      (k : ℝ) * p.1 + ∑ j : C, p.2 j ≤ worstCaseScenarioValue k (fun S => ∑ j ∈ S, y i j) :=
    fun i => exists_dualCover_le k (hy i)
  let η : F → ℝ := fun i => (Classical.choose (hDualY i)).1
  let lam : F → C → ℝ := fun i => (Classical.choose (hDualY i)).2
  have hDualY_spec : ∀ i : F, (η i, lam i) ∈ dualCoverSet (y i) ∧
      (k : ℝ) * η i + ∑ j : C, lam i j ≤ worstCaseScenarioValue k (fun S => ∑ j ∈ S, y i j) :=
    fun i => Classical.choose_spec (hDualY i)
  have ha : ∀ j : C, 0 ≤ clientStaticCost locF locC y j :=
    clientStaticCost_nonneg locF locC hy
  obtain ⟨⟨μ, ω⟩, hp_cost, hobj_cost⟩ := exists_dualCover_le k ha
  refine ⟨η, lam, μ, ω, ?_, ?_⟩
  · rw [isCompactLP2WithYFeasible_iff]
    exact ⟨hp_cost.2.2, hcov, fun i => le_trans (hDualY_spec i).2 (hcap i),
      fun i j => (hDualY_spec i).1.2.2 j, hx, hy,
      fun i => (hDualY_spec i).1.1, fun i j => (hDualY_spec i).1.2.1 j,
      hp_cost.2.1, hp_cost.1⟩
  · rw [compactLP2Obj_def, staticScrflObj_def, worstCaseStaticAssignCost_def]
    linarith

/-- Exact equivalence between `Static-SCRFL` and the 6-variable compact LP with explicit static
assignment variables `y_{ij}`. -/
theorem optStaticSCRFL_eq_optCompactLP2WithY {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) (k : ℕ) :
    optStaticSCRFL cost locF locC k = optCompactLP2WithY cost locF locC k := by
  rw [optStaticSCRFL_def, optCompactLP2WithY_def]
  obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticSCRFLFeasible (F := F) (C := C) k
  obtain ⟨η₀, lam₀, μ₀, ω₀, h₀_lp, _⟩ :=
    exists_compactLP2WithY_of_staticSCRFL cost locF locC k h₀
  apply le_antisymm
  · have hwithY_nonempty :
        { v : ℝ | ∃ x y η lam μ ω,
          IsCompactLP2WithYFeasible locF locC k x y η lam μ ω ∧
          v = compactLP2Obj cost k x μ ω }.Nonempty :=
      ⟨compactLP2Obj cost k x₀ μ₀ ω₀, x₀, y₀, η₀, lam₀, μ₀, ω₀, h₀_lp, rfl⟩
    refine le_csInf hwithY_nonempty ?_
    rintro v ⟨x, y, η, lam, μ, ω, hfeas, rfl⟩
    rw [isCompactLP2WithYFeasible_iff] at hfeas
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hfeas
    have hstatic : IsStaticSCRFLFeasible k x y := by
      rw [isStaticSCRFLFeasible_iff]
      refine ⟨h2, fun i => ?_, h5, h6⟩
      rw [worstCaseScenarioValue_eq_minDualCover k (h6 i)]
      have hp : (η i, lam i) ∈ dualCoverSet (y i) := ⟨h7 i, h8 i, h4 i⟩
      exact le_trans (csInf_le (bddBelow_dualCover_image k (y i)) ⟨(η i, lam i), hp, rfl⟩)
        (h3 i)
    have hwc : worstCaseStaticAssignCost locF locC y k ≤ (k : ℝ) * μ + ∑ j : C, ω j := by
      rw [worstCaseStaticAssignCost_def,
        worstCaseScenarioValue_eq_minDualCover k (clientStaticCost_nonneg locF locC h6)]
      exact csInf_le (bddBelow_dualCover_image k _) ⟨(μ, ω), ⟨h10, h9, h1⟩, rfl⟩
    calc sInf { w : ℝ | ∃ x' y', IsStaticSCRFLFeasible k x' y' ∧
          w = staticScrflObj cost locF locC k x' y' }
        ≤ staticScrflObj cost locF locC k x y := by
          refine csInf_le ⟨0, ?_⟩ ⟨x, y, hstatic, rfl⟩
          rintro w ⟨x', y', h', rfl⟩
          exact staticScrflObj_nonneg hcost locF locC k h'
      _ = firstStageCost cost x + worstCaseStaticAssignCost locF locC y k :=
          staticScrflObj_def cost locF locC k x y
      _ ≤ firstStageCost cost x + ((k : ℝ) * μ + ∑ j : C, ω j) := add_le_add_right hwc _
      _ = compactLP2Obj cost k x μ ω := by
          rw [compactLP2Obj_def]
          ring
  · have hstatic_nonempty :
        { v : ℝ | ∃ x y, IsStaticSCRFLFeasible k x y ∧
          v = staticScrflObj cost locF locC k x y }.Nonempty :=
      ⟨staticScrflObj cost locF locC k x₀ y₀, x₀, y₀, h₀, rfl⟩
    have hwithY_bdd : BddBelow { w : ℝ | ∃ x y η lam μ ω,
        IsCompactLP2WithYFeasible locF locC k x y η lam μ ω ∧
        w = compactLP2Obj cost k x μ ω } := by
      refine ⟨0, ?_⟩
      rintro w ⟨x, y, η, lam, μ, ω, hfeas, rfl⟩
      rw [isCompactLP2WithYFeasible_iff] at hfeas
      obtain ⟨_, _, _, _, hx, _, _, _, hω, hμ⟩ := hfeas
      rw [compactLP2Obj_def]
      exact add_nonneg (add_nonneg (firstStageCost_nonneg hcost hx)
        (mul_nonneg (Nat.cast_nonneg _) hμ))
        (Finset.sum_nonneg fun j _ => hω j)
    refine le_csInf hstatic_nonempty ?_
    rintro v ⟨x, y, hfeas, rfl⟩
    obtain ⟨η, lam, μ, ω, hlp, hobj⟩ :=
      exists_compactLP2WithY_of_staticSCRFL cost locF locC k hfeas
    exact le_trans (csInf_le hwithY_bdd ⟨x, y, η, lam, μ, ω, hlp, rfl⟩) hobj

private lemma counterexample_optStaticSCRFL_le :
    let cost : Bool → ℝ := fun _ => 1
    let locF : Bool → ℝ := fun b => if b then 100 else 0
    let locC : Fin 3 → ℝ := fun j => if j = 2 then 100 else 0
    optStaticSCRFL cost locF locC 1 ≤ 2 := by
  intro cost locF locC
  let x₀ : Bool → ℝ := fun _ => 1
  let y₀ : Bool → Fin 3 → ℝ := fun i j => if i = decide (j = 2) then 1 else 0
  have hfeas : IsStaticSCRFLFeasible 1 x₀ y₀ := by
    rw [isStaticSCRFLFeasible_iff]
    refine ⟨fun j => ?_, fun i => ?_, fun _ => zero_le_one, fun i j => ?_⟩
    · fin_cases j <;> simp [y₀]
    · rw [worstCaseScenarioValue_le_iff]
      intro S hS
      have hle1 : ∀ j : Fin 3, y₀ i j ≤ 1 := by
        intro j
        dsimp only [y₀]
        split_ifs <;> norm_num
      calc ∑ j ∈ S, y₀ i j ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun j _ => hle1 j
        _ = (S.card : ℝ) := by simp
        _ ≤ ((1 : ℕ) : ℝ) := Nat.cast_le.2 hS
        _ = x₀ i := by norm_num [x₀]
    · dsimp only [y₀]
      split_ifs <;> norm_num
  have hcs : ∀ j : Fin 3, clientStaticCost locF locC y₀ j = 0 := by
    intro j
    rw [clientStaticCost_def, Fintype.sum_bool]
    fin_cases j <;> simp [locF, locC, y₀, distFC_def, Real.dist_eq]
  have hwc : worstCaseStaticAssignCost locF locC y₀ 1 = 0 := by
    rw [worstCaseStaticAssignCost_def]
    refine le_antisymm ?_ (worstCaseScenarioValue_nonneg fun S _ => ?_)
    · rw [worstCaseScenarioValue_le_iff]
      intro S _
      simp [hcs]
    · simp [hcs]
  have hobj : staticScrflObj cost locF locC 1 x₀ y₀ = 2 := by
    rw [staticScrflObj_def, firstStageCost_def, Fintype.sum_bool, hwc]
    norm_num [cost, x₀]
  rw [optStaticSCRFL_def]
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨x₀, y₀, hfeas, rfl⟩) (by rw [hobj])
  rintro w ⟨x', y', h', rfl⟩
  exact staticScrflObj_nonneg (fun _ => zero_le_one) locF locC 1 h'

private lemma counterexample_le_optCompactLP2 :
    let cost : Bool → ℝ := fun _ => 1
    let locF : Bool → ℝ := fun b => if b then 100 else 0
    let locC : Fin 3 → ℝ := fun j => if j = 2 then 100 else 0
    3 ≤ optCompactLP2 cost locF locC 1 := by
  intro cost locF locC
  let x₁ : Bool → ℝ := fun i => if i = false then 2 else 1
  let lam₁ : Bool → Fin 3 → ℝ := fun i j => if i = decide (j = 2) then 1 else 0
  have hlp2_ne :
      { v : ℝ | ∃ x η lam μ ω, IsCompactLP2Feasible locF locC 1 x η lam μ ω ∧
        v = compactLP2Obj cost 1 x μ ω }.Nonempty := by
    refine ⟨compactLP2Obj cost 1 x₁ 0 (fun _ => 0), x₁, (fun _ => 0), lam₁, 0, (fun _ => 0),
      ?_, rfl⟩
    rw [isCompactLP2Feasible_iff]
    refine ⟨fun j => ?_, fun j => ?_, fun i => ?_, fun i => ?_, fun _ => le_rfl,
      fun i j => ?_, fun _ => le_rfl, le_rfl⟩
    · rw [Fintype.sum_bool]
      fin_cases j <;> simp [locF, locC, lam₁, distFC_def, Real.dist_eq]
    · rw [Fintype.sum_bool]
      fin_cases j <;> simp [lam₁]
    · cases i <;> simp [x₁, lam₁, Fin.sum_univ_three]
      norm_num
    · cases i <;> norm_num [x₁]
    · dsimp only [lam₁]
      split_ifs <;> norm_num
  rw [optCompactLP2_def]
  refine le_csInf hlp2_ne ?_
  rintro v ⟨x, η, lam, μ, ω, hfeas, rfl⟩
  rw [isCompactLP2Feasible_iff] at hfeas
  obtain ⟨hdist, hcov, hcap, _, hη, hlam, hω, hμ⟩ := hfeas
  let M : ℝ := ((1 : ℕ) : ℝ) * μ + ∑ j : Fin 3, ω j
  have hM_eq : M = μ + ω 0 + ω 1 + ω 2 := by
    dsimp only [M]
    rw [Nat.cast_one, one_mul, Fin.sum_univ_three]
    ring
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hμ) (Finset.sum_nonneg fun j _ => hω j)
  have hdist0 : 100 * (η true + lam true 0) ≤ μ + ω 0 := by
    have h := hdist 0
    rw [Fintype.sum_bool] at h
    simpa [locF, locC, distFC_def, Real.dist_eq] using h
  have hdist2 : 100 * (η false + lam false 2) ≤ μ + ω 2 := by
    have h := hdist 2
    rw [Fintype.sum_bool] at h
    simpa [locF, locC, distFC_def, Real.dist_eq] using h
  have hη_true : 100 * η true ≤ M := by
    have h1 := hω 1
    have h2 := hω 2
    have hl := hlam true 0
    linarith
  have hη_false : 100 * η false ≤ M := by
    have h0 := hω 0
    have h1 := hω 1
    have hl := hlam false 2
    linarith
  have hcov0 : 1 ≤ (η true + lam true 0) + (η false + lam false 0) := by
    have h := hcov 0
    rwa [Fintype.sum_bool] at h
  have hcov1 : 1 ≤ (η true + lam true 1) + (η false + lam false 1) := by
    have h := hcov 1
    rwa [Fintype.sum_bool] at h
  have hcov2 : 1 ≤ (η true + lam true 2) + (η false + lam false 2) := by
    have h := hcov 2
    rwa [Fintype.sum_bool] at h
  have hcap_false : η false + lam false 0 + lam false 1 + lam false 2 ≤ x false := by
    have h := hcap false
    rw [Nat.cast_one, one_mul, Fin.sum_univ_three] at h
    linarith
  have hcap_true : η true + lam true 0 + lam true 1 + lam true 2 ≤ x true := by
    have h := hcap true
    rw [Nat.cast_one, one_mul, Fin.sum_univ_three] at h
    linarith
  have hobj_eq : compactLP2Obj cost 1 x μ ω = x true + x false + M := by
    rw [compactLP2Obj_def, firstStageCost_def, Fintype.sum_bool]
    dsimp only [cost, M]
    ring
  linarith

/-- Concrete counterexample showing that the reduced 5-variable compact LP (`LP2`) can have
strictly larger optimal value than both `Static-SCRFL` and the 6-variable compact LP. -/
theorem exists_optStaticSCRFL_lt_optCompactLP2 :
    ∃ (cost : Bool → ℝ) (locF : Bool → ℝ) (locC : Fin 3 → ℝ) (k : ℕ),
      (∀ i, 0 ≤ cost i) ∧
      optStaticSCRFL cost locF locC k < optCompactLP2 cost locF locC k ∧
      optCompactLP2WithY cost locF locC k < optCompactLP2 cost locF locC k := by
  let cost : Bool → ℝ := fun _ => 1
  let locF : Bool → ℝ := fun b => if b then 100 else 0
  let locC : Fin 3 → ℝ := fun j => if j = 2 then 100 else 0
  have hcost : ∀ i : Bool, 0 ≤ cost i := fun _ => zero_le_one
  have hle : optStaticSCRFL cost locF locC 1 ≤ 2 := counterexample_optStaticSCRFL_le
  have hge : 3 ≤ optCompactLP2 cost locF locC 1 := counterexample_le_optCompactLP2
  have hlt1 : optStaticSCRFL cost locF locC 1 < optCompactLP2 cost locF locC 1 := by linarith
  have hlt2 : optCompactLP2WithY cost locF locC 1 < optCompactLP2 cost locF locC 1 := by
    rw [← optStaticSCRFL_eq_optCompactLP2WithY hcost]
    exact hlt1
  exact ⟨cost, locF, locC, 1, hcost, hlt1, hlt2⟩

end CompactLPEquivalences

end Papers.arxiv_2011_04925
end
