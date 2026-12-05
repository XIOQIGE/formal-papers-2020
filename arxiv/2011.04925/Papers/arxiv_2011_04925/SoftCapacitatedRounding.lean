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

public import Papers.arxiv_2011_04925.SoftCapacitatedClustering
public import Papers.arxiv_2011_04925.SoftCapacitatedStatic

import Papers.arxiv_2011_04925.BipartiteRounding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LP Rounding for Soft-Capacitated Robust Facility Location

This module formalizes the bipartite transportation rounding step and main approximation bounds
for `(SCRFL)` in El Housni, Goyal, and Shmoys (`arXiv:2011.04925v1`), combining the
$\alpha$-filtering (`SoftCapacitatedFiltering`) and greedy facility clustering / supply rounding
(`SoftCapacitatedClustering`) with integral bipartite matching (`BipartiteRounding`) and the
static approximation theorems (`SoftCapacitatedStatic`).

## Main declarations

- `exists_scrfl_rounding_of_static_alpha`, `scrflObj_roundStaticSCRFL_half`: greedy clustering,
  capacity rounding, and bipartite transportation rounding via
  `exists_integral_bipartite_matching_le` achieving $(4 / \alpha, 3 / (1 - \alpha))$ and $(8, 6)$
  approximation factors.
- `optSCRFL_le_eight_mul_optStaticSCRFL`, `optSCRFL_le_twelve_mul_optStaticSCRFL`: constant-factor
  rounding guarantees `optSCRFL ≤ 8 * optStaticSCRFL` and `optSCRFL ≤ 12 * optStaticSCRFL`.
- `optSCRFL_le_eight_mul_optLPSCRFL_of_eq_one`, `optSCRFL_le_optLPSCRFL_of_eq_one`,
  `optSCRFL_le_eight_const_optLPSCRFL_of_eq_two`, `optSCRFL_le_const_optLPSCRFL_of_eq_two`:
  constant-factor approximations for $k = 1$ and $k = 2$.
- `optSCRFL_le_log_approx_optLPSCRFL`, `optSCRFL_le_twelve_mul_log_approx_optLPSCRFL`,
  `exists_scrfl_log_approx_of_lp`: $O(\log k / \log \log k)$-approximation for `(SCRFL)`
  relative to `(LP-SCRFL)` for $k \ge 3$.
- `exists_integral_static_scrfl_bad_gap`: concrete separation instance showing that an integral
  static assignment policy can be strictly worse than a scenario-adaptive integral policy
  (`samplepaper.tex:894`).
- `exists_nontrivial_scrfl_rounding_instance`: joint non-vacuity witness on a genuine
  nontrivial instance with fractional static capacities and strictly positive optimal values.

## Source correspondence

- `samplepaper.tex` (`arXiv:2011.04925v1`):
  - Section 3.2 (lines 886–894): Theorem 4 and remark on non-static integral second-stage
    assignments (line 894).
  - Appendix B (lines 1016–1050): bipartite transportation integrality completing the rounding of
    `(Static-SCRFL)` to `(SCRFL)`.
-/

public section

namespace Papers.arxiv_2011_04925

open scoped BigOperators

section BipartiteRoundingAndMainTheorems

private lemma sigma_fin_eq {F : Type*} {cap : F → ℕ} {x y : (i : F) × Fin (cap i)}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨i, rx⟩
  rcases y with ⟨j, ry⟩
  dsimp only at h1 h2
  subst h1
  congr 1
  exact Fin.ext h2

private theorem exists_scrfl_of_normalized_static {F C X : Type*} [Fintype F]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) (k : ℕ) (xInt : F → ℕ)
    {yNorm : F → C → ℝ} (hy_nn : ∀ i j, 0 ≤ yNorm i j) (hy_sum1 : ∀ j, ∑ i : F, yNorm i j = 1)
    (hy_cap : ∀ S : Finset C, S.card ≤ k → ∀ i : F, ∑ j ∈ S, yNorm i j ≤ (xInt i : ℝ)) :
    ∃ yInt : Finset C → F → C → ℝ,
      IsSCRFLFeasible k xInt yInt ∧
      (∀ S i j, yInt S i j = 0 ∨ yInt S i j = 1) ∧
      (∀ S : Finset C, S.card ≤ k →
        scenarioAssignCost locF locC yInt S ≤ ∑ j ∈ S, clientStaticCost locF locC yNorm j) := by
  classical
  have hex_S : ∀ S : Finset C, S.card ≤ k → ∃ yS : F → C → ℝ,
      (∀ j ∈ S, 1 ≤ ∑ i : F, yS i j) ∧
      (∀ i : F, ∑ j ∈ S, yS i j ≤ (xInt i : ℝ)) ∧
      (∀ i j, yS i j = 0 ∨ yS i j = 1) ∧
      (∑ i : F, ∑ j ∈ S, distFC locF locC i j * yS i j ≤
        ∑ j ∈ S, clientStaticCost locF locC yNorm j) := by
    intro S hS
    let A := { j : C // j ∈ S }
    let B := (i : F) × Fin (xInt i)
    let f : A → B → ℝ := fun a b => yNorm b.1 a.1 / (xInt b.1 : ℝ)
    let w : A → B → ℝ := fun a b => distFC locF locC b.1 a.1
    have hy_zero_of_x0 : ∀ i : F, ∀ a : A, xInt i = 0 → yNorm i a.1 = 0 := fun i a hx0 => by
      have hle : yNorm i a.1 ≤ ∑ j ∈ S, yNorm i j :=
        Finset.single_le_sum (fun j _ => hy_nn i j) a.2
      have hcap0 := hy_cap S hS i
      rw [hx0, Nat.cast_zero] at hcap0
      exact le_antisymm (le_trans hle hcap0) (hy_nn i a.1)
    have hf : IsFracBipartiteMatching f := by
      rw [isFracBipartiteMatching_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro a b
        exact div_nonneg (hy_nn b.1 a.1) (Nat.cast_nonneg _)
      · intro a
        dsimp only [f]
        rw [Fintype.sum_sigma]
        calc ∑ i : F, ∑ _r : Fin (xInt i), yNorm i a.1 / (xInt i : ℝ)
            = ∑ i : F, yNorm i a.1 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rcases Nat.eq_zero_or_pos (xInt i) with hx0 | hxpos
              · simp [hx0, hy_zero_of_x0 i a hx0]
              · have hne : (xInt i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hxpos)
                simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hne]
          _ = 1 := hy_sum1 a.1
      · intro b
        dsimp only [f]
        have hpos : 0 < xInt b.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) b.2.isLt
        have hxpos : (0 : ℝ) < (xInt b.1 : ℝ) := by exact_mod_cast hpos
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_one hxpos]
        calc ∑ a : A, yNorm b.1 a.1
            = ∑ j ∈ S, yNorm b.1 j := Finset.sum_coe_sort S (fun j => yNorm b.1 j)
          _ ≤ (xInt b.1 : ℝ) := hy_cap S hS b.1
    obtain ⟨m, hm_inj, hm_le⟩ := exists_integral_bipartite_matching_le w hf
    let yS : F → C → ℝ := fun i j =>
      if hj : j ∈ S then if (m ⟨j, hj⟩).1 = i then 1 else 0 else 0
    refine ⟨yS, ?_, ?_, ?_, ?_⟩
    · intro j hj
      dsimp only [yS]
      simp only [hj, ↓reduceDIte, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, le_rfl]
    · intro i
      let T : Finset A := Finset.univ.filter (fun a : A => (m a).1 = i)
      have hcard_le : T.card ≤ xInt i := by
        have hcard_fin : T.card ≤ (Finset.range (xInt i)).card := by
          refine Finset.card_le_card_of_injOn (fun a => (m a).2.1) ?_ ?_
          · intro a ha
            have ha' : (m a).1 = i := (Finset.mem_filter.1 ha).2
            dsimp only
            rw [Finset.mem_coe, Finset.mem_range, ← ha']
            exact (m a).2.isLt
          · intro a₁ ha₁ a₂ ha₂ heq
            have h1 : (m a₁).1 = i := (Finset.mem_filter.1 ha₁).2
            have h2 : (m a₂).1 = i := (Finset.mem_filter.1 ha₂).2
            exact hm_inj (sigma_fin_eq (h1.trans h2.symm) heq)
        simpa using hcard_fin
      have hsum_eq : ∑ j ∈ S, yS i j = (T.card : ℝ) := by
        rw [← Finset.sum_coe_sort S (fun j => yS i j)]
        have hterm : ∀ a : A, yS i a.1 = if (m a).1 = i then (1 : ℝ) else 0 := fun a => by
          simp [yS, a.2]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_one]
        rfl
      rw [hsum_eq]
      exact_mod_cast hcard_le
    · intro i j
      dsimp only [yS]
      split_ifs <;> simp
    · have hlhs : ∑ i : F, ∑ j ∈ S, distFC locF locC i j * yS i j = ∑ a : A, w a (m a) := by
        rw [Finset.sum_comm, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hterm : ∀ i : F, distFC locF locC i a.1 * yS i a.1 =
            if (m a).1 = i then distFC locF locC i a.1 else 0 := fun i => by
          dsimp only [yS]
          simp only [a.2, ↓reduceDIte]
          split_ifs <;> simp
        simp_rw [hterm]
        rw [Finset.sum_eq_single (m a).1]
        · simp [w]
        · intro i _ hne; simp [hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hrhs : ∑ a : A, ∑ b : B, w a b * f a b =
          ∑ j ∈ S, clientStaticCost locF locC yNorm j := by
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_sigma, clientStaticCost_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases Nat.eq_zero_or_pos (xInt i) with hx0 | hxpos
        · simp [f, hx0, hy_zero_of_x0 i a hx0]
        · have hne : (xInt i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hxpos)
          simp only [w, f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hne]
      linarith
  choose yChoice hy_cov hy_cap_S hy_01 hy_cost using hex_S
  let yInt : Finset C → F → C → ℝ := fun S i j =>
    if hS : S.card ≤ k then yChoice S hS i j else 0
  refine ⟨yInt, ?_, ?_, ?_⟩
  · rw [isSCRFLFeasible_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro S hS j hj
      simp only [yInt, hS, ↓reduceDIte]
      exact hy_cov S hS j hj
    · intro S hS i
      simp only [yInt, hS, ↓reduceDIte]
      exact hy_cap_S S hS i
    · intro S hS i j _
      simp only [yInt, hS, ↓reduceDIte]
      rcases hy_01 S hS i j with h0 | h1 <;> linarith
  · intro S i j
    dsimp only [yInt]
    split_ifs with hS
    · exact hy_01 S hS i j
    · exact Or.inl rfl
  · intro S hS
    rw [scenarioAssignCost_def]
    simp only [yInt, hS, ↓reduceDIte]
    exact hy_cost S hS

/-- Parameterized filtering and clustering rounding: for `1 ≤ k` and `α ∈ (0, 1)`, any feasible
solution `(x, y)` of `Static-SCRFL` rounds to an integral capacity vector `xInt : F → ℕ`
and an integral `{0, 1}`-valued second-stage policy `yInt` feasible for `SCRFL` with
objective at most
`(4 / α) * firstStageCost cost x + (3 / (1 - α)) * worstCaseStaticAssignCost locF locC y k`. -/
theorem exists_scrfl_rounding_of_static_alpha {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i) (locF : F → X)
    (locC : C → X) {k : ℕ} (hk : 1 ≤ k) {x : F → ℝ} {y : F → C → ℝ}
    (hfeas : IsStaticSCRFLFeasible k x y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (xInt : F → ℕ) (yInt : Finset C → F → C → ℝ),
      IsSCRFLFeasible k xInt yInt ∧
      (∀ S i j, yInt S i j = 0 ∨ yInt S i j = 1) ∧
      scrflObj cost locF locC k xInt yInt ≤
        (4 / α) * firstStageCost cost x +
          (3 / (1 - α)) * worstCaseStaticAssignCost locF locC y k := by
  have hfeas' := hfeas
  rw [isStaticSCRFLFeasible_iff] at hfeas'
  obtain ⟨hy_cov, _, _, hy_nn⟩ := hfeas'
  have hfilt := filtered_isStaticSCRFLFeasible locF locC hfeas hα0 hα1
  let g := filterRadius locF locC y α
  obtain ⟨xInt, yNorm, hxInt_cost, hyN_nn, hyN_sum1, hyN_cap, hyN_cost⟩ :=
    exists_rounded_fractional_of_g_close hcost locF locC hk hfilt
      (fun j => filterRadius_nonneg locF locC y α j)
      (fun i j hpos => distFC_le_filterRadius_of_filteredAssign_pos locF locC hpos)
  obtain ⟨yInt, hyInt_feas, hyInt_01, hyInt_cost⟩ :=
    exists_scrfl_of_normalized_static locF locC k xInt hyN_nn hyN_sum1 hyN_cap
  refine ⟨xInt, yInt, hyInt_feas, hyInt_01, ?_⟩
  rw [scrflObj_def]
  have h1st : intFirstStageCost cost xInt ≤ (4 / α) * firstStageCost cost x := by
    calc intFirstStageCost cost xInt
        ≤ 4 * firstStageCost cost (filteredSupply x α) := hxInt_cost
      _ = 4 * ((1 / α) * firstStageCost cost x) := by rw [firstStageCost_filteredSupply]
      _ = (4 / α) * firstStageCost cost x := by ring
  have h2nd : worstCaseAssignCost locF locC yInt k ≤
      (3 / (1 - α)) * worstCaseStaticAssignCost locF locC y k := by
    rw [worstCaseAssignCost_def, worstCaseStaticAssignCost_def, worstCaseScenarioValue_le_iff]
    intro S hS
    refine le_trans (hyInt_cost S hS) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_worstCaseScenarioValue (fun S' => ∑ j ∈ S', clientStaticCost locF locC y j) hS)
      (div_nonneg (by norm_num) (le_of_lt (sub_pos.2 hα1))))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc clientStaticCost locF locC yNorm j
        ≤ 3 * g j := hyN_cost j
      _ ≤ 3 * ((1 / (1 - α)) * clientStaticCost locF locC y j) :=
          mul_le_mul_of_nonneg_left (filterRadius_le_inv_one_sub_mul_clientStaticCost
            locF locC hy_nn hα0 hα1 (hy_cov j)) (by norm_num)
      _ = (3 / (1 - α)) * clientStaticCost locF locC y j := by ring
  exact add_le_add h1st h2nd

/-- Choosing `α = 1 / 2` in filtering-clustering rounding yields a feasible `SCRFL`
solution with integral capacities and `{0, 1}` second-stage assignments of cost at most
`8 * opt₁ + 6 * opt₂` and hence at most `8` (and `12`) times the `Static-SCRFL`
objective. -/
theorem scrflObj_roundStaticSCRFL_half {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i) (locF : F → X)
    (locC : C → X) (k : ℕ) {x : F → ℝ} {y : F → C → ℝ}
    (hfeas : IsStaticSCRFLFeasible k x y) :
    ∃ (xInt : F → ℕ) (yInt : Finset C → F → C → ℝ),
      IsSCRFLFeasible k xInt yInt ∧
      (∀ S i j, yInt S i j = 0 ∨ yInt S i j = 1) ∧
      scrflObj cost locF locC k xInt yInt ≤
        8 * firstStageCost cost x + 6 * worstCaseStaticAssignCost locF locC y k ∧
      scrflObj cost locF locC k xInt yInt ≤ 8 * staticScrflObj cost locF locC k x y ∧
      scrflObj cost locF locC k xInt yInt ≤ 12 * staticScrflObj cost locF locC k x y := by
  have hfeas' := hfeas
  rw [isStaticSCRFLFeasible_iff] at hfeas'
  obtain ⟨_, _, hx_nn, hy_nn⟩ := hfeas'
  have h1st_nn : 0 ≤ firstStageCost cost x := firstStageCost_nonneg hcost hx_nn
  have h2nd_nn : 0 ≤ worstCaseStaticAssignCost locF locC y k := by
    rw [worstCaseStaticAssignCost_def]
    exact worstCaseScenarioValue_nonneg fun S _ =>
      Finset.sum_nonneg fun j _ => clientStaticCost_nonneg locF locC hy_nn j
  have hst_nn : 0 ≤ staticScrflObj cost locF locC k x y :=
    staticScrflObj_nonneg hcost locF locC k hfeas
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hobj0 : scrflObj cost locF locC 0 (0 : F → ℕ) 0 = 0 := by
      rw [scrflObj_def, intFirstStageCost_def, worstCaseAssignCost_def,
        worstCaseScenarioValue_def]
      simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_add]
      apply le_antisymm
      · rw [← worstCaseScenarioValue_def, worstCaseScenarioValue_le_iff]
        intro S hS
        have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
        rw [scenarioAssignCost_def, hS0]
        simp
      · rw [← worstCaseScenarioValue_def]
        exact worstCaseScenarioValue_nonneg fun S _ => by
          rw [scenarioAssignCost_def]
          exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by simp
    refine ⟨0, 0, ?_, fun _ _ _ => Or.inl rfl, by linarith, by linarith, by linarith⟩
    rw [isSCRFLFeasible_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro S hS j hj
      have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
      simp [hS0] at hj
    · intro S hS i
      have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
      simp [hS0]
    · intro S hS i j hj
      have hS0 : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
      simp [hS0] at hj
  · obtain ⟨xInt, yInt, hyInt_feas, hyInt_01, hbound⟩ :=
      exists_scrfl_rounding_of_static_alpha hcost locF locC hk hfeas
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [show (4 : ℝ) / (1 / 2 : ℝ) = 8 by norm_num,
      show (3 : ℝ) / (1 - (1 / 2 : ℝ)) = 6 by norm_num] at hbound
    rw [staticScrflObj_def] at hst_nn ⊢
    refine ⟨xInt, yInt, hyInt_feas, hyInt_01, hbound, by linarith, by linarith⟩

/-- Rounding a static soft-capacitated policy loses at most a factor of `8` relative to
`Static-SCRFL`. -/
theorem optSCRFL_le_eight_mul_optStaticSCRFL {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) (k : ℕ) :
    optSCRFL cost locF locC k ≤ 8 * optStaticSCRFL cost locF locC k := by
  rw [optSCRFL_def, optStaticSCRFL_def]
  obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticSCRFLFeasible (F := F) (C := C) k
  let S_int := { v : ℝ | ∃ x y, IsSCRFLFeasible k x y ∧ v = scrflObj cost locF locC k x y }
  let S_st := { v : ℝ | ∃ x y,
    IsStaticSCRFLFeasible k x y ∧ v = staticScrflObj cost locF locC k x y }
  have hst_ne : S_st.Nonempty := ⟨staticScrflObj cost locF locC k x₀ y₀, x₀, y₀, h₀, rfl⟩
  have hint_bdd : BddBelow S_int :=
    ⟨0, fun _ ⟨_, _, hxy, hv⟩ => hv ▸ scrflObj_nonneg hcost hxy⟩
  have hdiv : sInf S_int / 8 ≤ sInf S_st := by
    refine le_csInf hst_ne ?_
    rintro v ⟨x, y, hfeas, rfl⟩
    obtain ⟨xInt, yInt, hyInt_feas, _, _, hle8, _⟩ :=
      scrflObj_roundStaticSCRFL_half hcost locF locC k hfeas
    have hinf := csInf_le hint_bdd ⟨xInt, yInt, hyInt_feas, rfl⟩
    linarith
  change sInf S_int ≤ 8 * sInf S_st
  linarith

/-- Rounding a static soft-capacitated policy loses at most a factor of `12` relative to
`Static-SCRFL`. -/
theorem optSCRFL_le_twelve_mul_optStaticSCRFL {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) (k : ℕ) :
    optSCRFL cost locF locC k ≤ 12 * optStaticSCRFL cost locF locC k := by
  obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticSCRFLFeasible (F := F) (C := C) k
  have hst_nn : 0 ≤ optStaticSCRFL cost locF locC k := by
    rw [optStaticSCRFL_def]
    exact le_csInf ⟨staticScrflObj cost locF locC k x₀ y₀, x₀, y₀, h₀, rfl⟩
      (fun _ ⟨_, _, hxy, hv⟩ => hv ▸ staticScrflObj_nonneg hcost locF locC k hxy)
  have h8 := optSCRFL_le_eight_mul_optStaticSCRFL hcost locF locC k
  linarith

/-- For `k = 1`, rounding the optimal static policy yields an `8`-approximation to `SCRFL`
relative to `(LP-SCRFL)`. -/
theorem optSCRFL_le_eight_mul_optLPSCRFL_of_eq_one {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) :
    optSCRFL cost locF locC 1 ≤ 8 * optLPSCRFL cost locF locC 1 := by
  rw [← optStaticSCRFL_eq_optLPSCRFL_of_eq_one hcost locF locC]
  exact optSCRFL_le_eight_mul_optStaticSCRFL hcost locF locC 1

/-- For `k = 1`, rounding the optimal static policy yields a `12`-approximation to `SCRFL`
relative to `(LP-SCRFL)`. -/
theorem optSCRFL_le_optLPSCRFL_of_eq_one {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) :
    optSCRFL cost locF locC 1 ≤ 12 * optLPSCRFL cost locF locC 1 := by
  rw [← optStaticSCRFL_eq_optLPSCRFL_of_eq_one hcost locF locC]
  exact optSCRFL_le_twelve_mul_optStaticSCRFL hcost locF locC 1

/-- For `k = 2`, combining static approximation with rounding yields
`optSCRFL ≤ 936 * optLPSCRFL`. -/
theorem optSCRFL_le_eight_const_optLPSCRFL_of_eq_two {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) :
    optSCRFL cost locF locC 2 ≤ 936 * optLPSCRFL cost locF locC 2 := by
  have h1 := optSCRFL_le_eight_mul_optStaticSCRFL hcost locF locC 2
  have h2 := optStaticSCRFL_le_const_optLPSCRFL_of_eq_two hcost locF locC
  linarith

/-- For `k = 2`, combining static approximation with capacity-clustering rounding yields
`optSCRFL ≤ 1404 * optLPSCRFL`. -/
theorem optSCRFL_le_const_optLPSCRFL_of_eq_two {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) :
    optSCRFL cost locF locC 2 ≤ 1404 * optLPSCRFL cost locF locC 2 := by
  have h1 := optSCRFL_le_twelve_mul_optStaticSCRFL hcost locF locC 2
  have h2 := optStaticSCRFL_le_const_optLPSCRFL_of_eq_two hcost locF locC
  linarith

/-- Soft-capacitated rounding bound: for `3 ≤ k`, rounding a near-optimal static policy gives
`optSCRFL ≤ 1576 * (Real.log k / Real.log (Real.log k)) * optLPSCRFL`. -/
theorem optSCRFL_le_log_approx_optLPSCRFL {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) {k : ℕ} (hk : 3 ≤ k) :
    optSCRFL cost locF locC k ≤
      1576 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) *
        optLPSCRFL cost locF locC k := by
  have h1 := optSCRFL_le_eight_mul_optStaticSCRFL hcost locF locC k
  have h2 := optStaticSCRFL_le_log_approx_optLPSCRFL hcost locF locC hk
  linarith

/-- Twelve-factor capacity-clustering variant of the soft-capacitated rounding bound: for `3 ≤ k`,
`optSCRFL ≤ 2364 * (Real.log k / Real.log (Real.log k)) * optLPSCRFL`. -/
theorem optSCRFL_le_twelve_mul_log_approx_optLPSCRFL {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) {k : ℕ} (hk : 3 ≤ k) :
    optSCRFL cost locF locC k ≤
      2364 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) *
        optLPSCRFL cost locF locC k := by
  have h1 := optSCRFL_le_twelve_mul_optStaticSCRFL hcost locF locC k
  have h2 := optStaticSCRFL_le_log_approx_optLPSCRFL hcost locF locC hk
  linarith

/-- Constructive soft-capacitated rounding corollary: for `3 ≤ k`, any feasible `(LP-SCRFL)`
solution `(x, y)` can be rounded via an intermediate static policy to an integral feasible
`SCRFL` solution `(xInt, yInt)` with `{0, 1}` assignments and objective at most
`1576 * (Real.log k / Real.log (Real.log k))` (and `2364 * ...`) times `lpScrflObj`. -/
theorem exists_scrfl_log_approx_of_lp {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) {k : ℕ} (hk : 3 ≤ k)
    {x : F → ℝ} {y : Finset C → F → C → ℝ} (hfeas : IsLPSCRFLFeasible k x y) :
    ∃ (xInt : F → ℕ) (yInt : Finset C → F → C → ℝ),
      IsSCRFLFeasible k xInt yInt ∧
      (∀ S i j, yInt S i j = 0 ∨ yInt S i j = 1) ∧
      scrflObj cost locF locC k xInt yInt ≤
        1576 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) *
          lpScrflObj cost locF locC k x y ∧
      scrflObj cost locF locC k xInt yInt ≤
        2364 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) *
          lpScrflObj cost locF locC k x y := by
  rw [isLPSCRFLFeasible_iff] at hfeas
  obtain ⟨xs, ys, hs1, hs2, hs3, hs4, hstat_bound⟩ :=
    exists_static_scrfl_log_approx hcost hk hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2 locF locC
  have hstat_feas : IsStaticSCRFLFeasible k xs ys :=
    (isStaticSCRFLFeasible_iff k xs ys).2 ⟨hs1, hs2, hs3, hs4⟩
  obtain ⟨xInt, yInt, hyInt_feas, hyInt_01, _, hle8, hle12⟩ :=
    scrflObj_roundStaticSCRFL_half hcost locF locC k hstat_feas
  rw [staticScrflObj_def] at hle8 hle12
  rw [lpScrflObj_def]
  refine ⟨xInt, yInt, hyInt_feas, hyInt_01, ?_, ?_⟩ <;> linarith

end BipartiteRoundingAndMainTheorems

section IntegralStaticGapAndNonVacuity

private lemma badGap_optSCRFL_le :
    let cost : Fin 3 → ℝ := fun _ => 1000
    let locF : Fin 3 → ℝ := fun i => (i : ℝ) * 600
    let locC : Fin 3 → ℝ := fun j => (j : ℝ) * 600
    optSCRFL cost locF locC 2 ≤ 2600 := by
  intro cost locF locC
  let x₀ : Fin 3 → ℕ := fun i => if i = 1 then 0 else 1
  let y₀ : Finset (Fin 3) → Fin 3 → Fin 3 → ℝ := fun S i j =>
    if j ∈ S then
      if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then
        if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0
      else if (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then
        if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0
      else
        if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0
    else 0
  have hnot_all : ∀ {S : Finset (Fin 3)}, S.card ≤ 2 →
      ¬((0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S) := by
    intro S hS ⟨h0, h1, h2⟩
    have hsub : (Finset.univ : Finset (Fin 3)) ⊆ S := by
      intro x _; fin_cases x <;> assumption
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  have hy₀_nn : ∀ S i j, 0 ≤ y₀ S i j := fun S i j => by
    dsimp only [y₀]; split_ifs <;> norm_num
  have hfeas : IsSCRFLFeasible 2 x₀ y₀ := by
    rw [isSCRFLFeasible_iff]
    refine ⟨?_, ?_, fun S _ i j _ => hy₀_nn S i j⟩
    · intro S hS j hj
      have hall := hnot_all hS
      rw [Fin.sum_univ_three]
      by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
        by_cases h2 : (2 : Fin 3) ∈ S
      · exact absurd ⟨h0, h1, h2⟩ hall
      · fin_cases j <;> simp_all [y₀]
      · fin_cases j <;> simp_all [y₀]
      · fin_cases j <;> simp_all [y₀]
      · fin_cases j <;> simp_all [y₀]
      · fin_cases j <;> simp_all [y₀]
      · fin_cases j <;> simp_all [y₀]
      · fin_cases j <;> simp_all [y₀]
    · intro S hS i
      have hall := hnot_all hS
      calc ∑ j ∈ S, y₀ S i j
          ≤ ∑ j : Fin 3, y₀ S i j := Finset.sum_le_univ_sum_of_nonneg fun j => hy₀_nn S i j
        _ ≤ (x₀ i : ℝ) := by
            rw [Fin.sum_univ_three]
            by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
              by_cases h2 : (2 : Fin 3) ∈ S
            · exact absurd ⟨h0, h1, h2⟩ hall
            · fin_cases i <;> simp [y₀, x₀, h0, h1, h2]
            · fin_cases i <;> simp [y₀, x₀, h0, h1, h2]
            · fin_cases i <;> simp [y₀, x₀, h0, h1, h2]
            · fin_cases i <;> simp [y₀, x₀, h0, h1, h2]
            · fin_cases i <;> simp [y₀, x₀, h0, h1, h2]
            · fin_cases i <;> simp [y₀, x₀, h0, h1, h2]
            · fin_cases i <;> simp [y₀, x₀, h0, h1, h2]
  have hobj : scrflObj cost locF locC 2 x₀ y₀ ≤ 2600 := by
    rw [scrflObj_def, intFirstStageCost_def, Fin.sum_univ_three]
    have h1st : cost 0 * (x₀ 0 : ℝ) + cost 1 * (x₀ 1 : ℝ) + cost 2 * (x₀ 2 : ℝ) = 2000 := by
      norm_num [cost, x₀]
    have h2nd : worstCaseAssignCost locF locC y₀ 2 ≤ 600 := by
      rw [worstCaseAssignCost_def, worstCaseScenarioValue_le_iff]
      intro S hS
      have hall := hnot_all hS
      rw [scenarioAssignCost_def]
      calc ∑ i : Fin 3, ∑ j ∈ S, distFC locF locC i j * y₀ S i j
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, distFC locF locC i j * y₀ S i j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_univ_sum_of_nonneg fun j =>
              mul_nonneg (distFC_nonneg _ _ _ _) (hy₀_nn S i j)
        _ ≤ 600 := by
            simp only [Fin.sum_univ_three]
            by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
              by_cases h2 : (2 : Fin 3) ∈ S
            · exact absurd ⟨h0, h1, h2⟩ hall
            · simp [y₀, locF, locC, distFC_def, Real.dist_eq, h0, h1, h2]; norm_num
            · simp [y₀, locF, locC, distFC_def, Real.dist_eq, h0, h1, h2]
            · simp [y₀, locF, locC, distFC_def, Real.dist_eq, h0, h1, h2]
            · simp [y₀, locF, locC, distFC_def, Real.dist_eq, h0, h1, h2]
            · simp [y₀, locF, locC, distFC_def, Real.dist_eq, h0, h1, h2]
            · simp [y₀, locF, locC, distFC_def, Real.dist_eq, h0, h1, h2]
            · simp [y₀, locF, locC, distFC_def, Real.dist_eq, h0, h1, h2]
    linarith
  rw [optSCRFL_def]
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨x₀, y₀, hfeas, rfl⟩) hobj
  rintro w ⟨x', y', h', rfl⟩
  exact scrflObj_nonneg (fun _ => by norm_num [cost]) h'

private lemma badGap_integral_static_ge :
    let cost : Fin 3 → ℝ := fun _ => 1000
    let locF : Fin 3 → ℝ := fun i => (i : ℝ) * 600
    let locC : Fin 3 → ℝ := fun j => (j : ℝ) * 600
    ∀ (x : Fin 3 → ℕ) (y : Fin 3 → Fin 3 → ℝ),
      IsStaticSCRFLFeasible 2 (fun i => (x i : ℝ)) y →
      (∀ i j, y i j = 0 ∨ y i j = 1) →
      3000 ≤ staticScrflObj cost locF locC 2 (fun i => (x i : ℝ)) y := by
  intro cost locF locC x y hfeas hy01
  rw [isStaticSCRFLFeasible_iff] at hfeas
  obtain ⟨hcov, hcap, _, hy_nn⟩ := hfeas
  let s : Fin 3 → ℝ := fun i => y i 0 + y i 1 + y i 2
  have hs_vals : ∀ i : Fin 3, s i = 0 ∨ s i = 1 ∨ s i = 2 ∨ s i = 3 := fun i => by
    rcases hy01 i 0 with h0 | h0 <;> rcases hy01 i 1 with h1 | h1 <;>
      rcases hy01 i 2 with h2 | h2 <;> simp [s, h0, h1, h2] <;> norm_num
  have hpair_cap : ∀ (i : Fin 3) {a b : Fin 3}, a ≠ b → y i a + y i b ≤ (x i : ℝ) := by
    intro i a b hab
    have h := worstCaseScenarioValue_le_iff.1 (hcap i) ({a, b} : Finset (Fin 3))
      Finset.card_le_two
    rwa [Finset.sum_pair hab] at h
  have hs_cap : ∀ i : Fin 3, 2 * s i ≤ 3 * (x i : ℝ) := fun i => by
    have h01 := hpair_cap i (by decide : (0 : Fin 3) ≠ 1)
    have h02 := hpair_cap i (by decide : (0 : Fin 3) ≠ 2)
    have h12 := hpair_cap i (by decide : (1 : Fin 3) ≠ 2)
    dsimp only [s]
    linarith
  have hx_ge1 : ∀ i : Fin 3, 1 ≤ s i → (1 : ℝ) ≤ (x i : ℝ) := by
    intro i hsi
    have h := hs_cap i
    by_contra hlt
    have hlt1 : x i < 1 := by exact_mod_cast (not_le.1 hlt)
    have hx0 : (x i : ℝ) = 0 := by exact_mod_cast (show x i = 0 by omega)
    linarith
  have hx_ge2 : ∀ i : Fin 3, 2 ≤ s i → (2 : ℝ) ≤ (x i : ℝ) := by
    intro i hsi
    have h := hs_cap i
    by_contra hlt
    have hlt2 : x i < 2 := by exact_mod_cast (not_le.1 hlt)
    have hle1 : (x i : ℝ) ≤ 1 := by exact_mod_cast (show x i ≤ 1 by omega)
    linarith
  have hs_le_x : ∀ i : Fin 3, s i ≤ 2 → s i ≤ (x i : ℝ) := by
    intro i hsi
    rcases hs_vals i with h | h | h | h
    · rw [h]; exact Nat.cast_nonneg _
    · linarith [hx_ge1 i (by linarith)]
    · linarith [hx_ge2 i (by linarith)]
    · linarith
  have hsum_s : 3 ≤ s 0 + s 1 + s 2 := by
    have hc0 := hcov 0; rw [Fin.sum_univ_three] at hc0
    have hc1 := hcov 1; rw [Fin.sum_univ_three] at hc1
    have hc2 := hcov 2; rw [Fin.sum_univ_three] at hc2
    dsimp only [s]
    linarith
  have h1st_eq : firstStageCost cost (fun i => (x i : ℝ)) =
      1000 * ((x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)) := by
    rw [firstStageCost_def, Fin.sum_univ_three]
    simp only [cost]
    ring
  have hw_nn : 0 ≤ worstCaseStaticAssignCost locF locC y 2 := by
    rw [worstCaseStaticAssignCost_def]
    exact worstCaseScenarioValue_nonneg fun S _ =>
      Finset.sum_nonneg fun j _ => clientStaticCost_nonneg locF locC hy_nn j
  by_cases hx3 : (3 : ℝ) ≤ (x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ)
  · rw [staticScrflObj_def, h1st_eq]
    linarith
  · have hx_lt3 : (x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ) < 3 := not_le.1 hx3
    have hex_s3 : ∃ i₀ : Fin 3, s i₀ = 3 := by
      by_contra hno3
      push Not at hno3
      have hle2 : ∀ i : Fin 3, s i ≤ 2 := fun i => by
        rcases hs_vals i with h | h | h | h
        · linarith
        · linarith
        · linarith
        · exact absurd h (hno3 i)
      have h0 := hs_le_x 0 (hle2 0)
      have h1 := hs_le_x 1 (hle2 1)
      have h2 := hs_le_x 2 (hle2 2)
      linarith
    obtain ⟨i₀, hsi₀⟩ := hex_s3
    have hyi₀_0_le : y i₀ 0 ≤ 1 := by rcases hy01 i₀ 0 with h | h <;> linarith
    have hyi₀_1_le : y i₀ 1 ≤ 1 := by rcases hy01 i₀ 1 with h | h <;> linarith
    have hyi₀_2_le : y i₀ 2 ≤ 1 := by rcases hy01 i₀ 2 with h | h <;> linarith
    have hyi₀_0 : y i₀ 0 = 1 := by
      rcases hy01 i₀ 0 with h0 | h0
      · dsimp only [s] at hsi₀; linarith
      · exact h0
    have hyi₀_2 : y i₀ 2 = 1 := by
      rcases hy01 i₀ 2 with h2 | h2
      · dsimp only [s] at hsi₀; linarith
      · exact h2
    have hxi₀ : (2 : ℝ) ≤ (x i₀ : ℝ) := hx_ge2 i₀ (by linarith)
    have h1st_ge : 2000 ≤ firstStageCost cost (fun i => (x i : ℝ)) := by
      rw [h1st_eq]
      have hle_sum : (x i₀ : ℝ) ≤ ∑ i : Fin 3, (x i : ℝ) :=
        Finset.single_le_sum (f := fun i : Fin 3 => (x i : ℝ))
          (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ i₀)
      rw [Fin.sum_univ_three] at hle_sum
      linarith
    have hw_ge : 1200 ≤ worstCaseStaticAssignCost locF locC y 2 := by
      rw [worstCaseStaticAssignCost_def]
      have h02 := le_worstCaseScenarioValue
        (fun S => ∑ j ∈ S, clientStaticCost locF locC y j)
        (Finset.card_le_two : ({0, 2} : Finset (Fin 3)).card ≤ 2)
      rw [Finset.sum_pair (by decide)] at h02
      have hterm_le : ∀ j : Fin 3, distFC locF locC i₀ j * y i₀ j ≤
          clientStaticCost locF locC y j := fun j => by
        rw [clientStaticCost_def]
        exact Finset.single_le_sum (f := fun i => distFC locF locC i j * y i j)
          (fun i _ => mul_nonneg (distFC_nonneg locF locC i j) (hy_nn i j))
          (Finset.mem_univ i₀)
      have hc0 := hterm_le 0
      have hc2 := hterm_le 2
      have hd_sum : 1200 ≤ distFC locF locC i₀ 0 * y i₀ 0 + distFC locF locC i₀ 2 * y i₀ 2 := by
        rw [hyi₀_0, hyi₀_2, mul_one, mul_one]
        fin_cases i₀ <;> simp [locF, locC, distFC_def, Real.dist_eq] <;> norm_num
      linarith
    rw [staticScrflObj_def]
    linarith

/-- Concrete separation instance showing that an integral static assignment policy can be strictly
worse than a scenario-adaptive integral policy for `SCRFL`: on `F = Fin 3`, `C = Fin 3`, `X = ℝ`,
`k = 2`, uniform supply costs `1000`, and three colocated facility-client pairs at positions `0`,
`600`, `1200`, `optSCRFL cost locF locC 2 ≤ 2600` (using unit capacities `(1, 0, 1)` and
scenario-dependent routing) whereas every integral capacity vector `x : Fin 3 → ℕ` and
`{0, 1}`-valued static assignment `y : Fin 3 → Fin 3 → ℝ` feasible for `Static-SCRFL` has
`3000 ≤ staticScrflObj cost locF locC 2 (fun i => (x i : ℝ)) y`. -/
theorem exists_integral_static_scrfl_bad_gap :
    ∃ (cost : Fin 3 → ℝ) (locF : Fin 3 → ℝ) (locC : Fin 3 → ℝ) (k : ℕ),
      (∀ i, 0 ≤ cost i) ∧
      optSCRFL cost locF locC k ≤ 2600 ∧
      ∀ (x : Fin 3 → ℕ) (y : Fin 3 → Fin 3 → ℝ),
        IsStaticSCRFLFeasible k (fun i => (x i : ℝ)) y →
        (∀ i j, y i j = 0 ∨ y i j = 1) →
        3000 ≤ staticScrflObj cost locF locC k (fun i => (x i : ℝ)) y := by
  let cost : Fin 3 → ℝ := fun _ => 1000
  let locF : Fin 3 → ℝ := fun i => (i : ℝ) * 600
  let locC : Fin 3 → ℝ := fun j => (j : ℝ) * 600
  exact ⟨cost, locF, locC, 2, fun _ => by norm_num [cost], badGap_optSCRFL_le,
    badGap_integral_static_ge⟩

/-- Joint non-vacuity witness for the soft-capacitated rounding guarantees on a genuine
nontrivial instance with `F = Bool`, `C = Fin 4`, `X = ℝ`, `k = 3`, distinct positive facility
costs, injective facility and client locations, fractional static capacities, and
strictly positive LP and integer optimal objectives. -/
theorem exists_nontrivial_scrfl_rounding_instance :
    ∃ (cost : Bool → ℝ) (locF : Bool → ℝ) (locC : Fin 4 → ℝ) (k : ℕ)
      (x : Bool → ℝ) (y : Bool → Fin 4 → ℝ)
      (xInt : Bool → ℕ) (yInt : Finset (Fin 4) → Bool → Fin 4 → ℝ),
      3 ≤ k ∧
      (∀ i, 0 < cost i) ∧
      cost false ≠ cost true ∧
      Function.Injective locF ∧
      Function.Injective locC ∧
      (x false ∉ Set.range (Nat.cast : ℕ → ℝ)) ∧
      IsStaticSCRFLFeasible k x y ∧
      IsSCRFLFeasible k xInt yInt ∧
      (∀ S i j, yInt S i j = 0 ∨ yInt S i j = 1) ∧
      0 < optLPSCRFL cost locF locC k ∧
      0 < optSCRFL cost locF locC k ∧
      0 < scrflObj cost locF locC k xInt yInt ∧
      optSCRFL cost locF locC k ≤
        1576 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) *
          optLPSCRFL cost locF locC k ∧
      scrflObj cost locF locC k xInt yInt ≤ 8 * staticScrflObj cost locF locC k x y := by
  let cost : Bool → ℝ := fun b => if b then 2 else 1
  let locF : Bool → ℝ := fun b => if b then 3 else 0
  let locC : Fin 4 → ℝ := fun j => (j : ℝ)
  let x : Bool → ℝ := fun _ => (3 / 2 : ℝ)
  let y : Bool → Fin 4 → ℝ := fun _ _ => (1 / 2 : ℝ)
  have hcost_pos : ∀ i, 0 < cost i := fun i => by cases i <;> norm_num [cost]
  have hcost_nn : ∀ i, 0 ≤ cost i := fun i => le_of_lt (hcost_pos i)
  have hfeas : IsStaticSCRFLFeasible 3 x y := by
    rw [isStaticSCRFLFeasible_iff]
    refine ⟨fun j => ?_, fun i => ?_, fun _ => by norm_num [x], fun _ _ => by norm_num [y]⟩
    · simp [y]
    · rw [worstCaseScenarioValue_le_iff]
      intro S hS
      simp only [y, Finset.sum_const, nsmul_eq_mul, x]
      have hSc : (S.card : ℝ) ≤ 3 := by exact_mod_cast hS
      linarith
  obtain ⟨xInt, yInt, hyInt_feas, hyInt_01, _, hle8, _⟩ :=
    scrflObj_roundStaticSCRFL_half hcost_nn locF locC 3 hfeas
  have hlp_ge1 : 1 ≤ optLPSCRFL cost locF locC 3 := by
    rw [optLPSCRFL_def]
    refine le_csInf ⟨lpScrflObj cost locF locC 3 x (liftStaticPolicy y),
      x, liftStaticPolicy y, hfeas.toLPSCRFL, rfl⟩ ?_
    rintro v ⟨x', y', hfeas', rfl⟩
    rw [isLPSCRFLFeasible_iff] at hfeas'
    obtain ⟨hx'_nn, hy'_cov, hy'_cap, hy'_nn⟩ := hfeas'
    have hsing : ({(0 : Fin 4)} : Finset (Fin 4)).card ≤ 3 := by simp
    have h1 : (1 : ℝ) ≤ ∑ i : Bool, y' {0} i 0 :=
      hy'_cov {0} hsing 0 (Finset.mem_singleton_self 0)
    have h2 : ∑ i : Bool, y' {0} i 0 ≤ ∑ i : Bool, x' i :=
      Finset.sum_le_sum fun i _ => by simpa using hy'_cap {0} hsing i
    have h3 : ∑ i : Bool, x' i ≤ firstStageCost cost x' := by
      rw [firstStageCost_def]
      refine Finset.sum_le_sum fun i _ => ?_
      cases i
      · simp [cost]
      · simp [cost]; linarith [hx'_nn true]
    have h4 : 0 ≤ worstCaseAssignCost locF locC y' 3 := by
      rw [worstCaseAssignCost_def]
      exact worstCaseScenarioValue_nonneg fun S hS =>
        scenarioAssignCost_nonneg locF locC (hy'_nn S hS)
    rw [lpScrflObj_def]
    linarith
  have hscrfl_ge1 : 1 ≤ optSCRFL cost locF locC 3 :=
    le_trans hlp_ge1 (optLPSCRFL_le_optSCRFL hcost_nn locF locC 3)
  have hobj_ge1 : 1 ≤ scrflObj cost locF locC 3 xInt yInt := by
    rw [optSCRFL_def] at hscrfl_ge1
    have hbdd : BddBelow { v : ℝ | ∃ x y,
        IsSCRFLFeasible 3 x y ∧ v = scrflObj cost locF locC 3 x y } :=
      ⟨0, fun _ ⟨_, _, hxy, hv⟩ => hv ▸ scrflObj_nonneg hcost_nn hxy⟩
    exact le_trans hscrfl_ge1 (csInf_le hbdd ⟨xInt, yInt, hyInt_feas, rfl⟩)
  refine ⟨cost, locF, locC, 3, x, y, xInt, yInt, le_rfl, hcost_pos, ?_, ?_, ?_, ?_,
    hfeas, hyInt_feas, hyInt_01, lt_of_lt_of_le zero_lt_one hlp_ge1,
    lt_of_lt_of_le zero_lt_one hscrfl_ge1, lt_of_lt_of_le zero_lt_one hobj_ge1,
    optSCRFL_le_log_approx_optLPSCRFL hcost_nn locF locC le_rfl, hle8⟩
  · norm_num [cost]
  · intro a b hab; cases a <;> cases b <;> simp_all [locF]
  · intro a b hab; dsimp only [locC] at hab; exact Fin.ext (Nat.cast_injective hab)
  · rintro ⟨n, hn⟩
    have hn' : (n : ℝ) = 3 / 2 := hn
    have h1 : n < 2 := by
      by_contra hge
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.1 hge
      linarith
    have h0 : 1 < n := by
      by_contra hle
      have : (n : ℝ) ≤ 1 := by exact_mod_cast not_lt.1 hle
      linarith
    omega

end IntegralStaticGapAndNonVacuity

end Papers.arxiv_2011_04925
end
