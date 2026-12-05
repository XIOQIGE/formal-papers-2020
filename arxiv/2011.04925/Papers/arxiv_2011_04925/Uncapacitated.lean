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

public import Papers.arxiv_2011_04925.UncapacitatedStatic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# LP Rounding for Uncapacitated Robust Facility Location

This module formalizes Section 2.2 and Appendix A of El Housni, Goyal, and Shmoys
(`arXiv:2011.04925v1`), adapting the 4-approximation LP-rounding algorithm of Shmoys, Tardos, and
Aardal to `(Static-URFL)` by opening the cheapest facility in greedily chosen disjoint balls of
radius $\frac{4}{3} L_j$ and assigning each client to its closest opened facility
(Theorem 3, Appendix A).

## Main declarations

- `clientBall`, `greedyBallCenters`, `cheapestBallFac`: greedy disjoint-ball clustering.
- `roundStaticURFLFac`, `roundStaticURFLAssign`: rounded binary openings and `{0, 1}`
  second-stage assignments (`roundStaticURFL_isURFLFeasible`, `roundStaticURFLAssign_zero_or_one`).
- `intFirstStageCost_roundStaticURFL_le`, `worstCaseAssignCost_roundStaticURFL_le`,
  `urflObj_roundStaticURFL_four_thirds`, `optURFL_le_four_mul_optStaticURFL`,
  `optURFL_le_four_mul_optLPURFL`: 4-approximation guarantee for `(URFL)`
  (Theorem 3, Appendix A).
- `exists_nontrivial_urfl_rounding_instance`: joint non-vacuity witness on a fractional instance.

## Source correspondence

- `samplepaper.tex` (`arXiv:2011.04925v1`):
  - Section 2.2 (lines 426–430) and Appendix A (lines 917–952): Theorem 3.
-/

public section

namespace Papers.arxiv_2011_04925

open scoped BigOperators

section UncapacitatedRounding

/-- The closed ball $B_j = \{ i \in \mathcal{F} \mid d_{ij} \le \alpha L_j \}$ of radius
$\alpha L_j$ around client `j`. -/
noncomputable def clientBall {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) (j : C) : Finset F := by
  classical
  exact Finset.univ.filter (fun i => distFC locF locC i j ≤ α * clientStaticCost locF locC y j)

@[simp]
lemma mem_clientBall_iff {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) (j : C) (i : F) :
    i ∈ clientBall locF locC y α j ↔
      distFC locF locC i j ≤ α * clientStaticCost locF locC y j := by
  unfold clientBall; simp

lemma sum_outside_clientBall_le_inv {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) {y : F → C → ℝ} (hy0 : ∀ i j, 0 ≤ y i j)
    {α : ℝ} (hα : 1 < α) (j : C) :
    ∑ i ∈ Finset.univ.filter (fun i => α * clientStaticCost locF locC y j < distFC locF locC i j),
      y i j ≤ 1 / α := by
  classical
  let L := clientStaticCost locF locC y j
  let out := Finset.univ.filter (fun i : F => α * L < distFC locF locC i j)
  change ∑ i ∈ out, y i j ≤ 1 / α
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  rcases eq_or_lt_of_le (clientStaticCost_nonneg locF locC hy0 j) with hL0 | hL_pos
  · have hsum_zero : ∑ i ∈ out, y i j = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hhi' : 0 < distFC locF locC i j := by
        have hlt : α * L < distFC locF locC i j := (Finset.mem_filter.1 hi).2
        rw [show L = 0 from hL0.symm, mul_zero] at hlt; exact hlt
      have hL0' : ∑ i' : F, distFC locF locC i' j * y i' j = 0 := by
        simpa [L, clientStaticCost_def] using hL0.symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hL0'
      have hrest : 0 ≤ ∑ i' ∈ Finset.univ.erase i, distFC locF locC i' j * y i' j :=
        Finset.sum_nonneg fun i' _ => mul_nonneg (distFC_nonneg _ _ _ _) (hy0 i' j)
      have hmul_zero : distFC locF locC i j * y i j = 0 :=
        le_antisymm (by linarith) (mul_nonneg (distFC_nonneg _ _ _ _) (hy0 i j))
      exact (mul_eq_zero.1 hmul_zero).resolve_left (ne_of_gt hhi')
    rw [hsum_zero]; positivity
  · have h1 : (α * L) * ∑ i ∈ out, y i j ≤ L := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ out, (α * L) * y i j
          ≤ ∑ i ∈ out, distFC locF locC i j * y i j := Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_right (le_of_lt (Finset.mem_filter.1 hi).2) (hy0 i j)
        _ ≤ ∑ i : F, distFC locF locC i j * y i j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => mul_nonneg (distFC_nonneg _ _ _ _) (hy0 i j))
        _ = L := by simp [L, clientStaticCost_def]
    rw [le_div_iff₀' hα_pos]
    exact (mul_le_mul_iff_of_pos_left hL_pos).1
      (by calc L * (α * ∑ i ∈ out, y i j) = (α * L) * ∑ i ∈ out, y i j := by ring
        _ ≤ L := h1
        _ = L * 1 := (mul_one L).symm)

lemma one_sub_inv_le_sum_clientBall_y {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) {x : F → ℝ} {y : F → C → ℝ}
    (hfeas : IsStaticURFLFeasible x y) {α : ℝ} (hα : 1 < α) (j : C) :
    1 - 1 / α ≤ ∑ i ∈ clientBall locF locC y α j, y i j := by
  classical
  rw [isStaticURFLFeasible_iff] at hfeas
  let P : F → Prop := fun i => distFC locF locC i j ≤ α * clientStaticCost locF locC y j
  have hball_eq : ∑ i ∈ clientBall locF locC y α j, y i j =
      ∑ i : F, if P i then y i j else 0 := by simp only [clientBall, Finset.sum_filter, P]
  have hout_eq : ∑ i ∈ Finset.univ.filter
        (fun i => α * clientStaticCost locF locC y j < distFC locF locC i j), y i j =
      ∑ i : F, if ¬ P i then y i j else 0 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by simp [P, not_le]
  have hsum_ite : (∑ i : F, if P i then y i j else 0) +
      (∑ i : F, if ¬ P i then y i j else 0) = ∑ i : F, y i j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hcompl := sum_outside_clientBall_le_inv locF locC (fun i j => (hfeas.2.2 i j).1) hα j
  have htot := hfeas.2.1 j
  linarith

lemma one_sub_inv_le_sum_clientBall_x {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) {x : F → ℝ} {y : F → C → ℝ}
    (hfeas : IsStaticURFLFeasible x y) {α : ℝ} (hα : 1 < α) (j : C) :
    1 - 1 / α ≤ ∑ i ∈ clientBall locF locC y α j, x i := by
  have hfeas' := (isStaticURFLFeasible_iff x y).1 hfeas
  exact le_trans (one_sub_inv_le_sum_clientBall_y locF locC hfeas hα j)
    (Finset.sum_le_sum fun i _ => (hfeas'.2.2 i j).2)

lemma clientBall_nonempty {F C X : Type*} [Fintype F] [PseudoMetricSpace X]
    (locF : F → X) (locC : C → X) {x : F → ℝ} {y : F → C → ℝ}
    (hfeas : IsStaticURFLFeasible x y) {α : ℝ} (hα : 1 < α) (j : C) :
    (clientBall locF locC y α j).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hle := one_sub_inv_le_sum_clientBall_x locF locC hfeas hα j
  rw [hemp, Finset.sum_empty] at hle
  have hpos : 0 < 1 - 1 / α := by rw [sub_pos, div_lt_one (lt_trans zero_lt_one hα)]; exact hα
  linarith

/-- Prefix step of greedy disjoint-ball selection over sorted clients. -/
noncomputable def greedyBallCentersAux {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) :
    ℕ → Finset C
  | 0 => ∅
  | t + 1 => by
    classical
    let prev := greedyBallCentersAux locF locC y α t
    exact if h : t < Fintype.card C then
      let j := sortedOrder (clientStaticCost locF locC y) ⟨t, h⟩
      if ∀ c ∈ prev, Disjoint (clientBall locF locC y α c) (clientBall locF locC y α j) then
        insert j prev
      else prev
    else prev

/-- Greedily selected client centers whose balls $B_j$ are pairwise disjoint in ascending
order of $L_j$. -/
noncomputable def greedyBallCenters {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) : Finset C :=
  greedyBallCentersAux locF locC y α (Fintype.card C)

private lemma greedyBallCentersAux_subset {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    greedyBallCentersAux locF locC y α t₁ ⊆ greedyBallCentersAux locF locC y α t₂ := by
  classical
  induction ht with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    refine Finset.Subset.trans ih ?_; dsimp only [greedyBallCentersAux]; split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
    · exact Finset.Subset.refl _

private lemma greedyBallCentersAux_pairwiseDisjoint {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) (t : ℕ) :
    ∀ c₁ ∈ greedyBallCentersAux locF locC y α t,
      ∀ c₂ ∈ greedyBallCentersAux locF locC y α t, c₁ ≠ c₂ →
        Disjoint (clientBall locF locC y α c₁) (clientBall locF locC y α c₂) := by
  classical
  induction t with
  | zero => simp [greedyBallCentersAux]
  | succ t ih =>
    dsimp only [greedyBallCentersAux]; split_ifs with ht hdisj
    · intro c₁ hc₁ c₂ hc₂ hne
      rcases Finset.mem_insert.1 hc₁ with rfl | hc₁' <;>
        rcases Finset.mem_insert.1 hc₂ with rfl | hc₂'
      · exact absurd rfl hne
      · exact (hdisj c₂ hc₂').symm
      · exact hdisj c₁ hc₁'
      · exact ih c₁ hc₁' c₂ hc₂' hne
    · exact ih
    · exact ih

private lemma greedyBallCentersAux_covers {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) {x : F → ℝ} {y : F → C → ℝ}
    (hfeas : IsStaticURFLFeasible x y) {α : ℝ} (hα : 1 < α) (t : ℕ)
    {p : Fin (Fintype.card C)} (hp : p.1 < t) :
    ∃ c ∈ greedyBallCentersAux locF locC y α t,
      clientStaticCost locF locC y c ≤
        clientStaticCost locF locC y (sortedOrder (clientStaticCost locF locC y) p) ∧
      ¬ Disjoint (clientBall locF locC y α c)
          (clientBall locF locC y α (sortedOrder (clientStaticCost locF locC y) p)) := by
  classical
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hlt | rfl
    · obtain ⟨c, hc, hL, hnd⟩ := ih hlt
      exact ⟨c, greedyBallCentersAux_subset locF locC y α (Nat.le_succ t) hc, hL, hnd⟩
    · let e := sortedOrder (clientStaticCost locF locC y)
      simp only [greedyBallCentersAux, p.isLt, ↓reduceDIte]
      split_ifs with hdisj
      · refine ⟨e p, Finset.mem_insert_self _ _, le_rfl, ?_⟩
        rw [Finset.disjoint_self_iff_empty]
        exact (clientBall_nonempty locF locC hfeas hα _).ne_empty
      · push Not at hdisj; obtain ⟨c, hc, hnd⟩ := hdisj; refine ⟨c, hc, ?_, hnd⟩
        have hc_prev : ∀ u, c ∈ greedyBallCentersAux locF locC y α u →
            ∃ q : Fin (Fintype.card C), q.1 < u ∧ e q = c := by
          intro u; induction u with
          | zero => simp [greedyBallCentersAux]
          | succ u ihu =>
            dsimp only [greedyBallCentersAux]; split_ifs with hu hdu
            · intro hmem; rcases Finset.mem_insert.1 hmem with rfl | hmem'
              · exact ⟨⟨u, hu⟩, Nat.lt_succ_self u, rfl⟩
              · obtain ⟨q, hqu, hqe⟩ := ihu hmem'; exact ⟨q, Nat.lt_succ_of_lt hqu, hqe⟩
            · intro hmem; obtain ⟨q, hqu, hqe⟩ := ihu hmem; exact ⟨q, Nat.lt_succ_of_lt hqu, hqe⟩
            · intro hmem; obtain ⟨q, hqu, hqe⟩ := ihu hmem; exact ⟨q, Nat.lt_succ_of_lt hqu, hqe⟩
        obtain ⟨q, hqp, hqc⟩ := hc_prev p.1 hc; rw [← hqc]
        exact sortedOrder_mono (clientStaticCost locF locC y) (Fin.le_def.2 (le_of_lt hqp))

lemma greedyBallCenters_pairwiseDisjoint {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) (y : F → C → ℝ) (α : ℝ) :
    ∀ c₁ ∈ greedyBallCenters locF locC y α,
      ∀ c₂ ∈ greedyBallCenters locF locC y α, c₁ ≠ c₂ →
        Disjoint (clientBall locF locC y α c₁) (clientBall locF locC y α c₂) :=
  greedyBallCentersAux_pairwiseDisjoint locF locC y α (Fintype.card C)

lemma greedyBallCenters_covers {F C X : Type*} [Fintype F] [Fintype C]
    [PseudoMetricSpace X] (locF : F → X) (locC : C → X) {x : F → ℝ} {y : F → C → ℝ}
    (hfeas : IsStaticURFLFeasible x y) {α : ℝ} (hα : 1 < α) (j : C) :
    ∃ c ∈ greedyBallCenters locF locC y α,
      clientStaticCost locF locC y c ≤ clientStaticCost locF locC y j ∧
      ¬ Disjoint (clientBall locF locC y α c) (clientBall locF locC y α j) := by
  obtain ⟨c, hc, hL, hnd⟩ := greedyBallCentersAux_covers locF locC hfeas hα (Fintype.card C)
    ((sortedOrder (clientStaticCost locF locC y)).symm j).isLt
  exact ⟨c, hc, by simpa using hL, by simpa using hnd⟩

/-- Cheapest facility inside the ball $B_c$ around client `c`. -/
noncomputable def cheapestBallFac {F C X : Type*} [Fintype F] [Nonempty F]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X)
    (y : F → C → ℝ) (α : ℝ) (c : C) : F :=
  have := Classical.propDecidable (clientBall locF locC y α c).Nonempty
  if h : (clientBall locF locC y α c).Nonempty then
    (Finset.exists_min_image (clientBall locF locC y α c) cost h).choose
  else Classical.arbitrary F

private lemma cheapestBallFac_mem {F C X : Type*} [Fintype F] [Nonempty F]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) {x : F → ℝ}
    {y : F → C → ℝ} (hfeas : IsStaticURFLFeasible x y) {α : ℝ} (hα : 1 < α) (c : C) :
    cheapestBallFac cost locF locC y α c ∈ clientBall locF locC y α c := by
  have hne := clientBall_nonempty locF locC hfeas hα c
  unfold cheapestBallFac; simp only [hne, ↓reduceDIte]
  exact (Finset.exists_min_image (clientBall locF locC y α c) cost hne).choose_spec.1

private lemma cheapestBallFac_le {F C X : Type*} [Fintype F] [Nonempty F]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) {x : F → ℝ}
    {y : F → C → ℝ} (hfeas : IsStaticURFLFeasible x y) {α : ℝ} (hα : 1 < α) (c : C)
    {i : F} (hi : i ∈ clientBall locF locC y α c) :
    cost (cheapestBallFac cost locF locC y α c) ≤ cost i := by
  have hne := clientBall_nonempty locF locC hfeas hα c
  unfold cheapestBallFac; simp only [hne, ↓reduceDIte]
  exact (Finset.exists_min_image (clientBall locF locC y α c) cost hne).choose_spec.2 i hi

private noncomputable def roundOpenFacs {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (y : F → C → ℝ)
    (α : ℝ) : Finset F :=
  have := Classical.decEq F
  (greedyBallCenters locF locC y α).image (cheapestBallFac cost locF locC y α)

private noncomputable def roundClosestOpenFac {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X)
    (y : F → C → ℝ) (α : ℝ) (j : C) : F :=
  have := Classical.propDecidable ((roundOpenFacs cost locF locC y α).Nonempty)
  if h : (roundOpenFacs cost locF locC y α).Nonempty then
    (Finset.exists_min_image
      (roundOpenFacs cost locF locC y α) (fun i' => distFC locF locC i' j) h).choose
  else Classical.arbitrary F

private lemma roundClosestOpenFac_eq {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (y : F → C → ℝ)
    (α : ℝ) (hopen : (roundOpenFacs cost locF locC y α).Nonempty) (j : C) :
    roundClosestOpenFac cost locF locC y α j = (Finset.exists_min_image
      (roundOpenFacs cost locF locC y α) (fun i' => distFC locF locC i' j) hopen).choose := by
  unfold roundClosestOpenFac; simp [hopen]

/-- Rounded binary facility openings opening the cheapest facility in each greedily chosen
disjoint ball. -/
noncomputable def roundStaticURFLFac {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X)
    (y : F → C → ℝ) (α : ℝ) : F → ℕ :=
  have := Classical.decEq F
  fun i => if i ∈ roundOpenFacs cost locF locC y α then 1 else 0

/-- Second-stage integer assignment sending each client `j` to its closest opened facility
under `roundStaticURFLFac`. -/
noncomputable def roundStaticURFLAssign {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X)
    (y : F → C → ℝ) (α : ℝ) : Finset C → F → C → ℝ :=
  have := Classical.decEq F
  fun _ i j => if i = roundClosestOpenFac cost locF locC y α j then 1 else 0

/-- Integrality of the rounded second-stage assignment `roundStaticURFLAssign` in `{0, 1}`. -/
lemma roundStaticURFLAssign_zero_or_one {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (y : F → C → ℝ)
    (α : ℝ) (S : Finset C) (i : F) (j : C) :
    roundStaticURFLAssign cost locF locC y α S i j = 0 ∨
      roundStaticURFLAssign cost locF locC y α S i j = 1 := by
  unfold roundStaticURFLAssign; split_ifs <;> simp

private lemma roundStaticURFLFac_le_one {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (y : F → C → ℝ)
    (α : ℝ) (i : F) :
    roundStaticURFLFac cost locF locC y α i ≤ 1 := by unfold roundStaticURFLFac; split_ifs <;> omega

private lemma roundStaticURFLFac_eq_one_of_mem {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (y : F → C → ℝ)
    (α : ℝ) {i : F} (hi : i ∈ roundOpenFacs cost locF locC y α) :
    roundStaticURFLFac cost locF locC y α i = 1 := by unfold roundStaticURFLFac; simp [hi]

private lemma roundStaticURFLFac_eq_zero_of_notMem {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (y : F → C → ℝ)
    (α : ℝ) {i : F} (hi : i ∉ roundOpenFacs cost locF locC y α) :
    roundStaticURFLFac cost locF locC y α i = 0 := by unfold roundStaticURFLFac; simp [hi]

private lemma roundStaticURFLAssign_nonneg {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (y : F → C → ℝ)
    (α : ℝ) (S : Finset C) (i : F) (j : C) :
    0 ≤ roundStaticURFLAssign cost locF locC y α S i j := by
  unfold roundStaticURFLAssign; split_ifs <;> norm_num

private lemma roundStaticURFLAssign_sum_eq_one {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (y : F → C → ℝ)
    (α : ℝ) (S : Finset C) (j : C) :
    ∑ i : F, roundStaticURFLAssign cost locF locC y α S i j = 1 := by
  classical
  unfold roundStaticURFLAssign; simp

private lemma roundStaticURFLAssign_eq_one_of_eq {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (y : F → C → ℝ)
    (α : ℝ) (S : Finset C) {i : F} (j : C) (hi : i = roundClosestOpenFac cost locF locC y α j) :
    roundStaticURFLAssign cost locF locC y α S i j = 1 := by unfold roundStaticURFLAssign; simp [hi]

private lemma roundStaticURFLAssign_eq_zero_of_ne {F C X : Type*} [Fintype F] [Nonempty F]
    [Fintype C] [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X) (y : F → C → ℝ)
    (α : ℝ) (S : Finset C) {i : F} (j : C) (hi : i ≠ roundClosestOpenFac cost locF locC y α j) :
    roundStaticURFLAssign cost locF locC y α S i j = 0 := by unfold roundStaticURFLAssign; simp [hi]

/-- Feasibility of the rounded solution `(roundStaticURFLFac, roundStaticURFLAssign)` in `URFL`. -/
theorem roundStaticURFL_isURFLFeasible {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X)
    {x : F → ℝ} {y : F → C → ℝ} (hfeas : IsStaticURFLFeasible x y) {α : ℝ} (hα : 1 < α)
    (k : ℕ) :
    IsURFLFeasible k (roundStaticURFLFac cost locF locC y α)
      (roundStaticURFLAssign cost locF locC y α) := by
  classical
  rw [isURFLFeasible_iff]
  refine ⟨roundStaticURFLFac_le_one cost locF locC y α,
    fun S _ j _ => le_of_eq (roundStaticURFLAssign_sum_eq_one cost locF locC y α S j).symm,
    fun S _ i j _ => ?_, fun S _ i j _ => roundStaticURFLAssign_nonneg cost locF locC y α S i j⟩
  have hopen_ne : (roundOpenFacs cost locF locC y α).Nonempty := by
    obtain ⟨c, hc, _, _⟩ := greedyBallCenters_covers locF locC hfeas hα j
    exact ⟨cheapestBallFac cost locF locC y α c, Finset.mem_image.2 ⟨c, hc, rfl⟩⟩
  by_cases hi : i = roundClosestOpenFac cost locF locC y α j
  · rw [roundStaticURFLAssign_eq_one_of_eq cost locF locC y α S j hi,
      roundStaticURFLFac_eq_one_of_mem cost locF locC y α]
    · norm_num
    · have hmem := (Finset.exists_min_image (roundOpenFacs cost locF locC y α)
        (fun i' => distFC locF locC i' j) hopen_ne).choose_spec.1
      rwa [← roundClosestOpenFac_eq cost locF locC y α hopen_ne j, ← hi] at hmem
  · rw [roundStaticURFLAssign_eq_zero_of_ne cost locF locC y α S j hi]; exact Nat.cast_nonneg _

/-- First-stage cost bound
$\sum_i c_i \hat{x}_i \le \frac{\alpha}{\alpha - 1} \sum_i c_i x_i$. -/
theorem intFirstStageCost_roundStaticURFL_le {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) {x : F → ℝ} {y : F → C → ℝ}
    (hfeas : IsStaticURFLFeasible x y) {α : ℝ} (hα : 1 < α) :
    intFirstStageCost cost (roundStaticURFLFac cost locF locC y α) ≤
      (α / (α - 1)) * firstStageCost cost x := by
  classical
  have hfeas' := (isStaticURFLFeasible_iff x y).1 hfeas
  let centers := greedyBallCenters locF locC y α
  let rep := cheapestBallFac cost locF locC y α
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hα1_pos : 0 < α - 1 := sub_pos.2 hα
  have hcost_open : intFirstStageCost cost (roundStaticURFLFac cost locF locC y α) ≤
      ∑ c ∈ centers, cost (rep c) := by
    rw [intFirstStageCost_def,
      show ∑ i : F, cost i * ((roundStaticURFLFac cost locF locC y α i : ℕ) : ℝ) =
        ∑ i ∈ roundOpenFacs cost locF locC y α, cost i by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · exact Finset.sum_congr rfl fun i hi => by
            rw [roundStaticURFLFac_eq_one_of_mem cost locF locC y α hi]; simp
        · exact fun i _ hi => by
            rw [roundStaticURFLFac_eq_zero_of_notMem cost locF locC y α hi]; simp]
    exact Finset.sum_image_le_of_nonneg fun i _ => hcost i
  have hmul_le : (1 - 1 / α) * ∑ c ∈ centers, cost (rep c) ≤ firstStageCost cost x := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (g := fun c =>
        ∑ i ∈ clientBall locF locC y α c, cost i * x i) fun c _ => ?_) ?_
    · calc (1 - 1 / α) * cost (rep c)
          ≤ (∑ i ∈ clientBall locF locC y α c, x i) * cost (rep c) := mul_le_mul_of_nonneg_right
            (one_sub_inv_le_sum_clientBall_x locF locC hfeas hα c) (hcost (rep c))
        _ = ∑ i ∈ clientBall locF locC y α c, cost (rep c) * x i := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ ≤ ∑ i ∈ clientBall locF locC y α c, cost i * x i := Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_right
              (cheapestBallFac_le cost locF locC hfeas hα c hi) (hfeas'.1 i)
    · rw [← Finset.sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne =>
        greedyBallCenters_pairwiseDisjoint locF locC y α c₁ hc₁ c₂ hc₂ hne), firstStageCost_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (hcost i) (hfeas'.1 i))
  rw [show (1 - 1 / α) = (α - 1) / α by field_simp [ne_of_gt hα_pos]] at hmul_le
  exact le_trans hcost_open (by
    calc ∑ c ∈ centers, cost (rep c)
        = (α / (α - 1)) * (((α - 1) / α) * ∑ c ∈ centers, cost (rep c)) := by
          field_simp [ne_of_gt hα_pos, ne_of_gt hα1_pos]
      _ ≤ (α / (α - 1)) * firstStageCost cost x :=
          mul_le_mul_of_nonneg_left hmul_le (div_nonneg (le_of_lt hα_pos) (le_of_lt hα1_pos)))

/-- Second-stage worst-case assignment cost bound
$\le 3 \alpha \max_{S \in \mathcal{C}^k} \sum_{j \in S} L_j$. -/
theorem worstCaseAssignCost_roundStaticURFL_le {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] (cost : F → ℝ) (locF : F → X) (locC : C → X)
    {x : F → ℝ} {y : F → C → ℝ} (hfeas : IsStaticURFLFeasible x y) {α : ℝ} (hα : 1 < α)
    (k : ℕ) :
    worstCaseAssignCost locF locC (roundStaticURFLAssign cost locF locC y α) k ≤
      (3 * α) * worstCaseStaticAssignCost locF locC y k := by
  classical
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  rw [worstCaseAssignCost_def, worstCaseStaticAssignCost_def, worstCaseScenarioValue_le_iff]
  intro S hS
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_worstCaseScenarioValue (fun S' => ∑ j ∈ S', clientStaticCost locF locC y j) hS)
    (by positivity))
  rw [scenarioAssignCost_def, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨c, hc, hLc, hnd⟩ := greedyBallCenters_covers locF locC hfeas hα j
  obtain ⟨v, hvc, hvj⟩ := Finset.not_disjoint_iff.1 hnd
  rw [mem_clientBall_iff] at hvc hvj
  let rep := cheapestBallFac cost locF locC y α
  have hrep_c : distFC locF locC (rep c) c ≤ α * clientStaticCost locF locC y c :=
    (mem_clientBall_iff locF locC y α c (rep c)).1 (cheapestBallFac_mem cost locF locC hfeas hα c)
  have htri : distFC locF locC (rep c) j ≤ 3 * α * clientStaticCost locF locC y j := by
    have := distFC_le_distFC_add_distCC locF locC (rep c) j c
    have := distCC_le_distFC_add_distFC locF locC c j v
    have := mul_le_mul_of_nonneg_left hLc (le_of_lt hα_pos); linarith
  have hopen_ne : (roundOpenFacs cost locF locC y α).Nonempty :=
    ⟨rep c, Finset.mem_image_of_mem rep hc⟩
  let iStar := roundClosestOpenFac cost locF locC y α j
  have hiStar_le : distFC locF locC iStar j ≤ distFC locF locC (rep c) j := by
    have hspec := (Finset.exists_min_image (roundOpenFacs cost locF locC y α)
      (fun i' => distFC locF locC i' j) hopen_ne).choose_spec.2
      (rep c) (Finset.mem_image_of_mem rep hc)
    rwa [← roundClosestOpenFac_eq cost locF locC y α hopen_ne j] at hspec
  refine le_trans ?_ (le_trans hiStar_le htri)
  rw [Finset.sum_eq_single iStar _ (fun h => absurd (Finset.mem_univ iStar) h)]
  · rw [roundStaticURFLAssign_eq_one_of_eq cost locF locC y α S j rfl, mul_one]
  · intro i _ hne; rw [roundStaticURFLAssign_eq_zero_of_ne cost locF locC y α S j hne, mul_zero]

/-- Choosing $\alpha = 4 / 3$ yields a rounded `URFL` solution whose objective value is at
most $4$ times the `Static-URFL` objective value. -/
theorem urflObj_roundStaticURFL_four_thirds {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) {x : F → ℝ} {y : F → C → ℝ}
    (hfeas : IsStaticURFLFeasible x y) (k : ℕ) :
    urflObj cost locF locC k (roundStaticURFLFac cost locF locC y (4 / 3))
      (roundStaticURFLAssign cost locF locC y (4 / 3)) ≤
      4 * staticUrflObj cost locF locC k x y := by
  have hα : (1 : ℝ) < 4 / 3 := by norm_num
  have h1 := intFirstStageCost_roundStaticURFL_le hcost locF locC hfeas hα
  have h2 := worstCaseAssignCost_roundStaticURFL_le cost locF locC hfeas hα k
  rw [show (4 / 3 : ℝ) / (4 / 3 - 1) = 4 by norm_num] at h1
  rw [show 3 * (4 / 3 : ℝ) = 4 by norm_num] at h2
  rw [urflObj_def, staticUrflObj_def]
  linarith

/-- Uncapacitated rounding guarantee: `Static-URFL` can be rounded to give a 4-approximation to
`URFL`. -/
theorem optURFL_le_four_mul_optStaticURFL {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) (k : ℕ) :
    optURFL cost locF locC k ≤ 4 * optStaticURFL cost locF locC k := by
  rw [optURFL_def, optStaticURFL_def]
  obtain ⟨x₀, y₀, h₀⟩ := exists_isStaticURFLFeasible (F := F) (C := C)
  let S_int := { v : ℝ | ∃ x y, IsURFLFeasible k x y ∧ v = urflObj cost locF locC k x y }
  let S_st := { v : ℝ | ∃ x y, IsStaticURFLFeasible x y ∧ v = staticUrflObj cost locF locC k x y }
  have hstatic_ne : S_st.Nonempty := ⟨staticUrflObj cost locF locC k x₀ y₀, x₀, y₀, h₀, rfl⟩
  have hurfl_bdd : BddBelow S_int := ⟨0, fun _ ⟨_, _, hxy, hv⟩ => hv ▸ urflObj_nonneg hcost hxy⟩
  have hdiv : sInf S_int / 4 ≤ sInf S_st := by
    refine le_csInf hstatic_ne ?_; rintro v ⟨x, y, hfeas, rfl⟩
    have := urflObj_roundStaticURFL_four_thirds hcost locF locC hfeas k
    have := csInf_le hurfl_bdd ⟨_, _, roundStaticURFL_isURFLFeasible cost locF locC hfeas
      (by norm_num : (1 : ℝ) < 4 / 3) k, rfl⟩
    linarith
  exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 4)).1 hdiv

/-- Static-LP rounding guarantee: `URFL` admits a 4-approximation relative to `(LP-URFL)` (and
hence relative to `URFL`) for `1 ≤ k`. -/
theorem optURFL_le_four_mul_optLPURFL {F C X : Type*} [Fintype F] [Nonempty F] [Fintype C]
    [PseudoMetricSpace X] {cost : F → ℝ} (hcost : ∀ i, 0 ≤ cost i)
    (locF : F → X) (locC : C → X) {k : ℕ} (hk : 1 ≤ k) :
    optURFL cost locF locC k ≤ 4 * optLPURFL cost locF locC k := by
  rw [← optStaticURFL_eq_optLPURFL hcost locF locC hk]
  exact optURFL_le_four_mul_optStaticURFL hcost locF locC k

end UncapacitatedRounding

section NonVacuity

/-- Joint non-vacuity witness for the uncapacitated rounding guarantees on a genuine
nontrivial instance with `F = Bool`, `C = Fin 3`, `X = ℝ`, `k = 2`, distinct positive facility
costs, injective facility and client locations, fractional static facility openings, and
strictly positive LP and integer optimal objectives. -/
theorem exists_nontrivial_urfl_rounding_instance :
    ∃ (cost : Bool → ℝ) (locF : Bool → ℝ) (locC : Fin 3 → ℝ) (k : ℕ)
      (x : Bool → ℝ) (y : Bool → Fin 3 → ℝ)
      (xInt : Bool → ℕ) (yInt : Finset (Fin 3) → Bool → Fin 3 → ℝ),
      1 ≤ k ∧
      (∀ i, 0 < cost i) ∧
      cost false ≠ cost true ∧
      Function.Injective locF ∧
      Function.Injective locC ∧
      (x false ∉ Set.range (Nat.cast : ℕ → ℝ)) ∧
      IsStaticURFLFeasible x y ∧
      IsURFLFeasible k xInt yInt ∧
      (∀ S i j, yInt S i j = 0 ∨ yInt S i j = 1) ∧
      0 < optLPURFL cost locF locC k ∧
      0 < optStaticURFL cost locF locC k ∧
      0 < optURFL cost locF locC k ∧
      0 < urflObj cost locF locC k xInt yInt ∧
      optStaticURFL cost locF locC k = optLPURFL cost locF locC k ∧
      optURFL cost locF locC k ≤ 4 * optStaticURFL cost locF locC k ∧
      optURFL cost locF locC k ≤ 4 * optLPURFL cost locF locC k ∧
      urflObj cost locF locC k xInt yInt ≤ 4 * staticUrflObj cost locF locC k x y := by
  let cost : Bool → ℝ := fun b => if b then 2 else 1
  let locF : Bool → ℝ := fun b => if b then 2 else 0
  let locC : Fin 3 → ℝ := fun j => (j : ℝ)
  let x : Bool → ℝ := fun _ => (1 / 2 : ℝ)
  let y : Bool → Fin 3 → ℝ := fun _ _ => (1 / 2 : ℝ)
  let xInt : Bool → ℕ := roundStaticURFLFac cost locF locC y (4 / 3)
  let yInt : Finset (Fin 3) → Bool → Fin 3 → ℝ := roundStaticURFLAssign cost locF locC y (4 / 3)
  have hcost_pos : ∀ i, 0 < cost i := fun i => by cases i <;> norm_num [cost]
  have hcost_nn : ∀ i, 0 ≤ cost i := fun i => le_of_lt (hcost_pos i)
  have hfeas : IsStaticURFLFeasible x y := by
    rw [isStaticURFLFeasible_iff]
    refine ⟨fun _ => by norm_num [x], fun _ => ?_, fun _ _ => by norm_num [x, y]⟩
    simp [y]
  have hyInt_feas : IsURFLFeasible 2 xInt yInt :=
    roundStaticURFL_isURFLFeasible cost locF locC hfeas (by norm_num : (1 : ℝ) < 4 / 3) 2
  have hyInt_01 : ∀ S i j, yInt S i j = 0 ∨ yInt S i j = 1 :=
    roundStaticURFLAssign_zero_or_one cost locF locC y (4 / 3)
  have hlp_ge1 : 1 ≤ optLPURFL cost locF locC 2 := by
    rw [optLPURFL_def]
    refine le_csInf ⟨lpUrflObj cost locF locC 2 x (liftStaticPolicy y),
      x, liftStaticPolicy y, hfeas.toLPURFL 2, rfl⟩ ?_
    rintro v ⟨x', y', hfeas', rfl⟩
    rw [isLPURFLFeasible_iff] at hfeas'
    obtain ⟨hx'_nn, hy'_cov, hy'_cap, hy'_nn⟩ := hfeas'
    have hsing : ({(0 : Fin 3)} : Finset (Fin 3)).card ≤ 2 := by simp
    have h1 : (1 : ℝ) ≤ ∑ i : Bool, y' {0} i 0 :=
      hy'_cov {0} hsing 0 (Finset.mem_singleton_self 0)
    have h2 : ∑ i : Bool, y' {0} i 0 ≤ ∑ i : Bool, x' i :=
      Finset.sum_le_sum fun i _ => hy'_cap {0} hsing i 0 (Finset.mem_singleton_self 0)
    have h3 : ∑ i : Bool, x' i ≤ firstStageCost cost x' := by
      rw [firstStageCost_def]
      refine Finset.sum_le_sum fun i _ => ?_
      cases i
      · simp [cost]
      · simp [cost]; linarith [hx'_nn true]
    have h4 : 0 ≤ worstCaseAssignCost locF locC y' 2 := by
      rw [worstCaseAssignCost_def]
      exact worstCaseScenarioValue_nonneg fun S hS =>
        scenarioAssignCost_nonneg locF locC (hy'_nn S hS)
    rw [lpUrflObj_def]
    linarith
  have hst_ge1 : 1 ≤ optStaticURFL cost locF locC 2 :=
    le_trans hlp_ge1 (optLPURFL_le_optStaticURFL hcost_nn locF locC 2)
  have hurfl_ge1 : 1 ≤ optURFL cost locF locC 2 :=
    le_trans hlp_ge1 (optLPURFL_le_optURFL hcost_nn locF locC 2)
  have hobj_ge1 : 1 ≤ urflObj cost locF locC 2 xInt yInt := by
    rw [optURFL_def] at hurfl_ge1
    have hbdd : BddBelow { v : ℝ | ∃ x y,
        IsURFLFeasible 2 x y ∧ v = urflObj cost locF locC 2 x y } :=
      ⟨0, fun _ ⟨_, _, hxy, hv⟩ => hv ▸ urflObj_nonneg hcost_nn hxy⟩
    exact le_trans hurfl_ge1 (csInf_le hbdd ⟨xInt, yInt, hyInt_feas, rfl⟩)
  refine ⟨cost, locF, locC, 2, x, y, xInt, yInt, by omega, hcost_pos, ?_, ?_, ?_, ?_,
    hfeas, hyInt_feas, hyInt_01, lt_of_lt_of_le zero_lt_one hlp_ge1,
    lt_of_lt_of_le zero_lt_one hst_ge1, lt_of_lt_of_le zero_lt_one hurfl_ge1,
    lt_of_lt_of_le zero_lt_one hobj_ge1,
    optStaticURFL_eq_optLPURFL hcost_nn locF locC (by omega : 1 ≤ 2),
    optURFL_le_four_mul_optStaticURFL hcost_nn locF locC 2,
    optURFL_le_four_mul_optLPURFL hcost_nn locF locC (by omega : 1 ≤ 2),
    urflObj_roundStaticURFL_four_thirds hcost_nn locF locC hfeas 2⟩
  · norm_num [cost]
  · intro a b hab; cases a <;> cases b <;> simp_all [locF]
  · intro a b hab; dsimp only [locC] at hab; exact Fin.ext (Nat.cast_injective hab)
  · rintro ⟨n, hn⟩
    have hn' : (n : ℝ) = 1 / 2 := hn
    have h1 : n < 1 := by
      by_contra hge
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast not_lt.1 hge
      linarith
    have h0 : 0 < n := by
      by_contra hle
      have : (n : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hle
      linarith
    omega

end NonVacuity

end Papers.arxiv_2011_04925
end
