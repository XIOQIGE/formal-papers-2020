module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", arXiv:2006.04124 (v1), https://arxiv.org/abs/2006.04124.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_04124.Defs
public import Papers.arxiv_2006_04124.FarkasAndLifting

import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact

/-!
# Exponential Lower Bounds for Branching Proofs

This module formalizes Section 1.4 (*Lower Bounds for Branching Proofs*) of Dadush and Tiwari,
*"On the Complexity of Branching Proofs"* (`arXiv:2006.04124v1`) under standard Lean axioms:

- The $n$-dimensional integer-free SAT polytope `satPolytope n`, its exact shifted $\ell_1$-ball
  characterization (`mem_satPolytope_iff_l1`), compactness, convexity, integer-freeness,
  nonemptiness for $n \ge 2$, emptiness at the degenerate boundary $n = 1$
  (`satPolytope_one_eq_empty`), and integer criticality via `complementIndicator`.
- Leaf count `BranchingTree.numLeaves`, the $n = 1$ boundary counterexample
  (`satPolytope_one_counterexample`) showing that `.leaf` has size $1 < 2^1 / 1$, and the sharp
  exponential branching lower bound (`satPolytope_branching_lower_bound`) proving
  $2^n / n \le |\mathcal{T}|$ for all $n \ge 2$ via sparse generalized Farkas certificates on
  $[0, 1]^n$.
- The compactly described $O(n)$-constraint extended formulation `extSatPolytope n` in
  $\mathbb{R}^{2n}$, its projection equivalence with `satPolytope n`
  (`image_extProj_extSatPolytope`), mixed-integer branching proofs (`BranchingTree.IsMixedInt`),
  exact projection reduction (`BranchingTree.isProofFor_iff_projFirst`), the $n = 1$ boundary
  counterexample (`extSatPolytope_one_counterexample`), and the sharp mixed-integer lower bound
  (`extSatPolytope_mixedBranching_lower_bound`) for $n \ge 2$.
- Mixed-integer split cuts (`IsMixedSplitCut`) and the polynomial-size split-cut refutation of
  `extSatPolytope n` using $n$ coordinate disjunctions (`isMixedSplitCut_extSatPolytope_sndCoord`,
  `extSatPolytope_inter_splitCuts_eq_empty`).

## Main declarations

- `satPolytope`, `mem_satPolytope_iff_l1`, `complementIndicator`, `satPolytope_one_eq_empty`.
- `BranchingTree.numLeaves`, `satPolytope_one_counterexample`,
  `satPolytope_branching_lower_bound`.
- `extSatPolytope`, `image_extProj_extSatPolytope`, `BranchingTree.IsMixedInt`,
  `extSatPolytope_one_counterexample`, `extSatPolytope_mixedBranching_lower_bound`.
- `IsMixedSplitCut`, `isMixedSplitCut_extSatPolytope_sndCoord`,
  `extSatPolytope_inter_splitCuts_eq_empty`.

## Source correspondence

- `branching-arxiv.tex` (`arXiv:2006.04124v1`), Section 1.4 (lines 874–948):
  - Theorem 1.5 and its proof: `satPolytope`, `complementIndicator`,
    `satPolytope_branching_lower_bound`.
  - Shifted $\ell_1$ characterization and extended formulation $Q_n$: `mem_satPolytope_iff_l1`,
    `extSatPolytope`, `image_extProj_extSatPolytope`.
  - Corollary 1.6: `BranchingTree.IsMixedInt`, `extSatPolytope_mixedBranching_lower_bound`.
  - Split-cut remark: `IsMixedSplitCut`, `isMixedSplitCut_extSatPolytope_sndCoord`,
    `extSatPolytope_inter_splitCuts_eq_empty`.

## Formalization Notes

For $n = 1$, $P_1 = \{x \in [0, 1]^1 : x_0 \ge 1 \land 1 - x_0 \ge 1\} = \emptyset$ and similarly
$Q_1 = \emptyset$, so the 1-node tree `BranchingTree.leaf` is a valid branching proof of size
$1 < 2^1 / 1 = 2$ (`satPolytope_one_counterexample`, `extSatPolytope_one_counterexample`). For all
$n \ge 2$, $(1/2, \dots, 1/2) \in P_n$ (`halfVec_mem_satPolytope`), and both Theorem 1.5 and
Corollary 1.6 hold with exact hypothesis `2 ≤ n`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2006_04124

/-! ### The integer-free SAT polytope $P_n$ and its $\ell_1$ characterization -/

section SatPolytope

/-- Sum of literal values $\sum_{i \in S} x_i + \sum_{i \notin S} (1 - x_i)$ for a clause
$S \subseteq \{0, \dots, n - 1\}$. -/
def satClauseVal {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  (∑ i ∈ S, x i) + (∑ i ∈ Finset.univ \ S, (1 - x i))

/-- Definitional unfolding of `satClauseVal`. -/
lemma satClauseVal_def {n : ℕ} (S : Finset (Fin n)) :
    satClauseVal S = fun x : Fin n → ℝ ↦
      (∑ i ∈ S, x i) + (∑ i ∈ Finset.univ \ S, (1 - x i)) := by
  rfl

/-- Evaluation of `satClauseVal`. -/
@[simp, grind =]
lemma satClauseVal_apply {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    satClauseVal S x = (∑ i ∈ S, x i) + (∑ i ∈ Finset.univ \ S, (1 - x i)) := by
  rfl

/-- The $n$-dimensional integer-free SAT polytope
$P_n = \{x \in [0, 1]^n : \forall S \subseteq [n],\, \sum_{i \in S} x_i +
\sum_{i \notin S} (1 - x_i) \ge 1\}$. -/
def satPolytope (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ S : Finset (Fin n), (1 : ℝ) ≤ (∑ i ∈ S, x i) + (∑ i ∈ Finset.univ \ S, (1 - x i))}

/-- Definitional unfolding of `satPolytope`. -/
lemma satPolytope_def (n : ℕ) :
    satPolytope n =
      {x | (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
        ∀ S : Finset (Fin n), (1 : ℝ) ≤ (∑ i ∈ S, x i) + (∑ i ∈ Finset.univ \ S, (1 - x i))} := by
  rfl

/-- Membership characterization of `satPolytope`. -/
@[simp, grind =]
lemma mem_satPolytope_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ satPolytope n ↔
      (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
        ∀ S : Finset (Fin n), (1 : ℝ) ≤ (∑ i ∈ S, x i) + (∑ i ∈ Finset.univ \ S, (1 - x i)) := by
  rfl

private lemma half_sub_abs_le_left (t : ℝ) : 1 / 2 - |t - 1 / 2| ≤ t := by
  rcases le_or_gt (t - 1 / 2) 0 with h | h
  · rw [abs_of_nonpos h]
    linarith
  · rw [abs_of_pos h]
    linarith

private lemma half_sub_abs_le_one_sub (t : ℝ) : 1 / 2 - |t - 1 / 2| ≤ 1 - t := by
  rcases le_or_gt (t - 1 / 2) 0 with h | h
  · rw [abs_of_nonpos h]
    linarith
  · rw [abs_of_pos h]
    linarith

private lemma sum_half_sub_abs_eq {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, ((1 / 2 : ℝ) - |x i - 1 / 2|)) =
      (n : ℝ) / 2 - ∑ i : Fin n, |x i - 1 / 2| := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma l1_lower_bound_satClauseVal {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    (n : ℝ) / 2 - (∑ i : Fin n, |x i - 1 / 2|) ≤ satClauseVal S x := by
  rw [← sum_half_sub_abs_eq, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm,
    satClauseVal_apply]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ half_sub_abs_le_left (x i))
    (Finset.sum_le_sum fun i _ ↦ half_sub_abs_le_one_sub (x i))

private lemma exists_satClauseVal_eq_l1 {n : ℕ} (x : Fin n → ℝ) :
    ∃ S : Finset (Fin n),
      satClauseVal S x = (n : ℝ) / 2 - ∑ i : Fin n, |x i - 1 / 2| := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≤ 1 / 2
  refine ⟨S, ?_⟩
  rw [← sum_half_sub_abs_eq, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm,
    satClauseVal_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : x i - 1 / 2 ≤ 0 := by
      have hi' : x i ≤ 1 / 2 := (Finset.mem_filter.mp hi).2
      linarith
    rw [abs_of_nonpos hle]
    ring
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hgt : 0 < x i - 1 / 2 := by
      have hi' : ¬ x i ≤ 1 / 2 := by
        intro h
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      linarith
    rw [abs_of_pos hgt]
    ring

/-- Shifted $\ell_1$-ball characterization of `satPolytope n`:
$x \in P_n \iff x \in [0, 1]^n \land \sum_{i=1}^n |x_i - 1/2| \le n / 2 - 1$. -/
theorem mem_satPolytope_iff_l1 {n : ℕ} {x : Fin n → ℝ} :
    x ∈ satPolytope n ↔
      (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
        (∑ i : Fin n, |x i - 1 / 2|) ≤ (n : ℝ) / 2 - 1 := by
  rw [mem_satPolytope_iff]
  refine and_congr_right fun _ ↦ ⟨fun hclauses ↦ ?_, fun hl1 S ↦ ?_⟩
  · obtain ⟨S, hS⟩ := exists_satClauseVal_eq_l1 x
    have h1 := hclauses S
    rw [← satClauseVal_apply, hS] at h1
    linarith
  · have hlow := l1_lower_bound_satClauseVal S x
    rw [satClauseVal_apply] at hlow
    linarith

/-- Rewriting the $\ell_1$ characterization of `satPolytope n` via `realL1Norm`. -/
theorem mem_satPolytope_iff_realL1Norm {n : ℕ} {x : Fin n → ℝ} :
    x ∈ satPolytope n ↔
      (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
        realL1Norm (fun i ↦ x i - 1 / 2) ≤ (n : ℝ) / 2 - 1 := by
  rw [mem_satPolytope_iff_l1, realL1Norm_def]

/-- Linear constraint normal associated with clause $S \subseteq [n]$, rewriting
$\sum_{i \in S} x_i + \sum_{i \notin S} (1 - x_i) \ge 1$ as $c_S \cdot x \le |(S^c)| - 1$. -/
private def clauseNormal {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then -1 else 1

private def clauseRHS {n : ℕ} (S : Finset (Fin n)) : ℝ :=
  ((Finset.univ \ S).card : ℝ) - 1

private lemma clauseNormal_dotProduct_le_iff {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    clauseNormal S ⬝ᵥ x ≤ clauseRHS S ↔ (1 : ℝ) ≤ satClauseVal S x := by
  have hsplit : clauseNormal S ⬝ᵥ x =
      (∑ i ∈ S, -x i) + (∑ i ∈ Finset.univ \ S, x i) := by
    simp only [dotProduct]
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [clauseNormal, hi]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp [clauseNormal, hni]
  have hsdiff : (∑ i ∈ Finset.univ \ S, (1 - x i)) =
      ((Finset.univ \ S).card : ℝ) - ∑ i ∈ Finset.univ \ S, x i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsplit, Finset.sum_neg_distrib, clauseRHS, satClauseVal_apply, hsdiff]
  constructor <;> intro h <;> linarith

/-- Every `satPolytope n` is compact in $\mathbb{R}^n$. -/
theorem isCompact_satPolytope (n : ℕ) : IsCompact (satPolytope n) := by
  have heq : satPolytope n = Set.Icc (0 : Fin n → ℝ) 1 ∩
      ⋂ S : Finset (Fin n), halfspace (clauseNormal S) (clauseRHS S) := by
    ext x
    simp only [mem_satPolytope_iff, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
      Pi.one_apply, Set.mem_iInter, mem_halfspace_iff, clauseNormal_dotProduct_le_iff,
      satClauseVal_apply]
    exact and_congr_left' ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩,
      fun ⟨h0, h1⟩ i ↦ ⟨h0 i, h1 i⟩⟩
  rw [heq]
  exact isCompact_Icc.inter_right (isClosed_iInter fun S ↦ isClosed_halfspace _ _)

/-- Every `satPolytope n` is convex in $\mathbb{R}^n$. -/
theorem convex_satPolytope (n : ℕ) : Convex ℝ (satPolytope n) := by
  have heq : satPolytope n = Set.Icc (0 : Fin n → ℝ) 1 ∩
      ⋂ S : Finset (Fin n), halfspace (clauseNormal S) (clauseRHS S) := by
    ext x
    simp only [mem_satPolytope_iff, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
      Pi.one_apply, Set.mem_iInter, mem_halfspace_iff, clauseNormal_dotProduct_le_iff,
      satClauseVal_apply]
    exact and_congr_left' ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩,
      fun ⟨h0, h1⟩ i ↦ ⟨h0 i, h1 i⟩⟩
  rw [heq]
  exact (convex_Icc (0 : Fin n → ℝ) 1).inter (convex_iInter fun S ↦ convex_halfspace _ _)

/-- Every `satPolytope n` is integer-free (`Disjoint (satPolytope n) (intPoints (Fin n))`). -/
theorem disjoint_satPolytope_intPoints (n : ℕ) :
    Disjoint (satPolytope n) (intPoints (Fin n)) := by
  rw [Set.disjoint_left]
  intro x hxP hxZ
  rw [mem_satPolytope_iff_l1] at hxP
  rw [mem_intPoints_iff] at hxZ
  have hge : ∀ i : Fin n, (1 / 2 : ℝ) ≤ |x i - 1 / 2| := by
    intro i
    obtain ⟨z, hz⟩ := hxZ i
    rw [← hz]
    rcases le_or_gt z 0 with hz0 | hz1
    · have hle : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hge1 : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hsum : (n : ℝ) / 2 ≤ ∑ i : Fin n, |x i - 1 / 2| := by
    calc (n : ℝ) / 2
        = ∑ _i : Fin n, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      _ ≤ ∑ i : Fin n, |x i - 1 / 2| := Finset.sum_le_sum fun i _ ↦ hge i
  linarith [hxP.2]

/-- For $n \ge 2$, the all-halves vector $(1/2, \dots, 1/2)$ belongs to `satPolytope n`. -/
theorem halfVec_mem_satPolytope {n : ℕ} (hn : 2 ≤ n) :
    (fun _ : Fin n ↦ (1 / 2 : ℝ)) ∈ satPolytope n := by
  rw [mem_satPolytope_iff_l1]
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [sub_self, abs_zero, Finset.sum_const_zero]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- `satPolytope n` is nonempty for all $n \ge 2$. -/
theorem satPolytope_nonempty {n : ℕ} (hn : 2 ≤ n) : (satPolytope n).Nonempty :=
  ⟨fun _ ↦ (1 / 2 : ℝ), halfVec_mem_satPolytope hn⟩

/-- At $n = 0$, `satPolytope 0` is empty. -/
theorem satPolytope_zero_eq_empty : satPolytope 0 = ∅ := by
  ext x
  rw [mem_satPolytope_iff_l1]
  simp only [Nat.cast_zero, zero_div, zero_sub, Finset.univ_eq_empty, Finset.sum_empty,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  norm_num

/-- At $n = 1$, `satPolytope 1` is empty because $|x_0 - 1/2| \le -1/2$ has no solution. -/
theorem satPolytope_one_eq_empty : satPolytope 1 = ∅ := by
  ext x
  rw [mem_satPolytope_iff_l1]
  simp only [Nat.cast_one, Fin.sum_univ_one, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ h
  have habs : 0 ≤ |x 0 - 1 / 2| := abs_nonneg _
  linarith

/-- Indicator $\mathbf{1}_{\overline{S}} \in \{0, 1\}^n$ of the complement of $S \subseteq [n]$. -/
def complementIndicator {n : ℕ} (S : Finset (Fin n)) : Fin n → ℤ :=
  fun i ↦ if i ∈ S then 0 else 1

/-- Definitional unfolding of `complementIndicator`. -/
lemma complementIndicator_def {n : ℕ} (S : Finset (Fin n)) :
    complementIndicator S = fun i : Fin n ↦ if i ∈ S then 0 else 1 := by
  rfl

/-- Coordinate evaluation of `complementIndicator`. -/
@[simp, grind =]
lemma complementIndicator_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    complementIndicator S i = if i ∈ S then 0 else 1 := by
  rfl

/-- Integer criticality of `satPolytope n`: removing any single clause $S_0 \subseteq [n]$ makes
the complement indicator $\mathbf{1}_{\overline{S_0}} \in \{0, 1\}^n$ feasible for all remaining
clauses $S \ne S_0$. -/
theorem complementIndicator_mem_relaxed_satPolytope {n : ℕ} (S₀ : Finset (Fin n)) :
    (∀ i : Fin n, 0 ≤ intToReal (complementIndicator S₀) i ∧
      intToReal (complementIndicator S₀) i ≤ 1) ∧
    ∀ S : Finset (Fin n), S ≠ S₀ →
      (1 : ℝ) ≤ satClauseVal S (intToReal (complementIndicator S₀)) := by
  refine ⟨fun i ↦ ?_, fun S hne ↦ ?_⟩
  · simp only [intToReal_apply, complementIndicator_apply]
    split_ifs <;> constructor <;> norm_num
  · have hnonneg_S : ∀ i ∈ S, (0 : ℝ) ≤ intToReal (complementIndicator S₀) i := by
      intro i _
      simp only [intToReal_apply, complementIndicator_apply]
      split_ifs <;> norm_num
    have hnonneg_c : ∀ i ∈ Finset.univ \ S,
        (0 : ℝ) ≤ 1 - intToReal (complementIndicator S₀) i := by
      intro i _
      simp only [intToReal_apply, complementIndicator_apply]
      split_ifs <;> norm_num
    by_cases hsub : S ⊆ S₀
    · have hnot : ¬ S₀ ⊆ S := fun hsup ↦ hne (Finset.Subset.antisymm hsub hsup)
      obtain ⟨j, hjS₀, hjnotS⟩ := Finset.not_subset.mp hnot
      have hj_mem : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjnotS⟩
      have h1 : (1 : ℝ) ≤ ∑ i ∈ Finset.univ \ S, (1 - intToReal (complementIndicator S₀) i) := by
        calc (1 : ℝ)
            = 1 - intToReal (complementIndicator S₀) j := by simp [hjS₀]
          _ ≤ ∑ i ∈ Finset.univ \ S, (1 - intToReal (complementIndicator S₀) i) :=
              Finset.single_le_sum hnonneg_c hj_mem
      have h0 : (0 : ℝ) ≤ ∑ i ∈ S, intToReal (complementIndicator S₀) i :=
        Finset.sum_nonneg hnonneg_S
      rw [satClauseVal_apply]
      linarith
    · obtain ⟨j, hjS, hjnotS₀⟩ := Finset.not_subset.mp hsub
      have h1 : (1 : ℝ) ≤ ∑ i ∈ S, intToReal (complementIndicator S₀) i := by
        calc (1 : ℝ)
            = intToReal (complementIndicator S₀) j := by simp [hjnotS₀]
          _ ≤ ∑ i ∈ S, intToReal (complementIndicator S₀) i :=
              Finset.single_le_sum hnonneg_S hjS
      have h0 : (0 : ℝ) ≤ ∑ i ∈ Finset.univ \ S, (1 - intToReal (complementIndicator S₀) i) :=
        Finset.sum_nonneg hnonneg_c
      rw [satClauseVal_apply]
      linarith

end SatPolytope

/-! ### Exponential lower bound for general branching proofs -/

section BranchingLowerBound

namespace BranchingTree

/-- Number of leaves $N(\mathcal{T})$ in a general branching tree. -/
def numLeaves {n : ℕ} : BranchingTree n → ℕ
  | leaf => 1
  | branch _ _ l r => l.numLeaves + r.numLeaves

@[simp]
lemma numLeaves_leaf (n : ℕ) : (leaf : BranchingTree n).numLeaves = 1 := by
  rfl

@[simp]
lemma numLeaves_branch {n : ℕ} (a : Fin n → ℤ) (b : ℤ) (l r : BranchingTree n) :
    (branch a b l r).numLeaves = l.numLeaves + r.numLeaves := by
  rfl

/-- Every branching tree has at least one leaf. -/
lemma one_le_numLeaves {n : ℕ} (T : BranchingTree n) : 1 ≤ T.numLeaves := by
  induction T with
  | leaf => exact le_rfl
  | branch _ _ _ _ ihl _ =>
      simp only [numLeaves_branch]
      omega

/-- The number of leaves of a branching tree is at most its total node count `size`. -/
lemma numLeaves_le_size {n : ℕ} (T : BranchingTree n) : T.numLeaves ≤ T.size := by
  induction T with
  | leaf => exact le_rfl
  | branch _ _ l r ihl ihr =>
      change l.numLeaves + r.numLeaves ≤ 1 + l.size + r.size
      omega

end BranchingTree

/-- At $n = 1$, the 1-node tree `BranchingTree.leaf` is a valid branching proof for
`satPolytope 1 = ∅` of size $1 < 2^1 / 1 = 2$, showing that `2 ≤ n` is sharp. -/
theorem satPolytope_one_counterexample :
    (BranchingTree.leaf : BranchingTree 1).IsProofFor (satPolytope 1) ∧
      ((BranchingTree.leaf : BranchingTree 1).size : ℝ) < (2 : ℝ) ^ (1 : ℕ) / ((1 : ℕ) : ℝ) := by
  refine ⟨satPolytope_one_eq_empty, ?_⟩
  change ((1 : ℕ) : ℝ) < (2 : ℝ) ^ (1 : ℕ) / ((1 : ℕ) : ℝ)
  norm_num

/-- Sub-polytope of `[0, 1]^n` enforcing only a subset `U` of SAT clauses. -/
private def satSubPolytope (n : ℕ) (U : Finset (Finset (Fin n))) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ S ∈ U, (1 : ℝ) ≤ satClauseVal S x}

private lemma satSubPolytope_anti {n : ℕ} {U₁ U₂ : Finset (Finset (Fin n))} (h : U₁ ⊆ U₂) :
    satSubPolytope n U₂ ⊆ satSubPolytope n U₁ :=
  fun _ hx ↦ ⟨hx.1, fun S hS ↦ hx.2 S (h hS)⟩

private lemma polyhedronSet_snoc {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (rhs : Fin d → ℝ)
    (row : Fin n → ℝ) (β : ℝ) :
    polyhedronSet (Matrix.of (Fin.snoc (fun k ↦ A k) row)) (Fin.snoc rhs β) =
      polyhedronSet A rhs ∩ halfspace row β := by
  ext x
  simp only [mem_polyhedronSet_iff, Set.mem_inter_iff, mem_halfspace_iff]
  constructor
  · intro hall
    refine ⟨fun k ↦ ?_, ?_⟩
    · simpa [Matrix.mulVec, dotProduct] using hall k.castSucc
    · simpa [Matrix.mulVec, dotProduct] using hall (Fin.last d)
  · rintro ⟨hA, hlast⟩ k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simpa [Matrix.mulVec, dotProduct] using hlast
    · simpa [Matrix.mulVec, dotProduct] using hA i

/-- Single-leaf clause extraction via `exists_isGenFarkasCert_iff` on $[0, 1]^n$: for $n \ge 2$,
if `satPolytope n ∩ polyhedronSet A rhs = ∅`, then at most $n$ clauses of `satPolytope n` suffice
to keep the intersection with `polyhedronSet A rhs` empty. -/
private lemma exists_leaf_clause_subset {n d : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin d) (Fin n) ℝ) (rhs : Fin d → ℝ)
    (hempty : satPolytope n ∩ polyhedronSet A rhs = ∅) :
    ∃ U : Finset (Finset (Fin n)),
      U.card ≤ n ∧ satSubPolytope n U ∩ polyhedronSet A rhs = ∅ := by
  classical
  let ev := Fintype.equivFin (Finset (Fin n))
  let r := Fintype.card (Finset (Fin n))
  let eSum : (Finset (Fin n) ⊕ Fin d) ≃ Fin (r + d) :=
    (Equiv.sumCongr ev (Equiv.refl (Fin d))).trans finSumFinEquiv
  let M : Matrix (Fin (r + d)) (Fin n) ℝ := fun idx j ↦
    match eSum.symm idx with
    | Sum.inl S => clauseNormal S j
    | Sum.inr k => A k j
  let v : Fin (r + d) → ℝ := fun idx ↦
    match eSum.symm idx with
    | Sum.inl S => clauseRHS S
    | Sum.inr k => rhs k
  let K : Set (Fin n → ℝ) := Set.Icc (0 : Fin n → ℝ) 1
  have hKM_empty : K ∩ polyhedronSet M v = ∅ := by
    rw [← hempty]
    ext x
    simp only [K, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply,
      mem_polyhedronSet_iff, mem_satPolytope_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, hMv⟩
      refine ⟨⟨fun i ↦ ⟨h0 i, h1 i⟩, fun S ↦ ?_⟩, fun k ↦ ?_⟩
      · have hS := hMv (eSum (Sum.inl S))
        simp only [Matrix.mulVec, M, v, Equiv.symm_apply_apply] at hS
        exact (clauseNormal_dotProduct_le_iff S x).mp hS
      · have hk := hMv (eSum (Sum.inr k))
        simpa [Matrix.mulVec, M, v, Equiv.symm_apply_apply] using hk
    · rintro ⟨⟨hcube, hclauses⟩, hAx⟩
      refine ⟨⟨fun i ↦ (hcube i).1, fun i ↦ (hcube i).2⟩, fun idx ↦ ?_⟩
      rcases hcase : eSum.symm idx with S | k
      · simp only [Matrix.mulVec, M, v, hcase]
        exact (clauseNormal_dotProduct_le_iff S x).mpr (hclauses S)
      · simpa [Matrix.mulVec, M, v, hcase] using hAx k
  obtain ⟨lam, ⟨hlam_nonneg, hlam_pos⟩, hsupp_card⟩ :=
    (exists_isGenFarkasCert_iff isCompact_Icc (convex_Icc 0 1) M v).mp hKM_empty
  let supp : Finset (Fin (r + d)) := Finset.univ.filter fun idx ↦ lam idx ≠ 0
  let U : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ lam (eSum (Sum.inl S)) ≠ 0
  have hU_empty : satSubPolytope n U ∩ polyhedronSet A rhs = ∅ := by
    by_contra hne
    obtain ⟨x, hxU, hxA⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hxK : x ∈ K := ⟨fun i ↦ (hxU.1 i).1, fun i ↦ (hxU.1 i).2⟩
    have hnonpos : lam ⬝ᵥ (M *ᵥ x - v) ≤ 0 := by
      refine Finset.sum_nonpos fun idx _ ↦ ?_
      by_cases hzero : lam idx = 0
      · simp [hzero]
      · refine mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg idx) (sub_nonpos.mpr ?_)
        rcases hcase : eSum.symm idx with S | k
        · have hS_idx : eSum (Sum.inl S) = idx := by
            simpa using congrArg eSum hcase.symm
          have hS_mem : S ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ S, by rwa [hS_idx]⟩
          simp only [Matrix.mulVec, M, v, hcase]
          exact (clauseNormal_dotProduct_le_iff S x).mpr (hxU.2 S hS_mem)
        · simpa [Matrix.mulVec, M, v, hcase] using hxA k
    exact not_lt_of_ge hnonpos (hlam_pos x hxK)
  have hU_card : U.card ≤ n := by
    let emb : Finset (Fin n) ↪ Fin (r + d) :=
      ⟨fun S ↦ eSum (Sum.inl S), fun S₁ S₂ h ↦ Sum.inl.inj (eSum.injective h)⟩
    have hmap_sub : U.map emb ⊆ supp := by
      intro idx hidx
      rcases Finset.mem_map.mp hidx with ⟨S, hS, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩
    by_contra! hgt
    have hcard_ge : n + 1 ≤ (U.map emb).card := by simpa using hgt
    have heq_supp : U.map emb = supp :=
      Finset.eq_of_subset_of_card_le hmap_sub (hsupp_card.trans hcard_ge)
    have hpath_zero : ∀ k : Fin d, lam (eSum (Sum.inr k)) = 0 := by
      intro k
      by_contra hk_ne
      have hk_mem : eSum (Sum.inr k) ∈ U.map emb := by
        rw [heq_supp]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_ne⟩
      rcases Finset.mem_map.mp hk_mem with ⟨S, _, hEq⟩
      exact Sum.inl_ne_inr (eSum.injective hEq)
    let x₀ : Fin n → ℝ := fun _ ↦ 1 / 2
    have hx₀P : x₀ ∈ satPolytope n := halfVec_mem_satPolytope hn
    have hx₀K : x₀ ∈ K := ⟨fun i ↦ (hx₀P.1 i).1, fun i ↦ (hx₀P.1 i).2⟩
    have hnonpos₀ : lam ⬝ᵥ (M *ᵥ x₀ - v) ≤ 0 := by
      refine Finset.sum_nonpos fun idx _ ↦ ?_
      rcases hcase : eSum.symm idx with S | k
      · refine mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg idx) (sub_nonpos.mpr ?_)
        simp only [Matrix.mulVec, M, v, hcase]
        exact (clauseNormal_dotProduct_le_iff S x₀).mpr (hx₀P.2 S)
      · have hk_idx : eSum (Sum.inr k) = idx := by
          simpa using congrArg eSum hcase.symm
        have hz : lam idx = 0 := hk_idx ▸ hpath_zero k
        simp [hz]
    exact not_lt_of_ge hnonpos₀ (hlam_pos x₀ hx₀K)
  exact ⟨U, hU_card, hU_empty⟩

/-- Inductive clause-counting lemma over all leaves of a branching tree. -/
private lemma exists_tree_clause_subset {n : ℕ} (hn : 2 ≤ n) (T : BranchingTree n) :
    ∀ {d : ℕ} (A : Matrix (Fin d) (Fin n) ℝ) (rhs : Fin d → ℝ),
      T.IsProofFor (satPolytope n ∩ polyhedronSet A rhs) →
      ∃ U : Finset (Finset (Fin n)),
        U.card ≤ n * T.numLeaves ∧
          T.IsProofFor (satSubPolytope n U ∩ polyhedronSet A rhs) := by
  classical
  induction T with
  | leaf =>
      intro d A rhs hleaf
      obtain ⟨U, hU_card, hU_empty⟩ := exists_leaf_clause_subset hn A rhs hleaf
      exact ⟨U, by simpa using hU_card, hU_empty⟩
  | branch a b l r ihl ihr =>
      intro d A rhs ⟨hl, hr⟩
      have hl' : l.IsProofFor
          (satPolytope n ∩ polyhedronSet (Matrix.of (Fin.snoc (fun k ↦ A k) (intToReal a)))
            (Fin.snoc rhs (b : ℝ))) := by
        rwa [polyhedronSet_snoc, ← Set.inter_assoc]
      have hr' : r.IsProofFor
          (satPolytope n ∩ polyhedronSet (Matrix.of (Fin.snoc (fun k ↦ A k) (intToReal (-a))))
            (Fin.snoc rhs ((-b - 1 : ℤ) : ℝ))) := by
        rwa [polyhedronSet_snoc, ← Set.inter_assoc]
      obtain ⟨U_l, hUl_card, hUl_proof⟩ := ihl _ _ hl'
      obtain ⟨U_r, hUr_card, hUr_proof⟩ := ihr _ _ hr'
      refine ⟨U_l ∪ U_r, ?_, ?_, ?_⟩
      · calc (U_l ∪ U_r).card
            ≤ U_l.card + U_r.card := Finset.card_union_le U_l U_r
          _ ≤ n * l.numLeaves + n * r.numLeaves := add_le_add hUl_card hUr_card
          _ = n * (BranchingTree.branch a b l r).numLeaves := by
              rw [BranchingTree.numLeaves_branch, mul_add]
      · rw [polyhedronSet_snoc, ← Set.inter_assoc] at hUl_proof
        exact hUl_proof.mono (Set.inter_subset_inter_left _
          (Set.inter_subset_inter_left _ (satSubPolytope_anti Finset.subset_union_left)))
      · rw [polyhedronSet_snoc, ← Set.inter_assoc] at hUr_proof
        exact hUr_proof.mono (Set.inter_subset_inter_left _
          (Set.inter_subset_inter_left _ (satSubPolytope_anti Finset.subset_union_right)))

/-- Natural-number form of the exponential leaf lower bound: for $n \ge 2$, every general
branching proof `T` for `satPolytope n` satisfies $2^n \le n \cdot N(\mathcal{T})$. -/
theorem two_pow_le_mul_numLeaves_of_isProofFor_satPolytope {n : ℕ} (hn : 2 ≤ n)
    {T : BranchingTree n} (hT : T.IsProofFor (satPolytope n)) :
    2 ^ n ≤ n * T.numLeaves := by
  classical
  have hroot : satPolytope n ∩ polyhedronSet (Matrix.of ![] : Matrix (Fin 0) (Fin n) ℝ) ![] =
      satPolytope n := by
    ext x
    simp [mem_polyhedronSet_iff]
  obtain ⟨U, hU_card, hU_proof⟩ :=
    exists_tree_clause_subset hn T (Matrix.of ![]) ![] (hroot.symm ▸ hT)
  have hU_root : satSubPolytope n U ∩
      polyhedronSet (Matrix.of ![] : Matrix (Fin 0) (Fin n) ℝ) ![] = satSubPolytope n U := by
    ext x
    simp [mem_polyhedronSet_iff]
  rw [hU_root] at hU_proof
  have hU_eq_univ : U = Finset.univ := by
    by_contra hne_univ
    obtain ⟨S₀, _, hS₀_not⟩ := Finset.not_subset.mp
      (fun h ↦ hne_univ (Finset.eq_univ_of_forall fun S ↦ h (Finset.mem_univ S)))
    have hcrit := complementIndicator_mem_relaxed_satPolytope S₀
    have hz_mem : intToReal (complementIndicator S₀) ∈ satSubPolytope n U :=
      ⟨hcrit.1, fun S hSU ↦ hcrit.2 S fun hEq ↦ hS₀_not (hEq ▸ hSU)⟩
    exact BranchingTree.exists_leaf_mem (satSubPolytope n U) T
      (complementIndicator S₀) hz_mem hU_proof
  have hcard_U : U.card = 2 ^ n := by
    rw [hU_eq_univ, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  omega

/-- Exponential lower bound for general branching proofs of `satPolytope n`: for every $n \ge 2$
and every branching proof `T` of `satPolytope n`, both the leaf count and total tree size are at
least $2^n / n$. -/
theorem satPolytope_branching_lower_bound {n : ℕ} (hn : 2 ≤ n)
    {T : BranchingTree n} (hT : T.IsProofFor (satPolytope n)) :
    (2 : ℝ) ^ n / (n : ℝ) ≤ (T.numLeaves : ℝ) ∧
      (2 : ℝ) ^ n / (n : ℝ) ≤ (T.size : ℝ) := by
  have hnat := two_pow_le_mul_numLeaves_of_isProofFor_satPolytope hn hT
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hleaves : (2 : ℝ) ^ n / (n : ℝ) ≤ (T.numLeaves : ℝ) := by
    rw [div_le_iff₀' hn_pos]
    exact_mod_cast hnat
  have hsize_le : (T.numLeaves : ℝ) ≤ (T.size : ℝ) := by
    exact_mod_cast T.numLeaves_le_size
  exact ⟨hleaves, hleaves.trans hsize_le⟩

end BranchingLowerBound

/-! ### Extended formulation $Q_n$ and mixed-integer branching lower bound -/

section ExtendedFormulation

/-- Index of the $i$-th primary coordinate $x_i$ inside `Fin (2 * n)`. -/
def fstCoord {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨i.1, by omega⟩

/-- Index of the $i$-th auxiliary coordinate $y_i$ inside `Fin (2 * n)`. -/
def sndCoord {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨n + i.1, by omega⟩

/-- Projection $\mathbb{R}^{2n} \to \mathbb{R}^n$ onto the first $n$ coordinates. -/
def extProj {n : ℕ} (z : Fin (2 * n) → ℝ) : Fin n → ℝ :=
  fun i ↦ z (fstCoord i)

/-- Definitional unfolding of `extProj`. -/
lemma extProj_def {n : ℕ} (z : Fin (2 * n) → ℝ) :
    extProj z = fun i ↦ z (fstCoord i) := by
  rfl

/-- Coordinate evaluation of `extProj`. -/
@[simp, grind =]
lemma extProj_apply {n : ℕ} (z : Fin (2 * n) → ℝ) (i : Fin n) :
    extProj z i = z (fstCoord i) := by
  rfl

/-- The compactly described extended formulation
$Q_n = \{(x, y) \in [0, 1]^{2n} : \sum_{i=1}^n y_i \le n / 2 - 1,\;
\pm (x_i - 1/2) \le y_i \text{ for all } i \in [n]\}$. -/
def extSatPolytope (n : ℕ) : Set (Fin (2 * n) → ℝ) :=
  {z | (∀ k : Fin (2 * n), 0 ≤ z k ∧ z k ≤ 1) ∧
    (∑ i : Fin n, z (sndCoord i)) ≤ (n : ℝ) / 2 - 1 ∧
    ∀ i : Fin n,
      z (fstCoord i) - 1 / 2 ≤ z (sndCoord i) ∧
        -(z (fstCoord i) - 1 / 2) ≤ z (sndCoord i)}

/-- Definitional unfolding of `extSatPolytope`. -/
lemma extSatPolytope_def (n : ℕ) :
    extSatPolytope n =
      {z | (∀ k : Fin (2 * n), 0 ≤ z k ∧ z k ≤ 1) ∧
        (∑ i : Fin n, z (sndCoord i)) ≤ (n : ℝ) / 2 - 1 ∧
        ∀ i : Fin n,
          z (fstCoord i) - 1 / 2 ≤ z (sndCoord i) ∧
            -(z (fstCoord i) - 1 / 2) ≤ z (sndCoord i)} := by
  rfl

/-- Membership characterization of `extSatPolytope`. -/
@[simp, grind =]
lemma mem_extSatPolytope_iff {n : ℕ} {z : Fin (2 * n) → ℝ} :
    z ∈ extSatPolytope n ↔
      (∀ k : Fin (2 * n), 0 ≤ z k ∧ z k ≤ 1) ∧
        (∑ i : Fin n, z (sndCoord i)) ≤ (n : ℝ) / 2 - 1 ∧
        ∀ i : Fin n,
          z (fstCoord i) - 1 / 2 ≤ z (sndCoord i) ∧
            -(z (fstCoord i) - 1 / 2) ≤ z (sndCoord i) := by
  rfl

/-- Exact projection identity: projecting `extSatPolytope n` onto the first $n$ coordinates
recovers `satPolytope n`. -/
theorem image_extProj_extSatPolytope (n : ℕ) :
    extProj '' extSatPolytope n = satPolytope n := by
  ext x
  simp only [Set.mem_image, mem_extSatPolytope_iff, mem_satPolytope_iff_l1]
  constructor
  · rintro ⟨z, ⟨hz_cube, hz_sum, hz_abs⟩, rfl⟩
    refine ⟨fun i ↦ hz_cube (fstCoord i), ?_⟩
    calc ∑ i : Fin n, |z (fstCoord i) - 1 / 2|
        ≤ ∑ i : Fin n, z (sndCoord i) :=
          Finset.sum_le_sum fun i _ ↦ abs_le.mpr ⟨by linarith [(hz_abs i).2], (hz_abs i).1⟩
      _ ≤ (n : ℝ) / 2 - 1 := hz_sum
  · rintro ⟨hx_cube, hx_l1⟩
    let z : Fin (2 * n) → ℝ := fun k ↦
      if hk : k.1 < n then x ⟨k.1, hk⟩ else |x ⟨k.1 - n, by omega⟩ - 1 / 2|
    have hfst : ∀ i : Fin n, z (fstCoord i) = x i := fun i ↦ by
      simp [z, fstCoord, i.2]
    have hsnd : ∀ i : Fin n, z (sndCoord i) = |x i - 1 / 2| := fun i ↦ by
      have hnot : ¬ (n + i.1 < n) := by omega
      simp [z, sndCoord, hnot]
    refine ⟨z, ⟨fun k ↦ ?_, ?_, fun i ↦ ?_⟩, funext hfst⟩
    · by_cases hk : k.1 < n
      · simpa [z, hk] using hx_cube ⟨k.1, hk⟩
      · simp only [z, hk, ↓reduceDIte]
        have hxi := hx_cube ⟨k.1 - n, by omega⟩
        refine ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · simpa [hsnd] using hx_l1
    · rw [hfst, hsnd]
      exact ⟨le_abs_self _, neg_le_abs _⟩

/-- Every `extSatPolytope n` is compact in $\mathbb{R}^{2n}$. -/
theorem isCompact_extSatPolytope (n : ℕ) : IsCompact (extSatPolytope n) := by
  have hclosed_sum : IsClosed {z : Fin (2 * n) → ℝ |
      (∑ i : Fin n, z (sndCoord i)) ≤ (n : ℝ) / 2 - 1} :=
    isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply (sndCoord i))
      continuous_const
  have hclosed_abs : IsClosed {z : Fin (2 * n) → ℝ | ∀ i : Fin n,
      z (fstCoord i) - 1 / 2 ≤ z (sndCoord i) ∧ -(z (fstCoord i) - 1 / 2) ≤ z (sndCoord i)} := by
    have heq : {z : Fin (2 * n) → ℝ | ∀ i : Fin n,
        z (fstCoord i) - 1 / 2 ≤ z (sndCoord i) ∧ -(z (fstCoord i) - 1 / 2) ≤ z (sndCoord i)} =
      ⋂ i : Fin n, ({z : Fin (2 * n) → ℝ | z (fstCoord i) - 1 / 2 ≤ z (sndCoord i)} ∩
        {z : Fin (2 * n) → ℝ | -(z (fstCoord i) - 1 / 2) ≤ z (sndCoord i)}) := by
      ext z
      simp
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    have hf : Continuous (fun z : Fin (2 * n) → ℝ ↦ z (fstCoord i) - 1 / 2) :=
      (continuous_apply (fstCoord i)).sub continuous_const
    exact (isClosed_le hf (continuous_apply (sndCoord i))).inter
      (isClosed_le hf.neg (continuous_apply (sndCoord i)))
  have heq : extSatPolytope n =
      Set.Icc (0 : Fin (2 * n) → ℝ) 1 ∩
        ({z | (∑ i : Fin n, z (sndCoord i)) ≤ (n : ℝ) / 2 - 1} ∩
          {z | ∀ i : Fin n, z (fstCoord i) - 1 / 2 ≤ z (sndCoord i) ∧
            -(z (fstCoord i) - 1 / 2) ≤ z (sndCoord i)}) := by
    ext z
    simp only [mem_extSatPolytope_iff, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
      Pi.one_apply, Set.mem_ofPred_eq]
    exact and_congr_left' ⟨fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩,
      fun ⟨h0, h1⟩ k ↦ ⟨h0 k, h1 k⟩⟩
  rw [heq]
  exact isCompact_Icc.inter_right (hclosed_sum.inter hclosed_abs)

/-- Every `extSatPolytope n` is convex in $\mathbb{R}^{2n}$. -/
theorem convex_extSatPolytope (n : ℕ) : Convex ℝ (extSatPolytope n) := by
  intro z₁ hz₁ z₂ hz₂ u v hu hv huv
  rw [mem_extSatPolytope_iff] at hz₁ hz₂ ⊢
  refine ⟨fun k ↦ ⟨?_, ?_⟩, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hu (hz₁.1 k).1) (mul_nonneg hv (hz₂.1 k).1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc u * z₁ k + v * z₂ k
        ≤ u * 1 + v * 1 := by gcongr; exacts [(hz₁.1 k).2, (hz₂.1 k).2]
      _ = 1 := by linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc u * (∑ i : Fin n, z₁ (sndCoord i)) + v * (∑ i : Fin n, z₂ (sndCoord i))
        ≤ u * ((n : ℝ) / 2 - 1) + v * ((n : ℝ) / 2 - 1) := by gcongr; exacts [hz₁.2.1, hz₂.2.1]
      _ = (u + v) * ((n : ℝ) / 2 - 1) := by ring
      _ = (n : ℝ) / 2 - 1 := by rw [huv, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hz₁.2.2 i).1 hu
    have h2 := mul_le_mul_of_nonneg_left (hz₂.2.2 i).1 hv
    have heq : u * z₁ (fstCoord i) + v * z₂ (fstCoord i) - 1 / 2 =
        u * (z₁ (fstCoord i) - 1 / 2) + v * (z₂ (fstCoord i) - 1 / 2) := by
      calc u * z₁ (fstCoord i) + v * z₂ (fstCoord i) - 1 / 2
          = u * z₁ (fstCoord i) + v * z₂ (fstCoord i) - (u + v) * (1 / 2) := by rw [huv, one_mul]
        _ = u * (z₁ (fstCoord i) - 1 / 2) + v * (z₂ (fstCoord i) - 1 / 2) := by ring
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hz₁.2.2 i).2 hu
    have h2 := mul_le_mul_of_nonneg_left (hz₂.2.2 i).2 hv
    have heq : -(u * z₁ (fstCoord i) + v * z₂ (fstCoord i) - 1 / 2) =
        u * -(z₁ (fstCoord i) - 1 / 2) + v * -(z₂ (fstCoord i) - 1 / 2) := by
      calc -(u * z₁ (fstCoord i) + v * z₂ (fstCoord i) - 1 / 2)
          = -(u * z₁ (fstCoord i) + v * z₂ (fstCoord i) - (u + v) * (1 / 2)) := by
              rw [huv, one_mul]
        _ = u * -(z₁ (fstCoord i) - 1 / 2) + v * -(z₂ (fstCoord i) - 1 / 2) := by ring
    linarith

/-- At $n = 1$, `extSatPolytope 1` is empty. -/
theorem extSatPolytope_one_eq_empty : extSatPolytope 1 = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hx : extProj z ∈ satPolytope 1 := by
    rw [← image_extProj_extSatPolytope 1]
    exact ⟨z, hz, rfl⟩
  rwa [satPolytope_one_eq_empty] at hx

/-- `extSatPolytope n` is disjoint from mixed-integer points $\mathbb{Z}^n \times \mathbb{R}^n$. -/
theorem disjoint_extSatPolytope_mixedIntPoints (n : ℕ) :
    Disjoint (extSatPolytope n) (mixedIntPoints {k : Fin (2 * n) | k.1 < n}) := by
  rw [Set.disjoint_left]
  intro z hzQ hzM
  have hxP : extProj z ∈ satPolytope n := by
    rw [← image_extProj_extSatPolytope n]
    exact ⟨z, hzQ, rfl⟩
  have hxZ : extProj z ∈ intPoints (Fin n) := by
    rw [mem_intPoints_iff]
    intro i
    exact hzM (fstCoord i) i.2
  exact Set.disjoint_left.mp (disjoint_satPolytope_intPoints n) hxP hxZ

namespace BranchingTree

/-- A branching tree in $\mathbb{R}^m$ is a mixed-integer branching tree on the first $k$
coordinates ($\mathbb{Z}^k \times \{0\}^{m - k}$) if every internal branch normal vanishes on all
coordinates $\ge k$. -/
def IsMixedInt (k : ℕ) {m : ℕ} : BranchingTree m → Prop
  | leaf => True
  | branch a _ l r => (∀ j : Fin m, k ≤ j.1 → a j = 0) ∧ l.IsMixedInt k ∧ r.IsMixedInt k

@[simp]
lemma isMixedInt_leaf (k m : ℕ) : (leaf : BranchingTree m).IsMixedInt k := by
  trivial

@[simp]
lemma isMixedInt_branch {k m : ℕ} (a : Fin m → ℤ) (b : ℤ) (l r : BranchingTree m) :
    (branch a b l r).IsMixedInt k ↔
      (∀ j : Fin m, k ≤ j.1 → a j = 0) ∧ l.IsMixedInt k ∧ r.IsMixedInt k := by
  rfl

/-- Soundness of mixed-integer branching proofs: if `T` is supported on the first $k$ coordinates
and `T.IsProofFor K`, then `K` is disjoint from `mixedIntPoints {j | j.1 < k}`. -/
theorem disjoint_mixedIntPoints_of_isProofFor {k m : ℕ} {K : Set (Fin m → ℝ)}
    {T : BranchingTree m} (hM : T.IsMixedInt k) (hT : T.IsProofFor K) :
    Disjoint K (mixedIntPoints {j : Fin m | j.1 < k}) := by
  rw [Set.disjoint_left]
  intro z hzK hzM
  induction T generalizing K with
  | leaf =>
      change K = ∅ at hT
      rwa [hT] at hzK
  | branch a b l r ihl ihr =>
      rcases hM with ⟨ha_supp, hMl, hMr⟩
      rcases hT with ⟨hl, hr⟩
      choose mInt hmInt using fun (j : Fin m) (hj : j.1 < k) ↦ hzM j hj
      let s : ℤ := ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
        if hj : j.1 < k then a j * mInt j hj else 0
      have hdot : intToReal a ⬝ᵥ z = (s : ℝ) := by
        simp only [dotProduct, s, Int.cast_sum]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.1 < k)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < k),
            intToReal a j * z j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hge : k ≤ j.1 := not_lt.mp (Finset.mem_filter.mp hj).2
          simp [ha_supp j hge]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : j.1 < k := (Finset.mem_filter.mp hj).2
        simp [hlt, ← hmInt j hlt]
      rcases le_or_gt s b with hle | hgt
      · exact ihl hMl hl ⟨hzK, by rw [mem_halfspace_iff, hdot]; exact_mod_cast hle⟩
      · refine ihr hMr hr ⟨hzK, ?_⟩
        rw [mem_halfspace_iff, intToReal_neg, neg_dotProduct, hdot]
        have hneg : ((-s : ℤ) : ℝ) ≤ ((-b - 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : -s ≤ -b - 1)
        exact le_trans (by push_cast; rfl) hneg

/-- Projection of a `BranchingTree (2 * n)` onto the first $n$ coordinates. -/
def projFirst (n : ℕ) : BranchingTree (2 * n) → BranchingTree n
  | leaf => leaf
  | branch a b l r => branch (fun i ↦ a (fstCoord i)) b (l.projFirst n) (r.projFirst n)

@[simp]
lemma size_projFirst {n : ℕ} (T : BranchingTree (2 * n)) :
    (T.projFirst n).size = T.size := by
  induction T with
  | leaf => rfl
  | branch _ _ l r ihl ihr =>
      change 1 + (l.projFirst n).size + (r.projFirst n).size = 1 + l.size + r.size
      omega

@[simp]
lemma numLeaves_projFirst {n : ℕ} (T : BranchingTree (2 * n)) :
    (T.projFirst n).numLeaves = T.numLeaves := by
  induction T with
  | leaf => rfl
  | branch _ _ _ _ ihl ihr => simp [projFirst, numLeaves, ihl, ihr]

private lemma dotProduct_eq_projFirst_of_supp {n : ℕ} {a : Fin (2 * n) → ℤ}
    (ha : ∀ k : Fin (2 * n), n ≤ k.1 → a k = 0) (z : Fin (2 * n) → ℝ) :
    intToReal a ⬝ᵥ z = intToReal (fun i : Fin n ↦ a (fstCoord i)) ⬝ᵥ extProj z := by
  simp only [dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * n) ↦ k.1 < n)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ ¬ k.1 < n),
      intToReal a k * z k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hge : n ≤ k.1 := not_lt.mp (Finset.mem_filter.mp hk).2
    simp [ha k hge]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ fstCoord i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma image_extProj_inter_halfspace {n : ℕ} (K : Set (Fin (2 * n) → ℝ))
    {a : Fin (2 * n) → ℤ} (ha : ∀ k : Fin (2 * n), n ≤ k.1 → a k = 0) (β : ℝ) :
    extProj '' (K ∩ halfspace (intToReal a) β) =
      (extProj '' K) ∩ halfspace (intToReal (fun i : Fin n ↦ a (fstCoord i))) β := by
  ext x
  simp only [Set.mem_image, Set.mem_inter_iff, mem_halfspace_iff]
  constructor
  · rintro ⟨z, ⟨hzK, hzH⟩, rfl⟩
    rw [dotProduct_eq_projFirst_of_supp ha z] at hzH
    exact ⟨⟨z, hzK, rfl⟩, hzH⟩
  · rintro ⟨⟨z, hzK, rfl⟩, hxH⟩
    refine ⟨z, ⟨hzK, ?_⟩, rfl⟩
    rwa [dotProduct_eq_projFirst_of_supp ha z]

/-- Exact equivalence between mixed-integer branching proofs on $K \subseteq \mathbb{R}^{2n}$ and
pure-integer branching proofs on its first-$n$-coordinate projection `extProj '' K`. -/
theorem isProofFor_iff_projFirst {n : ℕ} (K : Set (Fin (2 * n) → ℝ))
    {T : BranchingTree (2 * n)} (hM : T.IsMixedInt n) :
    T.IsProofFor K ↔ (T.projFirst n).IsProofFor (extProj '' K) := by
  induction T generalizing K with
  | leaf =>
      change K = ∅ ↔ extProj '' K = ∅
      simp
  | branch a b l r ihl ihr =>
      rcases hM with ⟨ha, hMl, hMr⟩
      have ha_neg : ∀ k : Fin (2 * n), n ≤ k.1 → (-a) k = 0 := fun k hk ↦ by
        simp [ha k hk]
      change (l.IsProofFor (K ∩ halfspace (intToReal a) (b : ℝ)) ∧
          r.IsProofFor (K ∩ halfspace (intToReal (-a)) ((-b - 1 : ℤ) : ℝ))) ↔
        ((l.projFirst n).IsProofFor
            ((extProj '' K) ∩ halfspace (intToReal (fun i ↦ a (fstCoord i))) (b : ℝ)) ∧
          (r.projFirst n).IsProofFor
            ((extProj '' K) ∩ halfspace (intToReal (-fun i ↦ a (fstCoord i)))
              ((-b - 1 : ℤ) : ℝ)))
      have hneg_eq : (-fun i : Fin n ↦ a (fstCoord i)) = fun i : Fin n ↦ (-a) (fstCoord i) := rfl
      rw [ihl _ hMl, ihr _ hMr, image_extProj_inter_halfspace K ha,
        image_extProj_inter_halfspace K ha_neg, hneg_eq]

end BranchingTree

/-- At $n = 1$, the 1-node tree `BranchingTree.leaf` is a valid mixed-integer branching proof for
`extSatPolytope 1 = ∅` of size $1 < 2^1 / 1 = 2$. -/
theorem extSatPolytope_one_counterexample :
    (BranchingTree.leaf : BranchingTree (2 * 1)).IsMixedInt 1 ∧
      (BranchingTree.leaf : BranchingTree (2 * 1)).IsProofFor (extSatPolytope 1) ∧
      ((BranchingTree.leaf : BranchingTree (2 * 1)).size : ℝ) <
        (2 : ℝ) ^ (1 : ℕ) / ((1 : ℕ) : ℝ) := by
  refine ⟨trivial, extSatPolytope_one_eq_empty, ?_⟩
  change ((1 : ℕ) : ℝ) < (2 : ℝ) ^ (1 : ℕ) / ((1 : ℕ) : ℝ)
  norm_num

/-- Exponential lower bound for mixed-integer branching proofs of the extended formulation
`extSatPolytope n`: for every $n \ge 2$ and every mixed-integer branching proof `T` of
`extSatPolytope n`, both the leaf count and total tree size are at least $2^n / n$. -/
theorem extSatPolytope_mixedBranching_lower_bound {n : ℕ} (hn : 2 ≤ n)
    {T : BranchingTree (2 * n)} (hM : T.IsMixedInt n)
    (hT : T.IsProofFor (extSatPolytope n)) :
    (2 : ℝ) ^ n / (n : ℝ) ≤ (T.numLeaves : ℝ) ∧
      (2 : ℝ) ^ n / (n : ℝ) ≤ (T.size : ℝ) := by
  have hproj : (T.projFirst n).IsProofFor (satPolytope n) := by
    rw [← image_extProj_extSatPolytope n]
    exact (BranchingTree.isProofFor_iff_projFirst (extSatPolytope n) hM).mp hT
  simpa using satPolytope_branching_lower_bound hn hproj

end ExtendedFormulation

/-! ### Polynomial-size refutation of $Q_n$ by $n$ split cuts -/

section SplitCutRefutation

/-- A linear inequality $c \cdot z \le d$ is a valid mixed-integer split cut for
$K \subseteq \mathbb{R}^{2n}$ (with respect to $\mathbb{Z}^n \times \mathbb{R}^n$) if there is an
integer disjunction $a \cdot z \le b$ vs $a \cdot z \ge b + 1$ supported on the first $n$
coordinates such that $c \cdot z \le d$ holds on both $K \cap \{a \cdot z \le b\}$ and
$K \cap \{a \cdot z \ge b + 1\}$. -/
def IsMixedSplitCut {n : ℕ} (K : Set (Fin (2 * n) → ℝ)) (c : Fin (2 * n) → ℝ) (d : ℝ) : Prop :=
  ∃ (a : Fin (2 * n) → ℤ) (b : ℤ),
    (∀ k : Fin (2 * n), n ≤ k.1 → a k = 0) ∧
    (K ∩ halfspace (intToReal a) (b : ℝ) ⊆ halfspace c d) ∧
    (K ∩ halfspace (intToReal (-a)) ((-b - 1 : ℤ) : ℝ) ⊆ halfspace c d)

/-- Definitional unfolding of `IsMixedSplitCut`. -/
lemma isMixedSplitCut_def {n : ℕ} (K : Set (Fin (2 * n) → ℝ)) (c : Fin (2 * n) → ℝ) (d : ℝ) :
    IsMixedSplitCut K c d ↔
      ∃ (a : Fin (2 * n) → ℤ) (b : ℤ),
        (∀ k : Fin (2 * n), n ≤ k.1 → a k = 0) ∧
        (K ∩ halfspace (intToReal a) (b : ℝ) ⊆ halfspace c d) ∧
        (K ∩ halfspace (intToReal (-a)) ((-b - 1 : ℤ) : ℝ) ⊆ halfspace c d) := by
  rfl

/-- Every mixed-integer split cut is valid on $K \cap (\mathbb{Z}^n \times \mathbb{R}^n)$. -/
theorem subset_halfspace_of_isMixedSplitCut {n : ℕ} {K : Set (Fin (2 * n) → ℝ)}
    {c : Fin (2 * n) → ℝ} {d : ℝ} (hcut : IsMixedSplitCut K c d) :
    K ∩ mixedIntPoints {k : Fin (2 * n) | k.1 < n} ⊆ halfspace c d := by
  rcases hcut with ⟨a, b, ha_supp, hleft, hright⟩
  rintro z ⟨hzK, hzM⟩
  choose mInt hmInt using fun (k : Fin (2 * n)) (hk : k.1 < n) ↦ hzM k hk
  let s : ℤ := ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ k.1 < n),
    if hk : k.1 < n then a k * mInt k hk else 0
  have hdot : intToReal a ⬝ᵥ z = (s : ℝ) := by
    simp only [dotProduct, s, Int.cast_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * n) ↦ k.1 < n)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ ¬ k.1 < n),
        intToReal a k * z k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hge : n ≤ k.1 := not_lt.mp (Finset.mem_filter.mp hk).2
      simp [ha_supp k hge]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k.1 < n := (Finset.mem_filter.mp hk).2
    simp [hlt, ← hmInt k hlt]
  rcases le_or_gt s b with hle | hgt
  · exact hleft ⟨hzK, by rw [mem_halfspace_iff, hdot]; exact_mod_cast hle⟩
  · refine hright ⟨hzK, ?_⟩
    rw [mem_halfspace_iff, intToReal_neg, neg_dotProduct, hdot]
    have hneg : ((-s : ℤ) : ℝ) ≤ ((-b - 1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : -s ≤ -b - 1)
    exact le_trans (by push_cast; rfl) hneg

/-- For every coordinate $i \in [n]$, the inequality $-y_i \le -1/2$ (i.e. $y_i \ge 1/2$) is a
valid mixed-integer split cut for `extSatPolytope n` derived from $x_i \le 0$ vs $x_i \ge 1$. -/
theorem isMixedSplitCut_extSatPolytope_sndCoord (n : ℕ) (i : Fin n) :
    IsMixedSplitCut (extSatPolytope n) (Pi.single (sndCoord i) (-1)) (-1 / 2) := by
  refine ⟨Pi.single (fstCoord i) 1, 0, fun k hk ↦ ?_, ?_, ?_⟩
  · have hne : k ≠ fstCoord i := by
      intro hEq
      have : k.1 = i.1 := congrArg Fin.val hEq
      omega
    exact Pi.single_eq_of_ne hne 1
  · rintro z ⟨hzQ, hzH⟩
    rw [mem_halfspace_iff, single_dotProduct, neg_one_mul]
    have hxi : z (fstCoord i) ≤ 0 := by
      simpa [mem_halfspace_iff, intToReal_def, Pi.single_apply, dotProduct, fstCoord] using hzH
    linarith [(mem_extSatPolytope_iff.mp hzQ).2.2 i |>.2]
  · rintro z ⟨hzQ, hzH⟩
    rw [mem_halfspace_iff, single_dotProduct, neg_one_mul]
    have hxi : -z (fstCoord i) ≤ -1 := by
      simpa [mem_halfspace_iff, intToReal_def, Pi.single_apply, dotProduct, fstCoord] using hzH
    linarith [(mem_extSatPolytope_iff.mp hzQ).2.2 i |>.1]

/-- Intersecting `extSatPolytope n` with the $n$ valid mixed-integer split cuts $y_i \ge 1/2$
yields the empty set in a single split-cut round. -/
theorem extSatPolytope_inter_splitCuts_eq_empty (n : ℕ) :
    extSatPolytope n ∩
      (⋂ i : Fin n, halfspace (Pi.single (sndCoord i) (-1)) (-1 / 2)) = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_iInter, mem_halfspace_iff, single_dotProduct,
    neg_one_mul, Set.mem_empty_iff_false, iff_false, not_and]
  intro hzQ hcuts
  have hy_ge : ∀ i : Fin n, (1 / 2 : ℝ) ≤ z (sndCoord i) := fun i ↦ by linarith [hcuts i]
  have hsum_ge : (n : ℝ) / 2 ≤ ∑ i : Fin n, z (sndCoord i) := by
    calc (n : ℝ) / 2
        = ∑ _i : Fin n, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      _ ≤ ∑ i : Fin n, z (sndCoord i) := Finset.sum_le_sum fun i _ ↦ hy_ge i
  linarith [(mem_extSatPolytope_iff.mp hzQ).2.1]

end SplitCutRefutation

/-! ### Non-vacuity benchmark instances on `Fin 2` -/

section BenchmarkWitnesses

/-- Non-vacuity witness at $n = 2$: `satPolytope 2` equals the singleton $\{(1/2, 1/2)\}$ and
admits a 3-node branching proof attaining the lower bound $2^2 / 2 = 2 \le 2$ on leaves. -/
theorem satPolytope_two_eq_singleton :
    satPolytope 2 = {fun _ : Fin 2 ↦ (1 / 2 : ℝ)} := by
  ext x
  rw [Set.mem_singleton_iff, mem_satPolytope_iff_l1]
  constructor
  · rintro ⟨_, hl1⟩
    rw [Fin.sum_univ_two] at hl1
    norm_num at hl1
    have h0 : |x 0 - 1 / 2| = 0 :=
      le_antisymm (by linarith [abs_nonneg (x 1 - 1 / 2)]) (abs_nonneg _)
    have h1 : |x 1 - 1 / 2| = 0 :=
      le_antisymm (by linarith [abs_nonneg (x 0 - 1 / 2)]) (abs_nonneg _)
    ext i
    fin_cases i <;> dsimp
    · linarith [abs_eq_zero.mp h0]
    · linarith [abs_eq_zero.mp h1]
  · rintro rfl
    exact mem_satPolytope_iff_l1.mp (halfVec_mem_satPolytope le_rfl)

/-- Concrete 3-node branching proof for `satPolytope 2` (with 2 leaves, matching $2^2 / 2 = 2$). -/
theorem isProofFor_unitHalfBoxBranchingTree_satPolytope_two :
    unitHalfBoxBranchingTree.IsProofFor (satPolytope 2) ∧
      unitHalfBoxBranchingTree.numLeaves = 2 := by
  refine ⟨isProofFor_unitHalfBoxBranchingTree.mono ?_, by rfl⟩
  rw [satPolytope_two_eq_singleton, Set.singleton_subset_iff]
  intro i
  constructor <;> norm_num

end BenchmarkWitnesses

end Papers.arxiv_2006_04124
