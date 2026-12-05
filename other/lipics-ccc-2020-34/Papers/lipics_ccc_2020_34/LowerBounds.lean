module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", lipics-ccc-2020-34, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2020.34. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2020_34.Defs
import Papers.lipics_ccc_2020_34.DiophantineFarkas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Exponential Lower Bounds for Branching Proofs

Formalization of Section 1.4 from Daniel Dadush and Samarth Tiwari, "On the Complexity of
Branching Proofs" (LIPIcs CCC 2020):

- Basic properties and integer-criticality of the SAT polytope `pPolytope n`, together with the
  Case-1 boundary behavior at `n = 1` (`pPolytope 1 = ∅`).
- `pPolytope_branchingProof_lower_bound`: Theorem 5 (sharp repaired for `2 ≤ n`), showing any
  branching proof of `pPolytope n` has `2 ^ n ≤ n * T.leafCount` and
  `(2 : ℝ) ^ n / n ≤ T.nodeCount`.
- `qPolytope_image_fst`, `qPolytope_mixedIntFree`, `qPolytope_mixedBranchingProof_lower_bound`:
  Corollary 6, lifting the exponential lower bound to the compact `O(n)`-constraint extended
  formulation `qPolytope n`.
- `qPolytope_isSplitCut`, `qPolytope_inter_splitCuts_empty`: the split-cut remark showing `n`
  elementary split cuts `yᵢ ≥ 1/2` suffice to refute `qPolytope n`.
-/

namespace Papers.lipics_ccc_2020_34

open Optimization Matrix

public section

private theorem card_add_card_sdiff_univ {n : ℕ} (S : Finset (Fin n)) :
    S.card + (Finset.univ \ S).card = n := by
  have hdisj : Disjoint (Finset.univ \ S) S := disjoint_sdiff_self_left
  have hunion : (Finset.univ \ S) ∪ S = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ S)
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem castAdd_ne_natAdd (n : ℕ) (j i : Fin n) :
    Fin.castAdd n j ≠ Fin.natAdd n i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem neg_single_dotProduct {m : ℕ} (k : Fin m) (z : Fin m → ℝ) :
    (-Pi.single k (1 : ℝ)) ⬝ᵥ z = -z k := by
  rw [neg_dotProduct, dotProduct, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-! ### Basic Properties and Integer-Criticality of `Pₙ` -/

/-- The SAT polytope `pPolytope n` contains no integer points. -/
theorem pPolytope_intFree (n : ℕ) : pPolytope n ∩ intPoints (Fin n) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, mem_pPolytope_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hbox, hclauses⟩ hint
  rw [mem_intPoints_iff] at hint
  have h01 : ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
    intro i
    obtain ⟨z, hz⟩ := hint i
    obtain ⟨h0, h1⟩ := hbox i
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hz.symm ▸ h0
    have hz1 : z ≤ (1 : ℤ) := by exact_mod_cast hz.symm ▸ h1
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
    · left; exact hz.symm.trans (by norm_num)
    · right; exact hz.symm.trans (by norm_num)
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 0
  have hsum1 : ∑ i ∈ S, x i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hsum2 : ∑ i ∈ Finset.univ \ S, (1 - x i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : x i ≠ 0 := fun h0 ↦ (Finset.mem_sdiff.mp hi).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
    rcases h01 i with h0 | h1
    · exact absurd h0 hne
    · rw [h1, sub_self]
  linarith [hclauses S]

/-- For `2 ≤ n`, `pPolytope n` is nonempty, witnessed by `(1/2, …, 1/2)`. -/
theorem pPolytope_nonempty {n : ℕ} (hn : 2 ≤ n) : (pPolytope n).Nonempty := by
  refine ⟨fun _ ↦ 1 / 2, ?_⟩
  rw [mem_pPolytope_iff]
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun S ↦ ?_⟩
  have hS : ∑ _i ∈ S, (1 / 2 : ℝ) = (S.card : ℝ) * (1 / 2) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hSc : ∑ _i ∈ Finset.univ \ S, (1 - (1 / 2 : ℝ)) =
      ((Finset.univ \ S).card : ℝ) * (1 / 2) := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, Finset.sum_const, nsmul_eq_mul]
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcard_r : (S.card : ℝ) + ((Finset.univ \ S).card : ℝ) = (n : ℝ) := by
    exact_mod_cast card_add_card_sdiff_univ S
  rw [hS, hSc]
  linarith

/-- Integer criticality of `pPolytope n`: for every `S : Finset (Fin n)`, the `{0, 1}`-indicator
of `Sᶜ` lies in `[0, 1]ⁿ ∩ ℤⁿ`, violates the `S`-clause, and satisfies every `S' ≠ S` clause. -/
theorem pPolytope_integer_critical {n : ℕ} (S : Finset (Fin n)) :
    let x : Fin n → ℝ := fun i ↦ if i ∈ S then 0 else 1
    (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
      x ∈ intPoints (Fin n) ∧
      (∑ i ∈ S, x i) + (∑ i ∈ Finset.univ \ S, (1 - x i)) = 0 ∧
      ∀ S' : Finset (Fin n), S' ≠ S →
        1 ≤ (∑ i ∈ S', x i) + (∑ i ∈ Finset.univ \ S', (1 - x i)) := by
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [x]
    split_ifs <;> norm_num
  · rw [mem_intPoints_iff]
    intro i
    dsimp only [x]
    split_ifs
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · have h1 : ∑ i ∈ S, x i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [x, hi]
    have h2 : ∑ i ∈ Finset.univ \ S, (1 - x i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp [x, hnot]
    rw [h1, h2, add_zero]
  · intro S' hne
    have hnonneg1 : ∀ i : Fin n, 0 ≤ x i := fun i ↦ by dsimp only [x]; split_ifs <;> norm_num
    have hnonneg2 : ∀ i : Fin n, 0 ≤ 1 - x i := fun i ↦ by dsimp only [x]; split_ifs <;> norm_num
    have hex : (∃ i ∈ S', i ∉ S) ∨ (∃ i ∈ S, i ∉ S') := by
      by_contra hno
      push Not at hno
      exact hne (Finset.Subset.antisymm (fun i hi ↦ hno.1 i hi) (fun i hi ↦ hno.2 i hi))
    rcases hex with ⟨i₀, hi₀S', hi₀S⟩ | ⟨i₀, hi₀S, hi₀S'⟩
    · have hle : x i₀ ≤ ∑ i ∈ S', x i :=
        Finset.single_le_sum (fun i _ ↦ hnonneg1 i) hi₀S'
      have hval : x i₀ = 1 := by simp [x, hi₀S]
      have hsum2 : 0 ≤ ∑ i ∈ Finset.univ \ S', (1 - x i) :=
        Finset.sum_nonneg fun i _ ↦ hnonneg2 i
      linarith
    · have hi₀_diff : i₀ ∈ Finset.univ \ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀S'⟩
      have hle : 1 - x i₀ ≤ ∑ i ∈ Finset.univ \ S', (1 - x i) :=
        Finset.single_le_sum (fun i _ ↦ hnonneg2 i) hi₀_diff
      have hval : 1 - x i₀ = 1 := by simp [x, hi₀S]
      have hsum1 : 0 ≤ ∑ i ∈ S', x i := Finset.sum_nonneg fun i _ ↦ hnonneg1 i
      linarith

/-- At `n = 1`, `pPolytope 1` is already empty because the `∅` and `{0}` clauses conflict. -/
theorem pPolytope_one_empty : pPolytope 1 = ∅ := by
  ext x
  simp only [mem_pPolytope_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hclauses
  have h0 := hclauses ∅
  have h1 := hclauses {0}
  simp only [Finset.sum_empty, zero_add, Finset.sdiff_empty, Fin.sum_univ_one] at h0
  have hsdiff : (Finset.univ : Finset (Fin 1)) \ {0} = ∅ := by
    ext i; fin_cases i; simp
  rw [hsdiff, Finset.sum_empty, add_zero, Finset.sum_singleton] at h1
  linarith

/-- Case-1 boundary counterexample at `n = 1`: the single-leaf tree is a valid branching proof
for `pPolytope 1` with `nodeCount = 1 < 2 ^ 1 / 1`. -/
theorem pPolytope_one_counterexample :
    IsBranchingProof (SplitBranchTree.leaf : SplitBranchTree (Fin 1)) (pPolytope 1) ∧
      1 * (SplitBranchTree.leaf : SplitBranchTree (Fin 1)).leafCount < 2 ^ 1 ∧
      ((SplitBranchTree.leaf : SplitBranchTree (Fin 1)).nodeCount : ℝ) <
        (2 : ℝ) ^ 1 / (1 : ℝ) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [isBranchingProof_iff]
  intro Q hQ
  simp only [SplitBranchTree.leafRegions_leaf, List.mem_singleton] at hQ
  exact hQ ▸ pPolytope_one_empty

/-- Non-vacuity membership witness at `n = 2`: `(1/2, 1/2) ∈ pPolytope 2`. -/
theorem pPolytope_two_nonempty_witness : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈ pPolytope 2 := by
  rw [mem_pPolytope_iff]
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun S ↦ ?_⟩
  have hS : ∑ _i ∈ S, (1 / 2 : ℝ) = (S.card : ℝ) * (1 / 2) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hSc : ∑ _i ∈ Finset.univ \ S, (1 - (1 / 2 : ℝ)) =
      ((Finset.univ \ S).card : ℝ) * (1 / 2) := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, Finset.sum_const, nsmul_eq_mul]
  have hcard_r : (S.card : ℝ) + ((Finset.univ \ S).card : ℝ) = 2 := by
    exact_mod_cast card_add_card_sdiff_univ S
  rw [hS, hSc]
  linarith

/-- Non-vacuity branching-proof witness at `n = 2`: branching on both coordinates yields a
4-leaf branching proof of `pPolytope 2`. -/
theorem pPolytope_two_branchingProof_witness :
    let T : SplitBranchTree (Fin 2) :=
      .branch ![1, 0] 0
        (.branch ![0, 1] 0 .leaf .leaf)
        (.branch ![0, 1] 0 .leaf .leaf)
    IsBranchingProof T (pPolytope 2) ∧ T.leafCount = 4 := by
  intro T
  refine ⟨?_, rfl⟩
  rw [isBranchingProof_iff]
  intro Q hQ
  simp only [T, SplitBranchTree.leafRegions_branch, SplitBranchTree.leafRegions_leaf,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hQ
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rcases hQ with rfl | rfl | rfl | rfl
  · simp only [mem_splitLeft_iff, mem_pPolytope_iff, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one,
      Int.cast_zero, one_mul, zero_mul, add_zero, zero_add]
    rintro ⟨⟨⟨hbox, hclauses⟩, h0⟩, h1⟩
    have hc := hclauses {0, 1}
    have hsdiff : (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅ := by
      ext i; fin_cases i <;> simp
    rw [hsdiff, Finset.sum_empty, add_zero, Finset.sum_pair (by decide)] at hc
    linarith [(hbox 0).1, (hbox 1).1]
  · simp only [mem_splitLeft_iff, mem_splitRight_iff, mem_pPolytope_iff, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add]
    rintro ⟨⟨⟨hbox, hclauses⟩, h0⟩, h1⟩
    have hc := hclauses {0}
    have hsdiff : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by
      ext i; fin_cases i <;> simp
    rw [hsdiff, Finset.sum_singleton, Finset.sum_singleton] at hc
    linarith [(hbox 0).1, (hbox 1).2]
  · simp only [mem_splitLeft_iff, mem_splitRight_iff, mem_pPolytope_iff, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add]
    rintro ⟨⟨⟨hbox, hclauses⟩, h0⟩, h1⟩
    have hc := hclauses {1}
    have hsdiff : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by
      ext i; fin_cases i <;> simp
    rw [hsdiff, Finset.sum_singleton, Finset.sum_singleton] at hc
    linarith [(hbox 0).2, (hbox 1).1]
  · simp only [mem_splitRight_iff, mem_pPolytope_iff, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one,
      Int.cast_zero, one_mul, zero_mul, add_zero, zero_add]
    rintro ⟨⟨⟨hbox, hclauses⟩, h0⟩, h1⟩
    have hc := hclauses ∅
    rw [Finset.sum_empty, zero_add, Finset.sdiff_empty, Fin.sum_univ_two] at hc
    linarith [(hbox 0).2, (hbox 1).2]

/-! ### Exponential Lower Bound for `Pₙ` (2 ≤ n) -/

private def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

private theorem mem_unitCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitCube n ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 := by
  simp only [unitCube, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]

private theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem convex_unitCube (n : ℕ) : Convex ℝ (unitCube n) :=
  convex_pi fun _ _ ↦ convex_Icc 0 1

private def halfspaceOfList {n : ℕ} (L : List ((Fin n → ℝ) × ℝ)) : Set (Fin n → ℝ) :=
  {x | ∀ p ∈ L, p.1 ⬝ᵥ x ≤ p.2}

private theorem halfspaceOfList_nil (n : ℕ) :
    halfspaceOfList ([] : List ((Fin n → ℝ) × ℝ)) = Set.univ := by
  ext x; simp [halfspaceOfList]

private theorem splitLeft_inter_halfspaceOfList {n : ℕ} (P₀ : Set (Fin n → ℝ))
    (L : List ((Fin n → ℝ) × ℝ)) (π : Fin n → ℤ) (π₀ : ℤ) :
    splitLeft (P₀ ∩ halfspaceOfList L) π π₀ =
      P₀ ∩ halfspaceOfList (((fun i ↦ (π i : ℝ)), (π₀ : ℝ)) :: L) := by
  ext x
  simp only [mem_splitLeft_iff, Set.mem_inter_iff, halfspaceOfList, Set.mem_ofPred_eq,
    List.mem_cons, forall_eq_or_imp]
  tauto

private theorem splitRight_inter_halfspaceOfList {n : ℕ} (P₀ : Set (Fin n → ℝ))
    (L : List ((Fin n → ℝ) × ℝ)) (π : Fin n → ℤ) (π₀ : ℤ) :
    splitRight (P₀ ∩ halfspaceOfList L) π π₀ =
      P₀ ∩ halfspaceOfList ((-(fun i ↦ (π i : ℝ)), -(π₀ + 1 : ℝ)) :: L) := by
  ext x
  simp only [mem_splitRight_iff, Set.mem_inter_iff, halfspaceOfList, Set.mem_ofPred_eq,
    List.mem_cons, forall_eq_or_imp, neg_dotProduct, neg_le_neg_iff]
  tauto

private def leafHalfspaces {n : ℕ} :
    SplitBranchTree (Fin n) → List ((Fin n → ℝ) × ℝ) → List (List ((Fin n → ℝ) × ℝ))
  | .leaf, L => [L]
  | .branch π π₀ left right, L =>
    leafHalfspaces left (((fun i ↦ (π i : ℝ)), (π₀ : ℝ)) :: L) ++
      leafHalfspaces right ((-(fun i ↦ (π i : ℝ)), -(π₀ + 1 : ℝ)) :: L)

private theorem length_leafHalfspaces {n : ℕ} :
    ∀ (T : SplitBranchTree (Fin n)) (L : List ((Fin n → ℝ) × ℝ)),
      (leafHalfspaces T L).length = T.leafCount
  | .leaf, _ => rfl
  | .branch _ _ left right, L => by
    simp [leafHalfspaces, length_leafHalfspaces left, length_leafHalfspaces right]

private theorem leafRegions_inter_halfspaceOfList {n : ℕ} :
    ∀ (T : SplitBranchTree (Fin n)) (P₀ : Set (Fin n → ℝ)) (L : List ((Fin n → ℝ) × ℝ)),
      T.leafRegions (P₀ ∩ halfspaceOfList L) =
        (leafHalfspaces T L).map fun L' ↦ P₀ ∩ halfspaceOfList L'
  | .leaf, P₀, L => by simp [leafHalfspaces]
  | .branch π π₀ left right, P₀, L => by
    simp only [SplitBranchTree.leafRegions_branch, leafHalfspaces, List.map_append,
      splitLeft_inter_halfspaceOfList, splitRight_inter_halfspaceOfList,
      leafRegions_inter_halfspaceOfList left P₀, leafRegions_inter_halfspaceOfList right P₀]

private theorem pPolytope_clause_iff {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) :
    1 ≤ (∑ i ∈ S, x i) + (∑ i ∈ Finset.univ \ S, (1 - x i)) ↔
      (fun i : Fin n ↦ if i ∈ S then (-1 : ℝ) else 1) ⬝ᵥ x ≤
        ((Finset.univ \ S).card : ℝ) - 1 := by
  have h1 : (fun i : Fin n ↦ if i ∈ S then (-1 : ℝ) else 1) ⬝ᵥ x =
      -(∑ i ∈ S, x i) + ∑ i ∈ Finset.univ \ S, x i := by
    rw [dotProduct, ← Finset.sum_sdiff (Finset.subset_univ S)]
    have hA : ∑ i ∈ Finset.univ \ S, (if i ∈ S then (-1 : ℝ) else 1) * x i =
        ∑ i ∈ Finset.univ \ S, x i :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [(Finset.mem_sdiff.mp hi).2]
    have hB : ∑ i ∈ S, (if i ∈ S then (-1 : ℝ) else 1) * x i = -(∑ i ∈ S, x i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    rw [hA, hB, add_comm]
  have h2 : ∑ i ∈ Finset.univ \ S, (1 - x i) =
      ((Finset.univ \ S).card : ℝ) - ∑ i ∈ Finset.univ \ S, x i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, h2]
  constructor <;> intro h <;> linarith

private theorem exists_active_clauses_of_empty_leaf {n : ℕ} (hn : 2 ≤ n)
    (L : List ((Fin n → ℝ) × ℝ)) (hEmpty : pPolytope n ∩ halfspaceOfList L = ∅) :
    ∃ U : Finset (Finset (Fin n)), U.card ≤ n ∧
      ∀ S : Finset (Fin n),
        (fun i ↦ if i ∈ S then (0 : ℝ) else 1) ∈ halfspaceOfList L → S ∈ U := by
  classical
  let e : Finset (Fin n) ≃ Fin (Fintype.card (Finset (Fin n))) := Fintype.equivFin _
  let m₀ := Fintype.card (Finset (Fin n))
  let k := L.length
  let A : Matrix (Fin (m₀ + k)) (Fin n) ℝ := Matrix.of fun r j ↦
    Fin.addCases
      (fun i ↦ if j ∈ e.symm i then (-1 : ℝ) else 1)
      (fun l ↦ (L[l]).1 j)
      r
  let b : Fin (m₀ + k) → ℝ :=
    Fin.addCases
      (fun i ↦ ((Finset.univ \ e.symm i).card : ℝ) - 1)
      (fun l ↦ (L[l]).2)
  have hA_cast (i : Fin m₀) (x : Fin n → ℝ) :
      (A *ᵥ x) (Fin.castAdd k i) - b (Fin.castAdd k i) =
        (fun j : Fin n ↦ if j ∈ e.symm i then (-1 : ℝ) else 1) ⬝ᵥ x -
          (((Finset.univ \ e.symm i).card : ℝ) - 1) := by
    simp [A, b, mulVec, dotProduct]
  have hA_nat (l : Fin k) (x : Fin n → ℝ) :
      (A *ᵥ x) (Fin.natAdd m₀ l) - b (Fin.natAdd m₀ l) = (L[l]).1 ⬝ᵥ x - (L[l]).2 := by
    simp [A, b, mulVec, dotProduct]
  have hK_eq : unitCube n ∩ A.halfspacePolyhedron b = pPolytope n ∩ halfspaceOfList L := by
    ext x
    simp only [Set.mem_inter_iff, mem_unitCube_iff, Matrix.mem_halfspacePolyhedron_iff,
      Pi.le_def, mem_pPolytope_iff, halfspaceOfList, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hbox, hAb⟩
      refine ⟨⟨hbox, fun S ↦ ?_⟩, fun p hp ↦ ?_⟩
      · have hle : (A *ᵥ x) (Fin.castAdd k (e S)) ≤ b (Fin.castAdd k (e S)) :=
          hAb (Fin.castAdd k (e S))
        have hsub := hA_cast (e S) x
        rw [e.symm_apply_apply] at hsub
        exact (pPolytope_clause_iff S x).mpr (by linarith)
      · obtain ⟨l, hl_lt, rfl⟩ := List.mem_iff_getElem.mp hp
        have hle : (A *ᵥ x) (Fin.natAdd m₀ ⟨l, hl_lt⟩) ≤ b (Fin.natAdd m₀ ⟨l, hl_lt⟩) :=
          hAb (Fin.natAdd m₀ ⟨l, hl_lt⟩)
        have hsub : (A *ᵥ x) (Fin.natAdd m₀ ⟨l, hl_lt⟩) - b (Fin.natAdd m₀ ⟨l, hl_lt⟩) =
            (L[l]).1 ⬝ᵥ x - (L[l]).2 := hA_nat ⟨l, hl_lt⟩ x
        linarith
    · rintro ⟨⟨hbox, hclauses⟩, hL⟩
      refine ⟨hbox, fun r ↦ ?_⟩
      refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) r
      · have hle := (pPolytope_clause_iff (e.symm i) x).mp (hclauses (e.symm i))
        have hsub := hA_cast i x
        linarith
      · have hle := hL (L[l]) (List.getElem_mem _)
        have hsub := hA_nat l x
        linarith
  have hInterEmpty : unitCube n ∩ A.halfspacePolyhedron b = ∅ := hK_eq.trans hEmpty
  obtain ⟨lam, hcert, hcard⟩ :=
    exists_sparse_genFarkasCert (isCompact_unitCube n) (convex_unitCube n) A b hInterEmpty
  rw [isGenFarkasCert_iff] at hcert
  obtain ⟨hlam_nn, δ, hδ_pos, hδ⟩ := hcert
  have hbranch_ne : ∃ l : Fin k, lam (Fin.natAdd m₀ l) ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨x₀, hx₀⟩ := pPolytope_nonempty hn
    have hx₀_box : x₀ ∈ unitCube n := mem_unitCube_iff.mpr ((mem_pPolytope_iff.mp hx₀).1)
    have hx₀_clauses := (mem_pPolytope_iff.mp hx₀).2
    have hsum_le : ∑ r : Fin (m₀ + k), lam r * ((A *ᵥ x₀) r - b r) ≤ 0 := by
      rw [Fin.sum_univ_add]
      have hsum1 : ∑ i : Fin m₀,
          lam (Fin.castAdd k i) * ((A *ᵥ x₀) (Fin.castAdd k i) - b (Fin.castAdd k i)) ≤ 0 := by
        refine Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nn _) ?_
        rw [hA_cast]
        exact sub_nonpos.mpr ((pPolytope_clause_iff (e.symm i) x₀).mp (hx₀_clauses (e.symm i)))
      have hsum2 : ∑ l : Fin k,
          lam (Fin.natAdd m₀ l) * ((A *ᵥ x₀) (Fin.natAdd m₀ l) - b (Fin.natAdd m₀ l)) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [hno l, zero_mul]
      linarith
    linarith [hδ x₀ hx₀_box]
  obtain ⟨l₀, hl₀⟩ := hbranch_ne
  let U : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ lam (Fin.castAdd k (e S)) ≠ 0
  refine ⟨U, ?_, ?_⟩
  · let supp := Finset.univ.filter fun r : Fin (m₀ + k) ↦ lam r ≠ 0
    have hsupp_le : supp.card ≤ n + 1 := hcard
    have hl₀_mem : Fin.natAdd m₀ l₀ ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀⟩
    have hmap : U.image (fun S ↦ Fin.castAdd k (e S)) ⊆ supp.erase (Fin.natAdd m₀ l₀) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨S, hSU, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      · exact (Finset.mem_filter.mp hSU).2
    have hinj : Function.Injective (fun S : Finset (Fin n) ↦ Fin.castAdd k (e S)) :=
      (Fin.castAdd_injective m₀ k).comp e.injective
    have hU_le : U.card ≤ (supp.erase (Fin.natAdd m₀ l₀)).card := by
      rw [← Finset.card_image_of_injective U hinj]
      exact Finset.card_le_card hmap
    rw [Finset.card_erase_of_mem hl₀_mem] at hU_le
    omega
  · intro S hxL
    by_contra hS_not
    have hlamS : lam (Fin.castAdd k (e S)) = 0 := by
      by_contra hne
      exact hS_not (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)
    let xS : Fin n → ℝ := fun i ↦ if i ∈ S then 0 else 1
    have hcrit := pPolytope_integer_critical S
    have hxS_box : xS ∈ unitCube n := mem_unitCube_iff.mpr hcrit.1
    have hclauses_S' := hcrit.2.2.2
    have hsum_le : ∑ r : Fin (m₀ + k), lam r * ((A *ᵥ xS) r - b r) ≤ 0 := by
      rw [Fin.sum_univ_add]
      have hsum1 : ∑ i : Fin m₀,
          lam (Fin.castAdd k i) * ((A *ᵥ xS) (Fin.castAdd k i) - b (Fin.castAdd k i)) ≤ 0 := by
        refine Finset.sum_nonpos fun i _ ↦ ?_
        by_cases hi : i = e S
        · rw [hi, hlamS, zero_mul]
        · have hneS : e.symm i ≠ S := fun h ↦ hi (e.symm_apply_eq.mp h)
          refine mul_nonpos_of_nonneg_of_nonpos (hlam_nn _) ?_
          rw [hA_cast]
          exact sub_nonpos.mpr ((pPolytope_clause_iff (e.symm i) xS).mp (hclauses_S' _ hneS))
      have hsum2 : ∑ l : Fin k,
          lam (Fin.natAdd m₀ l) * ((A *ᵥ xS) (Fin.natAdd m₀ l) - b (Fin.natAdd m₀ l)) ≤ 0 := by
        refine Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nn _) ?_
        rw [hA_nat]
        exact sub_nonpos.mpr (hxL (L[l]) (List.getElem_mem _))
      linarith
    linarith [hδ xS hxS_box]

/-- **Theorem 5** (sharp repaired for `2 ≤ n`): any branching proof `T` of integer infeasibility
for `pPolytope n` satisfies `2 ^ n ≤ n * T.leafCount` and `(2 : ℝ) ^ n / n ≤ T.nodeCount`. -/
theorem pPolytope_branchingProof_lower_bound {n : ℕ} (hn : 2 ≤ n)
    (T : SplitBranchTree (Fin n)) (hT : IsBranchingProof T (pPolytope n)) :
    2 ^ n ≤ n * T.leafCount ∧ (2 : ℝ) ^ n / (n : ℝ) ≤ (T.nodeCount : ℝ) := by
  classical
  have hT_map : T.leafRegions (pPolytope n) =
      (leafHalfspaces T []).map fun L ↦ pPolytope n ∩ halfspaceOfList L := by
    simpa only [halfspaceOfList_nil, Set.inter_univ] using
      leafRegions_inter_halfspaceOfList T (pPolytope n) []
  have hCube_map : T.leafRegions (unitCube n) =
      (leafHalfspaces T []).map fun L ↦ unitCube n ∩ halfspaceOfList L := by
    simpa only [halfspaceOfList_nil, Set.inter_univ] using
      leafRegions_inter_halfspaceOfList T (unitCube n) []
  have hex_U : ∀ idx : Fin (leafHalfspaces T []).length,
      ∃ U : Finset (Finset (Fin n)), U.card ≤ n ∧
        ∀ S : Finset (Fin n),
          (fun i ↦ if i ∈ S then (0 : ℝ) else 1) ∈ halfspaceOfList ((leafHalfspaces T [])[idx]) →
          S ∈ U := by
    intro idx
    have hmem : pPolytope n ∩ halfspaceOfList ((leafHalfspaces T [])[idx]) ∈
        T.leafRegions (pPolytope n) := by
      rw [hT_map]
      exact List.mem_map_of_mem (List.getElem_mem _)
    exact exists_active_clauses_of_empty_leaf hn _ (isBranchingProof_iff.mp hT _ hmem)
  choose f hf_card hf_mem using hex_U
  have hcover : (Finset.univ : Finset (Finset (Fin n))) ⊆ Finset.univ.biUnion f := by
    intro S _
    let xS : Fin n → ℝ := fun i ↦ if i ∈ S then 0 else 1
    have hcrit := pPolytope_integer_critical S
    have hxS_mem : xS ∈ unitCube n ∩ mixedIntPoints Set.univ :=
      ⟨mem_unitCube_iff.mpr hcrit.1, by rw [mixedIntPoints_univ]; exact hcrit.2.1⟩
    have hxS_union := SplitBranchTree.inter_mixedIntPoints_subset_iUnion_leafRegions
      (SplitBranchTree.branchingSupportedOn_univ T) (unitCube n) hxS_mem
    simp only [Set.mem_iUnion, exists_prop] at hxS_union
    obtain ⟨Q, hQ_mem, hxS_Q⟩ := hxS_union
    rw [hCube_map, List.mem_map] at hQ_mem
    obtain ⟨L, hL_mem, rfl⟩ := hQ_mem
    obtain ⟨idx, hidx_lt, hidx⟩ := List.mem_iff_getElem.mp hL_mem
    refine Finset.mem_biUnion.mpr ⟨⟨idx, hidx_lt⟩, Finset.mem_univ _, ?_⟩
    exact hf_mem ⟨idx, hidx_lt⟩ S (by simpa [hidx] using hxS_Q.2)
  have hcard_le : 2 ^ n ≤ n * T.leafCount := by
    calc 2 ^ n = (Finset.univ : Finset (Finset (Fin n))).card := by simp
      _ ≤ (Finset.univ.biUnion f).card := Finset.card_le_card hcover
      _ ≤ ∑ idx : Fin (leafHalfspaces T []).length, (f idx).card := Finset.card_biUnion_le
      _ ≤ ∑ _idx : Fin (leafHalfspaces T []).length, n :=
          Finset.sum_le_sum fun idx _ ↦ hf_card idx
      _ = (leafHalfspaces T []).length * n := by rw [Finset.sum_const, smul_eq_mul, Finset.card_fin]
      _ = n * T.leafCount := by rw [length_leafHalfspaces, mul_comm]
  refine ⟨hcard_le, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hreal : (2 : ℝ) ^ n ≤ (n : ℝ) * (T.nodeCount : ℝ) := by
    have h1 : 2 ^ n ≤ n * T.nodeCount :=
      hcard_le.trans (Nat.mul_le_mul_left n (SplitBranchTree.leafCount_le_nodeCount T))
    exact_mod_cast h1
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-! ### Corollary 6: Extended Formulation `Qₙ` -/

/-- At `n = 1`, `qPolytope 1` is empty since `y₀ ≤ 1/2 - 1 = -1/2` contradicts `0 ≤ y₀`. -/
theorem qPolytope_one_empty : qPolytope 1 = ∅ := by
  ext z
  simp only [mem_qPolytope_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hbox hsum _
  have h0 := (hbox (Fin.natAdd 1 0)).1
  simp only [Fin.sum_univ_one] at hsum
  linarith

/-- Case-1 boundary counterexample at `n = 1` for `qPolytope 1`. -/
theorem qPolytope_one_counterexample :
    IsMixedBranchingProof (SplitBranchTree.leaf : SplitBranchTree (Fin (1 + 1)))
      (qPolytope 1) (Set.range (Fin.castAdd 1)) ∧
      1 * (SplitBranchTree.leaf : SplitBranchTree (Fin (1 + 1))).leafCount < 2 ^ 1 ∧
      ((SplitBranchTree.leaf : SplitBranchTree (Fin (1 + 1))).nodeCount : ℝ) <
        (2 : ℝ) ^ 1 / (1 : ℝ) := by
  rw [isMixedBranchingProof_iff, isBranchingProof_iff]
  refine ⟨⟨SplitBranchTree.branchingSupportedOn_leaf _, ?_⟩, by norm_num, by norm_num⟩
  intro Q hQ
  simp only [SplitBranchTree.leafRegions_leaf, List.mem_singleton] at hQ
  exact hQ ▸ qPolytope_one_empty

/-- The coordinate projection of `qPolytope n` onto the first `n` variables equals `pPolytope n`. -/
theorem qPolytope_image_fst (n : ℕ) :
    (fun z : Fin (n + n) → ℝ ↦ fun i ↦ z (Fin.castAdd n i)) '' qPolytope n = pPolytope n := by
  ext x
  simp only [Set.mem_image, mem_qPolytope_iff, mem_pPolytope_iff]
  constructor
  · rintro ⟨z, ⟨hbox, hsum, hpair⟩, rfl⟩
    refine ⟨fun i ↦ hbox (Fin.castAdd n i), fun S ↦ ?_⟩
    have hS : ∑ i ∈ S, (1 / 2 - z (Fin.natAdd n i)) ≤ ∑ i ∈ S, z (Fin.castAdd n i) :=
      Finset.sum_le_sum fun i _ ↦ by linarith [(hpair i).2]
    have hSc : ∑ i ∈ Finset.univ \ S, (1 / 2 - z (Fin.natAdd n i)) ≤
        ∑ i ∈ Finset.univ \ S, (1 - z (Fin.castAdd n i)) :=
      Finset.sum_le_sum fun i _ ↦ by linarith [(hpair i).1]
    have htot :
        (∑ i ∈ S, (1 / 2 - z (Fin.natAdd n i))) +
          (∑ i ∈ Finset.univ \ S, (1 / 2 - z (Fin.natAdd n i))) =
          (n : ℝ) / 2 - ∑ i : Fin n, z (Fin.natAdd n i) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  · rintro ⟨hbox, hclauses⟩
    let y : Fin n → ℝ := fun i ↦ |x i - 1 / 2|
    let z : Fin (n + n) → ℝ := Fin.addCases x y
    refine ⟨z, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · simp only [z, Fin.addCases_left]
        exact hbox i
      · simp only [z, Fin.addCases_right, y]
        exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hbox i).1], by linarith [(hbox i).2]⟩⟩
    · let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≤ 1 / 2
      have hS : ∑ i ∈ S, z (Fin.natAdd n i) = ∑ i ∈ S, (1 / 2 - x i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hle : x i ≤ 1 / 2 := (Finset.mem_filter.mp hi).2
          simp only [z, Fin.addCases_right, y, abs_of_nonpos (by linarith : x i - 1 / 2 ≤ 0)]
          ring
      have hSc : ∑ i ∈ Finset.univ \ S, z (Fin.natAdd n i) =
          ∑ i ∈ Finset.univ \ S, (1 / 2 - (1 - x i)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hgt : ¬ x i ≤ 1 / 2 := fun h ↦ (Finset.mem_sdiff.mp hi).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          simp only [z, Fin.addCases_right, y, abs_of_pos (by linarith : 0 < x i - 1 / 2)]
          ring
      have hsplit : ∑ i : Fin n, z (Fin.natAdd n i) =
          (n : ℝ) / 2 - ((∑ i ∈ S, x i) + (∑ i ∈ Finset.univ \ S, (1 - x i))) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm, hS, hSc,
          Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
        have hcard_r : (S.card : ℝ) + ((Finset.univ \ S).card : ℝ) = (n : ℝ) := by
          exact_mod_cast card_add_card_sdiff_univ S
        linarith
      linarith [hclauses S]
    · intro i
      simp only [z, Fin.addCases_left, Fin.addCases_right, y]
      exact ⟨le_abs_self _, neg_le_abs _⟩
    · ext i
      simp [z]

/-- `qPolytope n` has no points integral on the first `n` coordinates. -/
theorem qPolytope_mixedIntFree (n : ℕ) :
    qPolytope n ∩ mixedIntPoints (Set.range (Fin.castAdd n)) = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hzQ hzInt
  let x : Fin n → ℝ := fun i ↦ z (Fin.castAdd n i)
  have hxP : x ∈ pPolytope n := by
    rw [← qPolytope_image_fst n]
    exact ⟨z, hzQ, rfl⟩
  have hxInt : x ∈ intPoints (Fin n) := by
    rw [mem_intPoints_iff]
    intro i
    exact mem_mixedIntPoints_iff.mp hzInt (Fin.castAdd n i) ⟨i, rfl⟩
  have hmem : x ∈ pPolytope n ∩ intPoints (Fin n) := ⟨hxP, hxInt⟩
  rw [pPolytope_intFree n] at hmem
  exact hmem

private def projSplitTree {n : ℕ} :
    SplitBranchTree (Fin (n + n)) → SplitBranchTree (Fin n)
  | .leaf => .leaf
  | .branch π π₀ left right =>
    .branch (fun i ↦ π (Fin.castAdd n i)) π₀ (projSplitTree left) (projSplitTree right)

private theorem projSplitTree_leafCount {n : ℕ} :
    ∀ T : SplitBranchTree (Fin (n + n)), (projSplitTree T).leafCount = T.leafCount
  | .leaf => rfl
  | .branch _ _ left right => by
    simp [projSplitTree, projSplitTree_leafCount left, projSplitTree_leafCount right]

private theorem projSplitTree_nodeCount {n : ℕ} :
    ∀ T : SplitBranchTree (Fin (n + n)), (projSplitTree T).nodeCount = T.nodeCount
  | .leaf => rfl
  | .branch _ _ left right => by
    simp [projSplitTree, projSplitTree_nodeCount left, projSplitTree_nodeCount right]

private theorem dotProduct_castAdd_of_isSplitVector {n : ℕ} {π : Fin (n + n) → ℤ}
    (hπ : IsSplitVector (Set.range (Fin.castAdd n)) π) (z : Fin (n + n) → ℝ) :
    (fun k ↦ (π k : ℝ)) ⬝ᵥ z =
      (fun i : Fin n ↦ (π (Fin.castAdd n i) : ℝ)) ⬝ᵥ (fun i ↦ z (Fin.castAdd n i)) := by
  rw [dotProduct, Fin.sum_univ_add, dotProduct]
  have hzero : ∑ i : Fin n, (π (Fin.natAdd n i) : ℝ) * z (Fin.natAdd n i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : Fin.natAdd n i ∉ Set.range (Fin.castAdd n) := by
      rintro ⟨j, hj⟩
      exact castAdd_ne_natAdd n j i hj
    rw [hπ _ hnot, Int.cast_zero, zero_mul]
  rw [hzero, add_zero]

private theorem leafRegions_projSplitTree {n : ℕ} :
    ∀ (T : SplitBranchTree (Fin (n + n))),
      T.BranchingSupportedOn (Set.range (Fin.castAdd n)) →
      ∀ P : Set (Fin (n + n) → ℝ),
        (projSplitTree T).leafRegions
          ((fun z : Fin (n + n) → ℝ ↦ fun i ↦ z (Fin.castAdd n i)) '' P) =
          (T.leafRegions P).map
            (fun Q ↦ (fun z : Fin (n + n) → ℝ ↦ fun i ↦ z (Fin.castAdd n i)) '' Q)
  | .leaf, _, P => by simp [projSplitTree]
  | .branch π π₀ left right, ⟨hπ, hleft, hright⟩, P => by
    let fst : (Fin (n + n) → ℝ) → (Fin n → ℝ) := fun z i ↦ z (Fin.castAdd n i)
    have hL : fst '' splitLeft P π π₀ =
        splitLeft (fst '' P) (fun i ↦ π (Fin.castAdd n i)) π₀ := by
      ext x
      simp only [Set.mem_image, mem_splitLeft_iff]
      constructor
      · rintro ⟨z, ⟨hzP, hle⟩, rfl⟩
        refine ⟨⟨z, hzP, rfl⟩, ?_⟩
        rwa [← dotProduct_castAdd_of_isSplitVector hπ z]
      · rintro ⟨⟨z, hzP, rfl⟩, hle⟩
        refine ⟨z, ⟨hzP, ?_⟩, rfl⟩
        rwa [dotProduct_castAdd_of_isSplitVector hπ z]
    have hR : fst '' splitRight P π π₀ =
        splitRight (fst '' P) (fun i ↦ π (Fin.castAdd n i)) π₀ := by
      ext x
      simp only [Set.mem_image, mem_splitRight_iff]
      constructor
      · rintro ⟨z, ⟨hzP, hge⟩, rfl⟩
        refine ⟨⟨z, hzP, rfl⟩, ?_⟩
        rwa [← dotProduct_castAdd_of_isSplitVector hπ z]
      · rintro ⟨⟨z, hzP, rfl⟩, hge⟩
        refine ⟨z, ⟨hzP, ?_⟩, rfl⟩
        rwa [dotProduct_castAdd_of_isSplitVector hπ z]
    simp only [projSplitTree, SplitBranchTree.leafRegions_branch, List.map_append]
    rw [← leafRegions_projSplitTree left hleft (splitLeft P π π₀),
      ← leafRegions_projSplitTree right hright (splitRight P π π₀), hL, hR]

/-- **Corollary 6** (sharp repaired for `2 ≤ n`): any mixed-integer branching proof `T` of
`qPolytope n` supported on the first `n` variables satisfies `2 ^ n ≤ n * T.leafCount` and
`(2 : ℝ) ^ n / n ≤ T.nodeCount`. -/
theorem qPolytope_mixedBranchingProof_lower_bound {n : ℕ} (hn : 2 ≤ n)
    (T : SplitBranchTree (Fin (n + n)))
    (hT : IsMixedBranchingProof T (qPolytope n) (Set.range (Fin.castAdd n))) :
    2 ^ n ≤ n * T.leafCount ∧ (2 : ℝ) ^ n / (n : ℝ) ≤ (T.nodeCount : ℝ) := by
  rw [isMixedBranchingProof_iff, isBranchingProof_iff] at hT
  have hproj : IsBranchingProof (projSplitTree T) (pPolytope n) := by
    rw [isBranchingProof_iff, ← qPolytope_image_fst n, leafRegions_projSplitTree T hT.1]
    intro Q hQ
    rw [List.mem_map] at hQ
    obtain ⟨Q₀, hQ₀_mem, rfl⟩ := hQ
    rw [hT.2 Q₀ hQ₀_mem, Set.image_empty]
  have hlb := pPolytope_branchingProof_lower_bound hn (projSplitTree T) hproj
  simpa only [projSplitTree_leafCount, projSplitTree_nodeCount] using hlb

/-- Non-vacuity mixed-integer branching-proof witness at `n = 2`: `qPolytope 2` is nonempty
and admits a 4-leaf mixed-integer branching proof supported on the first 2 variables. -/
theorem qPolytope_two_mixedBranchingProof_witness :
    let T : SplitBranchTree (Fin (2 + 2)) :=
      .branch ![1, 0, 0, 0] 0
        (.branch ![0, 1, 0, 0] 0 .leaf .leaf)
        (.branch ![0, 1, 0, 0] 0 .leaf .leaf)
    IsMixedBranchingProof T (qPolytope 2) (Set.range (Fin.castAdd 2)) ∧
      (qPolytope 2).Nonempty ∧ T.leafCount = 4 := by
  intro T
  have hne_Q : (qPolytope 2).Nonempty := by
    have hp := pPolytope_two_nonempty_witness
    rw [← qPolytope_image_fst 2] at hp
    obtain ⟨z, hz, _⟩ := hp
    exact ⟨z, hz⟩
  have hsupp₁ : IsSplitVector (Set.range (Fin.castAdd 2)) ![1, 0, 0, 0] := by
    intro k hk
    fin_cases k
    · exact False.elim (hk ⟨0, rfl⟩)
    · exact False.elim (hk ⟨1, rfl⟩)
    · rfl
    · rfl
  have hsupp₂ : IsSplitVector (Set.range (Fin.castAdd 2)) ![0, 1, 0, 0] := by
    intro k hk
    fin_cases k
    · exact False.elim (hk ⟨0, rfl⟩)
    · exact False.elim (hk ⟨1, rfl⟩)
    · rfl
    · rfl
  have hsupp : T.BranchingSupportedOn (Set.range (Fin.castAdd 2)) := by
    refine ⟨hsupp₁, ⟨hsupp₂, trivial, trivial⟩, ⟨hsupp₂, trivial, trivial⟩⟩
  have hproj_eq : projSplitTree T =
      .branch ![1, 0] 0
        (.branch ![0, 1] 0 .leaf .leaf)
        (.branch ![0, 1] 0 .leaf .leaf) := by
    have hv1 : (fun i : Fin 2 ↦ (![1, 0, 0, 0] : Fin 4 → ℤ) (Fin.castAdd 2 i)) = ![1, 0] := by
      ext i; fin_cases i <;> rfl
    have hv2 : (fun i : Fin 2 ↦ (![0, 1, 0, 0] : Fin 4 → ℤ) (Fin.castAdd 2 i)) = ![0, 1] := by
      ext i; fin_cases i <;> rfl
    simp only [T, projSplitTree, hv1, hv2]
  have hproof : IsBranchingProof T (qPolytope 2) := by
    rw [isBranchingProof_iff]
    intro Q hQ
    have himg_mem :
        (fun z : Fin (2 + 2) → ℝ ↦ fun i ↦ z (Fin.castAdd 2 i)) '' Q ∈
          (projSplitTree T).leafRegions (pPolytope 2) := by
      rw [← qPolytope_image_fst 2, leafRegions_projSplitTree T hsupp]
      exact List.mem_map_of_mem hQ
    rw [hproj_eq] at himg_mem
    have himg_empty :
        (fun z : Fin (2 + 2) → ℝ ↦ fun i ↦ z (Fin.castAdd 2 i)) '' Q = ∅ :=
      (isBranchingProof_iff.mp pPolytope_two_branchingProof_witness.1) _ himg_mem
    exact Set.image_eq_empty.mp himg_empty
  exact ⟨isMixedBranchingProof_iff.mpr ⟨hsupp, hproof⟩, hne_Q, rfl⟩

/-! ### Split-Cut Remark on `Qₙ` -/

/-- For `2 ≤ n` and every `i : Fin n`, the inequality `1 / 2 ≤ yᵢ` is a valid split cut for
`qPolytope n` derived from the elementary split disjunction `xᵢ ≤ 0 ∨ 1 ≤ xᵢ`. -/
theorem qPolytope_isSplitCut {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    IsSplitCut (qPolytope n) (Set.range (Fin.castAdd n))
      (-Pi.single (Fin.natAdd n i) 1) (-1 / 2) := by
  refine ⟨elemSplitVec (Fin.castAdd n i), 0, isSplitVector_elemSplitVec ⟨i, rfl⟩, ?_, ?_, ?_⟩
  · intro z hz
    rw [splitLeft_elemSplitVec] at hz
    have hle : z (Fin.castAdd n i) ≤ 0 := by simpa using hz.2
    have hpair := ((mem_qPolytope_iff.mp hz.1).2.2 i).2
    rw [neg_single_dotProduct]
    linarith
  · intro z hz
    rw [splitRight_elemSplitVec] at hz
    have hge : 1 ≤ z (Fin.castAdd n i) := by simpa using hz.2
    have hpair := ((mem_qPolytope_iff.mp hz.1).2.2 i).1
    rw [neg_single_dotProduct]
    linarith
  · let z₀ : Fin (n + n) → ℝ := Fin.addCases (fun _ ↦ 1 / 2) (fun _ ↦ 0)
    refine ⟨z₀, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_splitOpenSet_iff, cast_elemSplitVec_dotProduct]
      simp only [z₀, Fin.addCases_left, Int.cast_zero, zero_add]
      norm_num
    · rw [mem_qPolytope_iff]
      refine ⟨fun k ↦ ?_, ?_, ?_⟩
      · refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k
        · simp only [z₀, Fin.addCases_left]; norm_num
        · simp only [z₀, Fin.addCases_right]; norm_num
      · have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        simp only [z₀, Fin.addCases_right, Finset.sum_const_zero]
        linarith
      · intro j
        simp only [z₀, Fin.addCases_left, Fin.addCases_right]
        norm_num
    · rw [neg_single_dotProduct]
      simp only [z₀, Fin.addCases_right, neg_zero]
      norm_num

/-- Adding the `n` split cuts `1 / 2 ≤ yᵢ` (`i : Fin n`) renders `qPolytope n` infeasible. -/
theorem qPolytope_inter_splitCuts_empty (n : ℕ) :
    qPolytope n ∩ (⋂ i : Fin n, cutHalfspace (-Pi.single (Fin.natAdd n i) 1) (-1 / 2)) = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, mem_qPolytope_iff, Set.mem_iInter, mem_cutHalfspace_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨_, hsum, _⟩ hcuts
  have hge : ∀ i : Fin n, 1 / 2 ≤ z (Fin.natAdd n i) := fun i ↦ by
    have hi := hcuts i
    rw [neg_single_dotProduct] at hi
    linarith
  have hsum_ge : (n : ℝ) / 2 ≤ ∑ i : Fin n, z (Fin.natAdd n i) := by
    calc (n : ℝ) / 2 = ∑ _i : Fin n, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin n, z (Fin.natAdd n i) := Finset.sum_le_sum fun i _ ↦ hge i
  linarith

end

end Papers.lipics_ccc_2020_34
