module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shaoning Han, Andrés Gómez, and Oleg A. Prokopyev,
   "Fractional 0-1 programming and submodularity", arXiv:2012.07235v1 (2020-12-13),
   https://arxiv.org/abs/2012.07235v1. Original paper copyright (c) 2020 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2012_07235.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Submodularity of a Single Ratio and Its Monotonicity Structure

Complete characterization of submodularity and monotonicity for a single-ratio fractional 0–1
set function `singleRatio a b₀ b` over downward-closed feasible families `ℱ : Set (Finset N)`:

1. **Pairwise certificate for submodularity**: when `0 < b₀`, `∀ i, 0 < b i`, and `IsLowerSet ℱ`,
   `singleRatio a b₀ b` is submodular over `ℱ` if and only if
   `singleRatio a b₀ b (insert i S) + singleRatio a b₀ b (insert j S) ≤ a i / b i + a j / b j`
   for all `S` and distinct `i, j ∉ S` with `insert i (insert j S) ∈ ℱ`
   (`singleRatio_isSubmodularOver_iff`).
2. **Monotonicity implies submodularity**: marginal-ratio characterization of `IsMonotoneOver`
   (`singleRatio_isMonotoneOver_iff`), the implication `IsMonotoneOver → IsSubmodularOver`
   (`singleRatio_isSubmodularOver_of_isMonotoneOver`), max-le-min sufficient conditions
   (`singleRatio_isMonotoneOver_of_max_le_min`, `singleRatio_isSubmodularOver_of_max_le_min`), and
   exact unconstrained `Set.univ` characterizations via the minimum standalone ratio `a i / b i`
   (`singleRatio_isMonotoneOver_univ_iff_forall`, `singleRatio_isMonotoneOver_univ_iff`,
   `singleRatio_isMonotoneOver_and_isSubmodularOver_univ_iff`).
3. **Near-monotonicity of non-monotone submodular ratios**: monotonicity on the subfamily fixing an
   element `n₀` of minimum ratio `a n₀ / b n₀`
   (`singleRatio_isMonotoneOver_mem_of_isSubmodularOver`,
   `singleRatio_isMonotoneOver_mem_of_antitone`), repaired single-element insertion monotonicity
   off `n₀` under joint feasibility `insert j (insert n₀ S) ∈ ℱ`
   (`singleRatio_le_insert_of_notMem_of_isSubmodularOver`), valid and repaired
   partition-monotonicity corollaries on `Set.univ` and `cardFamily`
   (`singleRatio_isMonotoneOver_univ_split`, `singleRatio_isMonotoneOver_cardFamily_mem`,
   `singleRatio_isMonotoneOver_cardFamily_one_notMem`,
   `singleRatio_isMonotoneOver_cardFamily_pred_notMem`,
   `singleRatio_isMonotoneOver_cardFamily_notMem_of_succ`), the concrete three-variable submodular
   non-monotone benchmark (`exampleCounter_submodular_not_monotone`), and explicit `Fin 3`
   counterexamples to the unguarded cardinality-constrained claims
   (`counterexample_prop_nonMonotone_ii`, `counterexample_cor_nearmonotonicity1`).
4. **Failure of submodularity in the homogeneous case (`b₀ = 0`)**: strict violation of diminishing
   marginal returns on any feasible triple with three strictly ordered standalone ratios
   (`singleRatio_not_isSubmodularOver_of_three_ordered`) and non-submodularity whenever some
   feasible set attains at least three distinct values of `a i / b i`
   (`singleRatio_not_isSubmodularOver_of_three_distinct_ratios`).

## Main declarations

* `Papers.arxiv_2012_07235.singleRatio_isSubmodularOver_iff`.
* `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_iff`,
  `Papers.arxiv_2012_07235.singleRatio_isSubmodularOver_of_isMonotoneOver`,
  `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_of_max_le_min`,
  `Papers.arxiv_2012_07235.singleRatio_isSubmodularOver_of_max_le_min`,
  `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_univ_iff_forall`,
  `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_univ_iff`,
  `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_and_isSubmodularOver_univ_iff`.
* `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_mem_of_isSubmodularOver`,
  `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_mem_of_antitone`,
  `Papers.arxiv_2012_07235.singleRatio_le_insert_of_notMem_of_isSubmodularOver`,
  `Papers.arxiv_2012_07235.counterexample_prop_nonMonotone_ii`,
  `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_univ_split`,
  `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_cardFamily_mem`,
  `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_cardFamily_one_notMem`,
  `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_cardFamily_pred_notMem`,
  `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_cardFamily_notMem_of_succ`,
  `Papers.arxiv_2012_07235.counterexample_cor_nearmonotonicity1`,
  `Papers.arxiv_2012_07235.exampleCounter_submodular_not_monotone`.
* `Papers.arxiv_2012_07235.singleRatio_not_isSubmodularOver_of_three_ordered`,
  `Papers.arxiv_2012_07235.singleRatio_not_isSubmodularOver_of_three_distinct_ratios`.

## Source correspondence

* `0-1fractional_programming-FINAL.tex` (`arXiv:2012.07235v1`, `2020-12-13`, Section 3):
  * Section 3.1 (Theorem 1, Eq. (4)):
    `singleRatio_isSubmodularOver_iff`.
  * Section 3.2 (Eq. (6), Proposition 1, Eq. (7), Corollary 1):
    `singleRatio_isMonotoneOver_iff`, `singleRatio_isSubmodularOver_of_isMonotoneOver`,
    `singleRatio_isMonotoneOver_of_max_le_min`, `singleRatio_isSubmodularOver_of_max_le_min`,
    `singleRatio_isMonotoneOver_univ_iff_forall`, `singleRatio_isMonotoneOver_univ_iff`,
    `singleRatio_isMonotoneOver_and_isSubmodularOver_univ_iff`.
  * Section 3.3 (Example 1, Proposition 2, Corollary 2):
    `exampleCounter_submodular_not_monotone`,
    `singleRatio_isMonotoneOver_mem_of_isSubmodularOver`,
    `singleRatio_isMonotoneOver_mem_of_antitone`,
    `singleRatio_le_insert_of_notMem_of_isSubmodularOver`,
    `counterexample_prop_nonMonotone_ii`,
    `singleRatio_isMonotoneOver_univ_split`,
    `singleRatio_isMonotoneOver_cardFamily_mem`,
    `singleRatio_isMonotoneOver_cardFamily_one_notMem`,
    `singleRatio_isMonotoneOver_cardFamily_pred_notMem`,
    `singleRatio_isMonotoneOver_cardFamily_notMem_of_succ`,
    `counterexample_cor_nearmonotonicity1`.
  * Section 3.4 (Proposition 3):
    `singleRatio_not_isSubmodularOver_of_three_ordered`,
    `singleRatio_not_isSubmodularOver_of_three_distinct_ratios`.

## Formalization notes

Two closely related statement discrepancies occur in Section 3.3 of `arXiv:2012.07235v1`
(see also `Papers/arxiv_2012_07235/README.md`):

1. **Proposition 2(ii)**: The printed statement assumes only `insert j S ∈ ℱ` and `insert n S ∈ ℱ`
   for `S ∈ ℱ₂` (`n ∉ S`) and `j ≠ n`, and its proof invokes the pairwise certificate (Eq. (4) in
   Theorem 1) on `(S, j, n)`, which requires the joint feasibility condition
   `insert j (insert n S) ∈ ℱ`. On `Fin 3` with `a = ![10, 1, 1 / 2]`, `b₀ = 1`, `b = ![1, 1, 1]`,
   and `ℱ = cardFamily 2`, all standing and section assumptions hold and `singleRatio a 1 b` is
   submodular over `ℱ`, yet `S = {0}` and `j = 1` satisfy `insert 1 {0} ∈ ℱ` and
   `insert 2 {0} ∈ ℱ` while `singleRatio a 1 b {0, 1} = 11 / 3 < 5 = singleRatio a 1 b {0}`
   (`counterexample_prop_nonMonotone_ii`). Adding `insert j (insert n₀ S) ∈ ℱ` restores the claim
   (`singleRatio_le_insert_of_notMem_of_isSubmodularOver`).
2. **Corollary 2 (`ℱ₂` under cardinality constraints `p ≥ 2`)**: Monotonicity over
   `ℱ₁ = {S ∈ ℱ | n ∈ S}` holds for both `Set.univ` and `cardFamily p`, and monotonicity over
   `ℱ₂ = {S ∈ ℱ | n ∉ S}` holds for `Set.univ` (`singleRatio_isMonotoneOver_univ_split`) and for
   `cardFamily 1` (`singleRatio_isMonotoneOver_cardFamily_one_notMem`). However, for `p = 2` on
   `Fin 3` (`p ∈ {1, …, n - 1}`), the same instance satisfies `IsSubmodularOver` on `cardFamily 2`
   while failing `IsMonotoneOver` on `{S ∈ cardFamily 2 | (2 : Fin 3) ∉ S}`
   (`counterexample_cor_nearmonotonicity1`). Monotonicity on the `n₀`-avoiding slice holds either
   on `{S ∈ cardFamily (p - 1) | n₀ ∉ S}` (`singleRatio_isMonotoneOver_cardFamily_pred_notMem`) or
   under submodularity over `cardFamily (p + 1)`
   (`singleRatio_isMonotoneOver_cardFamily_notMem_of_succ`).
-/

public section

namespace Papers.arxiv_2012_07235

/-! ### Section 3.1: Necessary and sufficient condition for submodularity -/

section IffCert
variable {N : Type*} [DecidableEq N]

/-- Necessary and sufficient pairwise certificate for submodularity of `singleRatio a b₀ b` over a
downward-closed family `ℱ` when `0 < b₀` and `0 < b i` for all `i`: `singleRatio a b₀ b` is
submodular over `ℱ` if and only if
`singleRatio a b₀ b (insert i S) + singleRatio a b₀ b (insert j S) ≤ a i / b i + a j / b j`
for all `S : Finset N` and distinct `i, j ∉ S` with `insert i (insert j S) ∈ ℱ`. -/
theorem singleRatio_isSubmodularOver_iff {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {ℱ : Set (Finset N)}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) (hℱ : IsLowerSet ℱ) :
    IsSubmodularOver (singleRatio a b₀ b) ℱ ↔
      ∀ ⦃S : Finset N⦄ ⦃i j : N⦄, i ∉ S → j ∉ S → i ≠ j → insert i (insert j S) ∈ ℱ →
        singleRatio a b₀ b (insert i S) + singleRatio a b₀ b (insert j S) ≤
          a i / b i + a j / b j := by
  rw [isSubmodularOver_iff_pair_sub hℱ]
  refine forall₄_congr fun S i j hi ↦ forall₃_congr fun hj hij _ ↦ ?_
  let A : ℝ := ∑ x ∈ S, a x
  let B : ℝ := b₀ + ∑ x ∈ S, b x
  have hB : 0 < B := add_pos_of_pos_of_nonneg hb₀ (Finset.sum_nonneg fun x _ ↦ (hb x).le)
  have hbi : 0 < b i := hb i
  have hbj : 0 < b j := hb j
  have hBi : 0 < B + b i := add_pos hB hbi
  have hBj : 0 < B + b j := add_pos hB hbj
  have hBij : 0 < B + b i + b j := add_pos hBi hbj
  have hj_ins : j ∉ insert i S := by simp [hj, hij.symm]
  have hfS : singleRatio a b₀ b S = A / B := rfl
  have hfi : singleRatio a b₀ b (insert i S) = (A + a i) / (B + b i) := by
    rw [singleRatio_def, Finset.sum_insert hi, Finset.sum_insert hi]
    dsimp [A, B]
    ring_nf
  have hfj : singleRatio a b₀ b (insert j S) = (A + a j) / (B + b j) := by
    rw [singleRatio_def, Finset.sum_insert hj, Finset.sum_insert hj]
    dsimp [A, B]
    ring_nf
  have hfij : singleRatio a b₀ b (insert j (insert i S)) =
      (A + a i + a j) / (B + b i + b j) := by
    rw [singleRatio_def, Finset.sum_insert hj_ins, Finset.sum_insert hi,
      Finset.sum_insert hj_ins, Finset.sum_insert hi]
    dsimp [A, B]
    ring_nf
  rw [hfS, hfi, hfj, hfij]
  have hB_ne : B ≠ 0 := hB.ne'
  have hbi_ne : b i ≠ 0 := hbi.ne'
  have hbj_ne : b j ≠ 0 := hbj.ne'
  have hBi_ne : B + b i ≠ 0 := hBi.ne'
  have hBj_ne : B + b j ≠ 0 := hBj.ne'
  have hBij_ne : B + b i + b j ≠ 0 := hBij.ne'
  have key :
      B * (B + b i + b j) *
          (((A + a i) / (B + b i) - A / B) -
            ((A + a i + a j) / (B + b i + b j) - (A + a j) / (B + b j))) =
        b i * b j *
          ((a i / b i + a j / b j) - ((A + a i) / (B + b i) + (A + a j) / (B + b j))) := by
    field_simp
    ring
  have hmul1 : 0 < B * (B + b i + b j) := mul_pos hB hBij
  have hmul2 : 0 < b i * b j := mul_pos hbi hbj
  rw [← sub_nonneg (a := (A + a i) / (B + b i) - A / B),
    ← mul_nonneg_iff_of_pos_left hmul1, key, mul_nonneg_iff_of_pos_left hmul2, sub_nonneg]

end IffCert

/-! ### Section 3.2: Monotonicity implies submodularity -/

section Monotonicity
variable {N : Type*}

/-- On a downward-closed family `ℱ` where `singleRatio a b₀ b` has strictly positive denominators
and `0 < b i` for all `i`, `singleRatio a b₀ b` is monotone over `ℱ` if and only if
`singleRatio a b₀ b S ≤ a j / b j` whenever `j ∉ S` and `insert j S ∈ ℱ`. -/
theorem singleRatio_isMonotoneOver_iff [DecidableEq N]
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {ℱ : Set (Finset N)}
    (hA1 : ∀ S ∈ ℱ, 0 < b₀ + ∑ i ∈ S, b i) (hb : ∀ i, 0 < b i) (hℱ : IsLowerSet ℱ) :
    IsMonotoneOver (singleRatio a b₀ b) ℱ ↔
      ∀ ⦃S : Finset N⦄ ⦃j : N⦄, j ∉ S → insert j S ∈ ℱ →
        singleRatio a b₀ b S ≤ a j / b j := by
  rw [isMonotoneOver_iff_insert hℱ]
  refine forall₂_congr fun S j ↦ imp_congr_right fun hj ↦ imp_congr_right fun hjS ↦ ?_
  have hS : S ∈ ℱ := hℱ (Finset.subset_insert j S) hjS
  exact singleRatio_le_insert_iff hj (hA1 S hS) (hb j)

/-- Monotonicity implies submodularity for a single-ratio objective: on any downward-closed family
`ℱ` with strictly positive denominators and `0 < b i` for all `i`, if `singleRatio a b₀ b` is
monotone over `ℱ`, then `singleRatio a b₀ b` is submodular over `ℱ`. -/
theorem singleRatio_isSubmodularOver_of_isMonotoneOver [DecidableEq N]
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {ℱ : Set (Finset N)}
    (hA1 : ∀ S ∈ ℱ, 0 < b₀ + ∑ i ∈ S, b i) (hb : ∀ i, 0 < b i) (hℱ : IsLowerSet ℱ)
    (hmono : IsMonotoneOver (singleRatio a b₀ b) ℱ) :
    IsSubmodularOver (singleRatio a b₀ b) ℱ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨S₀, hS₀⟩
  · rw [isSubmodularOver_iff]
    intro _ _ _ _ _ hmem
    exact False.elim hmem
  · have hb₀ : 0 < b₀ := singleRatio_pos_denom_of_isLowerSet hA1 hℱ hS₀
    have hratio := (singleRatio_isMonotoneOver_iff hA1 hb hℱ).mp hmono
    rw [singleRatio_isSubmodularOver_iff hb₀ hb hℱ]
    intro S i j hi hj _ hijS
    have hiS : insert i S ∈ ℱ :=
      hℱ (Finset.insert_subset_insert i (Finset.subset_insert j S)) hijS
    have hjS : insert j S ∈ ℱ := hℱ (Finset.subset_insert i (insert j S)) hijS
    have hS : S ∈ ℱ := hℱ (Finset.subset_insert i S) hiS
    have hle_i : singleRatio a b₀ b (insert i S) ≤ a i / b i :=
      singleRatio_insert_le_ratio_of_le hi (hA1 S hS) (hb i) (hratio hi hiS)
    have hle_j : singleRatio a b₀ b (insert j S) ≤ a j / b j :=
      singleRatio_insert_le_ratio_of_le hj (hA1 S hS) (hb j) (hratio hj hjS)
    exact add_le_add hle_i hle_j

/-- Sufficient condition for monotonicity: if `singleRatio a b₀ b S ≤ a j / b j` for every
`S ∈ ℱ` and every `j : N`, then `singleRatio a b₀ b` is monotone over `ℱ`. -/
theorem singleRatio_isMonotoneOver_of_max_le_min
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {ℱ : Set (Finset N)}
    (hA1 : ∀ S ∈ ℱ, 0 < b₀ + ∑ i ∈ S, b i) (hb : ∀ i, 0 < b i) (hℱ : IsLowerSet ℱ)
    (hle : ∀ S ∈ ℱ, ∀ j : N, singleRatio a b₀ b S ≤ a j / b j) :
    IsMonotoneOver (singleRatio a b₀ b) ℱ := by
  classical
  exact (singleRatio_isMonotoneOver_iff hA1 hb hℱ).mpr fun ⦃S j⦄ _ hjS ↦
    hle S (hℱ (Finset.subset_insert j S) hjS) j

/-- Sufficient condition for submodularity: if `singleRatio a b₀ b S ≤ a j / b j` for every
`S ∈ ℱ` and every `j : N`, then `singleRatio a b₀ b` is submodular over `ℱ`. -/
theorem singleRatio_isSubmodularOver_of_max_le_min [DecidableEq N]
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {ℱ : Set (Finset N)}
    (hA1 : ∀ S ∈ ℱ, 0 < b₀ + ∑ i ∈ S, b i) (hb : ∀ i, 0 < b i) (hℱ : IsLowerSet ℱ)
    (hle : ∀ S ∈ ℱ, ∀ j : N, singleRatio a b₀ b S ≤ a j / b j) :
    IsSubmodularOver (singleRatio a b₀ b) ℱ :=
  singleRatio_isSubmodularOver_of_isMonotoneOver hA1 hb hℱ
    (singleRatio_isMonotoneOver_of_max_le_min hA1 hb hℱ hle)

/-- Unconstrained monotonicity characterization in universal-quantifier form: on a finite ground
type `N` with `0 < b₀` and `0 < b i` for all `i`, `singleRatio a b₀ b` is monotone over `Set.univ`
if and only if `singleRatio a b₀ b Finset.univ ≤ a i / b i` for every `i : N`. -/
theorem singleRatio_isMonotoneOver_univ_iff_forall [Fintype N]
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) :
    IsMonotoneOver (singleRatio a b₀ b) Set.univ ↔
      ∀ i : N, singleRatio a b₀ b Finset.univ ≤ a i / b i := by
  classical
  have hA1 : ∀ S ∈ (Set.univ : Set (Finset N)), 0 < b₀ + ∑ x ∈ S, b x := fun S _ ↦
    singleRatio_denom_pos (fun x _ ↦ hb x) (Or.inl hb₀)
  have hℱ : IsLowerSet (Set.univ : Set (Finset N)) := fun _ _ _ _ ↦ Set.mem_univ _
  constructor
  · intro hmono i
    have hratio := (singleRatio_isMonotoneOver_iff hA1 hb hℱ).mp hmono
    let S : Finset N := Finset.univ.erase i
    have hiS : i ∉ S := Finset.notMem_erase i Finset.univ
    have hins : insert i S = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
    have hleS : singleRatio a b₀ b S ≤ a i / b i := hratio hiS (Set.mem_univ _)
    have hle_ins : singleRatio a b₀ b (insert i S) ≤ a i / b i :=
      singleRatio_insert_le_ratio_of_le hiS (hA1 S (Set.mem_univ _)) (hb i) hleS
    rwa [hins] at hle_ins
  · intro hall
    rcases (Finset.univ : Finset N).eq_empty_or_nonempty with hemp | hN
    · refine (singleRatio_isMonotoneOver_iff hA1 hb hℱ).mpr fun S j _ _ ↦ ?_
      have hj : j ∈ (Finset.univ : Finset N) := Finset.mem_univ j
      rw [hemp] at hj
      exact False.elim (Finset.notMem_empty j hj)
    · refine singleRatio_isMonotoneOver_of_max_le_min hA1 hb hℱ fun S _ j ↦ ?_
      let r : ℝ := Finset.univ.inf' hN (fun i ↦ a i / b i)
      have hr_le : ∀ i : N, r ≤ a i / b i := fun i ↦
        Finset.inf'_le (fun k ↦ a k / b k) (Finset.mem_univ i)
      have huniv_le : singleRatio a b₀ b Finset.univ ≤ r :=
        Finset.le_inf' hN _ fun i _ ↦ hall i
      have hterm_nonneg : ∀ i : N, 0 ≤ a i - r * b i := fun i ↦
        sub_nonneg.mpr ((le_div_iff₀ (hb i)).mp (hr_le i))
      have hB_univ : 0 < b₀ + ∑ i : N, b i := hA1 Finset.univ (Set.mem_univ _)
      have hsum_univ : ∑ i : N, (a i - r * b i) ≤ r * b₀ := by
        have hmul : ∑ i : N, a i ≤ r * (b₀ + ∑ i : N, b i) := by
          rw [singleRatio_def] at huniv_le
          exact (div_le_iff₀ hB_univ).mp huniv_le
        have hsub : ∑ i : N, (a i - r * b i) = ∑ i : N, a i - r * ∑ i : N, b i := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
        linarith
      have hsum_S : ∑ i ∈ S, (a i - r * b i) ≤ r * b₀ :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun i _ _ ↦ hterm_nonneg i).trans hsum_univ
      have hS_le_r : singleRatio a b₀ b S ≤ r := by
        rw [singleRatio_def, div_le_iff₀ (hA1 S (Set.mem_univ _))]
        have hsub : ∑ i ∈ S, (a i - r * b i) = ∑ i ∈ S, a i - r * ∑ i ∈ S, b i := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
        linarith
      exact hS_le_r.trans (hr_le j)

/-- Unconstrained monotonicity characterization: on a nonempty finite ground type `N` with
`0 < b₀` and `0 < b i` for all `i`, `singleRatio a b₀ b` is monotone over `Set.univ` if and only
if `singleRatio a b₀ b Finset.univ ≤ Finset.univ.inf' hN (fun i ↦ a i / b i)`. -/
theorem singleRatio_isMonotoneOver_univ_iff [Fintype N]
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ}
    (hN : (Finset.univ : Finset N).Nonempty) (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) :
    IsMonotoneOver (singleRatio a b₀ b) Set.univ ↔
      singleRatio a b₀ b Finset.univ ≤ Finset.univ.inf' hN (fun i ↦ a i / b i) := by
  rw [singleRatio_isMonotoneOver_univ_iff_forall hb₀ hb, Finset.le_inf'_iff]
  exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (Finset.mem_univ i)⟩

/-- Unconstrained joint monotonicity and submodularity characterization: on a nonempty finite
ground type `N` with `0 < b₀` and `0 < b i` for all `i`, `singleRatio a b₀ b` is both monotone and
submodular over `Set.univ` if and only if
`singleRatio a b₀ b Finset.univ ≤ Finset.univ.inf' hN (fun i ↦ a i / b i)`. -/
theorem singleRatio_isMonotoneOver_and_isSubmodularOver_univ_iff [Fintype N] [DecidableEq N]
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ}
    (hN : (Finset.univ : Finset N).Nonempty) (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) :
    (IsMonotoneOver (singleRatio a b₀ b) Set.univ ∧
      IsSubmodularOver (singleRatio a b₀ b) Set.univ) ↔
        singleRatio a b₀ b Finset.univ ≤ Finset.univ.inf' hN (fun i ↦ a i / b i) := by
  rw [← singleRatio_isMonotoneOver_univ_iff hN hb₀ hb]
  refine ⟨fun h ↦ h.1, fun hmono ↦ ⟨hmono, ?_⟩⟩
  exact singleRatio_isSubmodularOver_of_isMonotoneOver
    (fun S _ ↦ singleRatio_denom_pos (fun x _ ↦ hb x) (Or.inl hb₀))
    hb (fun _ _ _ _ ↦ Set.mem_univ _) hmono

end Monotonicity

/-! ### Section 3.3: Non-monotone submodular functions and near-monotonicity -/

section NonMonotone

private lemma singleRatio_fin_three (a : Fin 3 → ℝ) (b₀ : ℝ) (b : Fin 3 → ℝ)
    (S : Finset (Fin 3)) :
    singleRatio a b₀ b S =
      ((if (0 : Fin 3) ∈ S then a 0 else 0) +
        (if (1 : Fin 3) ∈ S then a 1 else 0) +
        (if (2 : Fin 3) ∈ S then a 2 else 0)) /
      (b₀ + ((if (0 : Fin 3) ∈ S then b 0 else 0) +
        (if (1 : Fin 3) ∈ S then b 1 else 0) +
        (if (2 : Fin 3) ∈ S then b 2 else 0))) := by
  have hsum : ∀ c : Fin 3 → ℝ,
      ∑ i ∈ S, c i =
        (if (0 : Fin 3) ∈ S then c 0 else 0) +
          (if (1 : Fin 3) ∈ S then c 1 else 0) +
          (if (2 : Fin 3) ∈ S then c 2 else 0) := by
    intro c
    have hite : ∑ i : Fin 3, (if i ∈ S then c i else 0) = ∑ i ∈ S, c i := by
      simp [Finset.sum_ite_mem]
    rw [← hite, Fin.sum_univ_three]
  rw [singleRatio_def, hsum a, hsum b]

/-- If `singleRatio a b₀ b` is submodular over a downward-closed family `ℱ` with `0 < b₀` and
`0 < b i` for all `i`, and `n₀` minimizes `a j / b j`, then `singleRatio a b₀ b` is monotone over
the subfamily `{S ∈ ℱ | n₀ ∈ S}` fixing `n₀` in the solution. -/
theorem singleRatio_isMonotoneOver_mem_of_isSubmodularOver {N : Type*} [DecidableEq N]
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {ℱ : Set (Finset N)} {n₀ : N}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) (hℱ : IsLowerSet ℱ)
    (hmin : ∀ j : N, a n₀ / b n₀ ≤ a j / b j)
    (hsub : IsSubmodularOver (singleRatio a b₀ b) ℱ) :
    IsMonotoneOver (singleRatio a b₀ b) {S ∈ ℱ | n₀ ∈ S} := by
  have hB : ∀ X : Finset N, 0 < b₀ + ∑ x ∈ X, b x := fun X ↦
    singleRatio_denom_pos (fun x _ ↦ hb x) (Or.inl hb₀)
  have hstep : ∀ {S : Finset N} {j : N}, j ∉ S → n₀ ∉ S → j ≠ n₀ →
      insert j (insert n₀ S) ∈ ℱ →
        singleRatio a b₀ b (insert n₀ S) ≤ singleRatio a b₀ b (insert j (insert n₀ S)) := by
    intro S j hj hn₀ hjn hSjn
    by_contra hlt
    rw [not_le] at hlt
    have hj_not : j ∉ insert n₀ S := by simp [hj, hjn]
    have hn_not : n₀ ∉ insert j S := by simp [hn₀, hjn.symm]
    have hlt_j : a j / b j < singleRatio a b₀ b (insert n₀ S) :=
      (singleRatio_insert_lt_iff hj_not (hB (insert n₀ S)) (hb j)).mp hlt
    have hlt_n_ins : a n₀ / b n₀ < singleRatio a b₀ b (insert n₀ S) :=
      (hmin j).trans_lt hlt_j
    have hlt_n_S : a n₀ / b n₀ < singleRatio a b₀ b S :=
      (ratio_lt_singleRatio_insert_iff hn₀ (hB S) (hb n₀)).mp hlt_n_ins
    have hdec_n : singleRatio a b₀ b (insert n₀ S) < singleRatio a b₀ b S :=
      (singleRatio_insert_lt_iff hn₀ (hB S) (hb n₀)).mpr hlt_n_S
    have hSjn' : insert n₀ (insert j S) ∈ ℱ := by
      rwa [Finset.insert_comm]
    have hdim := (isSubmodularOver_iff_pair_sub hℱ).mp hsub hn₀ hj hjn.symm hSjn'
    have hdec_jn : singleRatio a b₀ b (insert n₀ (insert j S)) <
        singleRatio a b₀ b (insert j S) := by
      rw [Finset.insert_comm]
      linarith
    have hlt_n_j : a n₀ / b n₀ < singleRatio a b₀ b (insert j S) :=
      (singleRatio_insert_lt_iff hn_not (hB (insert j S)) (hb n₀)).mp hdec_jn
    have hcert := (singleRatio_isSubmodularOver_iff hb₀ hb hℱ).mp hsub hj hn₀ hjn hSjn
    linarith
  rw [isMonotoneOver_iff]
  intro A T hA hT hAT
  have hdiff : ∀ D : Finset N, Disjoint A D → A ∪ D ∈ ℱ →
      singleRatio a b₀ b A ≤ singleRatio a b₀ b (A ∪ D) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert j D' hjD ih =>
      intro hdisj hmem
      rw [Finset.disjoint_insert_right] at hdisj
      rw [Finset.union_insert] at hmem ⊢
      let X : Finset N := A ∪ D'
      have hXmem : X ∈ ℱ := hℱ (Finset.subset_insert j X) hmem
      have hnX : n₀ ∈ X := Finset.mem_union_left D' hA.2
      have hjX : j ∉ X := by simp [X, hdisj.1, hjD]
      have hjn : j ≠ n₀ := fun heq ↦ hjX (heq ▸ hnX)
      let S : Finset N := X.erase n₀
      have hnS : n₀ ∉ S := Finset.notMem_erase n₀ X
      have hjS : j ∉ S := fun hm ↦ hjX (Finset.erase_subset n₀ X hm)
      have hinsX : insert n₀ S = X := Finset.insert_erase hnX
      have hSjn : insert j (insert n₀ S) ∈ ℱ := by rwa [hinsX]
      have hle_ins : singleRatio a b₀ b X ≤ singleRatio a b₀ b (insert j X) := by
        rw [← hinsX]
        exact hstep hjS hnS hjn hSjn
      exact (ih hdisj.2 hXmem).trans hle_ins
  simpa only [Finset.union_sdiff_of_subset hAT] using
    hdiff (T \ A) Finset.disjoint_sdiff
      (by simpa [Finset.union_sdiff_of_subset hAT] using hT.1)

/-- Specialization of `singleRatio_isMonotoneOver_mem_of_isSubmodularOver` to indexed variables
`Fin (m + 1)` with antitone standalone ratios `a 0 / b 0 ≥ … ≥ a m / b m`. -/
theorem singleRatio_isMonotoneOver_mem_of_antitone {m : ℕ}
    {a : Fin (m + 1) → ℝ} {b₀ : ℝ} {b : Fin (m + 1) → ℝ}
    {ℱ : Set (Finset (Fin (m + 1)))}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) (hℱ : IsLowerSet ℱ)
    (hant : Antitone (fun i ↦ a i / b i))
    (hsub : IsSubmodularOver (singleRatio a b₀ b) ℱ) :
    IsMonotoneOver (singleRatio a b₀ b) {S ∈ ℱ | Fin.last m ∈ S} :=
  singleRatio_isMonotoneOver_mem_of_isSubmodularOver hb₀ hb hℱ
    (fun j ↦ hant (Fin.le_last j)) hsub

/-- Repaired single-element insertion monotonicity off a minimum-ratio element `n₀`: if
`singleRatio a b₀ b` is submodular over a downward-closed family `ℱ` with `0 < b₀` and `0 < b i`
for all `i`, `n₀` minimizes `a i / b i`, `n₀ ∉ S`, `j ≠ n₀`, and the joint union
`insert j (insert n₀ S)` belongs to `ℱ`, then
`singleRatio a b₀ b S ≤ singleRatio a b₀ b (insert j S)`. -/
theorem singleRatio_le_insert_of_notMem_of_isSubmodularOver {N : Type*} [DecidableEq N]
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {ℱ : Set (Finset N)} {S : Finset N} {j n₀ : N}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) (hℱ : IsLowerSet ℱ)
    (hmin : ∀ i : N, a n₀ / b n₀ ≤ a i / b i)
    (hsub : IsSubmodularOver (singleRatio a b₀ b) ℱ)
    (hn₀ : n₀ ∉ S) (hjn : j ≠ n₀) (hSjn : insert j (insert n₀ S) ∈ ℱ) :
    singleRatio a b₀ b S ≤ singleRatio a b₀ b (insert j S) := by
  by_cases hj : j ∈ S
  · rw [Finset.insert_eq_of_mem hj]
  · by_contra hlt
    rw [not_le] at hlt
    have hBS : 0 < b₀ + ∑ x ∈ S, b x :=
      singleRatio_denom_pos (fun x _ ↦ hb x) (Or.inl hb₀)
    have hlt_j_S : a j / b j < singleRatio a b₀ b S :=
      (singleRatio_insert_lt_iff hj hBS (hb j)).mp hlt
    have hlt_j_ins : a j / b j < singleRatio a b₀ b (insert j S) :=
      ratio_lt_singleRatio_insert_of_lt hj hBS (hb j) hlt_j_S
    have hlt_n_S : a n₀ / b n₀ < singleRatio a b₀ b S := (hmin j).trans_lt hlt_j_S
    have hlt_n_ins : a n₀ / b n₀ < singleRatio a b₀ b (insert n₀ S) :=
      ratio_lt_singleRatio_insert_of_lt hn₀ hBS (hb n₀) hlt_n_S
    have hcert := (singleRatio_isSubmodularOver_iff hb₀ hb hℱ).mp hsub hj hn₀ hjn hSjn
    linarith

/-- Concrete counterexample on `Fin 3` (`a = ![10, 1, 1 / 2]`, `b₀ = 1`, `b = ![1, 1, 1]`,
`ℱ = cardFamily 2`) satisfying all standing and ordering assumptions together with submodularity
over `ℱ`, `S = {0} ∈ {T ∈ ℱ | 2 ∉ T}`, `1 ≠ 2`, `insert 1 {0} ∈ ℱ`, and `insert 2 {0} ∈ ℱ`,
while `singleRatio a 1 b (insert 1 {0}) = 11 / 3 < 5 = singleRatio a 1 b {0}` because
`insert 1 (insert 2 {0}) = {0, 1, 2} ∉ cardFamily 2`. -/
theorem counterexample_prop_nonMonotone_ii :
    let a : Fin 3 → ℝ := ![10, 1, 1 / 2]
    let b : Fin 3 → ℝ := ![1, 1, 1]
    let ℱ : Set (Finset (Fin 3)) := cardFamily 2
    (∀ S ∈ ℱ, 0 < (1 : ℝ) + ∑ i ∈ S, b i) ∧
      ((∀ i, 0 ≤ a i) ∧ (0 : ℝ) ≤ 1 ∧ ∀ i, 0 < b i) ∧
      IsLowerSet ℱ ∧
      Antitone (fun i ↦ a i / b i) ∧
      IsSubmodularOver (singleRatio a 1 b) ℱ ∧
      ({0} : Finset (Fin 3)) ∈ {S ∈ ℱ | (2 : Fin 3) ∉ S} ∧
      (1 : Fin 3) ≠ 2 ∧
      insert (1 : Fin 3) ({0} : Finset (Fin 3)) ∈ ℱ ∧
      insert (2 : Fin 3) ({0} : Finset (Fin 3)) ∈ ℱ ∧
      singleRatio a 1 b (insert 1 {0}) < singleRatio a 1 b {0} := by
  dsimp only
  let a : Fin 3 → ℝ := ![10, 1, 1 / 2]
  let b : Fin 3 → ℝ := ![1, 1, 1]
  have hb : ∀ i, 0 < b i := by
    intro i
    fin_cases i <;> norm_num [b]
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    fin_cases i <;> norm_num [a]
  have hA1 : ∀ S ∈ cardFamily (N := Fin 3) 2, 0 < (1 : ℝ) + ∑ i ∈ S, b i := fun S _ ↦
    singleRatio_denom_pos (fun i _ ↦ hb i) (Or.inl zero_lt_one)
  have hant : Antitone (fun i ↦ a i / b i) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim ((by decide : ¬ _) hij) | norm_num [a, b]
  have hsub : IsSubmodularOver (singleRatio a 1 b) (cardFamily 2) := by
    rw [singleRatio_isSubmodularOver_iff zero_lt_one hb (isLowerSet_cardFamily 2)]
    intro S i j hi hj hij hijS
    rw [mem_cardFamily_iff] at hijS
    have hi_not : i ∉ insert j S := by simp [hi, hij]
    rw [Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj] at hijS
    have hScard : S.card = 0 := by omega
    rw [Finset.card_eq_zero] at hScard
    subst hScard
    have hB0 : 0 < (1 : ℝ) + ∑ x ∈ (∅ : Finset (Fin 3)), b x := by simp
    have hle_i : singleRatio a 1 b (insert i ∅) ≤ a i / b i :=
      singleRatio_insert_le_ratio_of_le (Finset.notMem_empty i) hB0 (hb i)
        (by rw [singleRatio_empty]; exact div_nonneg (ha i) (hb i).le)
    have hle_j : singleRatio a 1 b (insert j ∅) ≤ a j / b j :=
      singleRatio_insert_le_ratio_of_le (Finset.notMem_empty j) hB0 (hb j)
        (by rw [singleRatio_empty]; exact div_nonneg (ha j) (hb j).le)
    exact add_le_add hle_i hle_j
  refine ⟨hA1, ⟨ha, zero_le_one, hb⟩, isLowerSet_cardFamily 2, hant, hsub, ?_, by decide,
    ?_, ?_, ?_⟩
  · simp [mem_cardFamily_iff]
  · rw [mem_cardFamily_iff]
    decide
  · rw [mem_cardFamily_iff]
    decide
  · rw [singleRatio_fin_three, singleRatio_fin_three]
    norm_num [a, b]

/-- Over the unconstrained family `Set.univ`, if `singleRatio a b₀ b` is submodular with `0 < b₀`
and `0 < b i` for all `i`, and `n₀` minimizes `a j / b j`, then `singleRatio a b₀ b` is monotone
over both `{S | n₀ ∈ S}` and `{S | n₀ ∉ S}`. -/
theorem singleRatio_isMonotoneOver_univ_split {N : Type*} [DecidableEq N]
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {n₀ : N}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i)
    (hmin : ∀ j : N, a n₀ / b n₀ ≤ a j / b j)
    (hsub : IsSubmodularOver (singleRatio a b₀ b) Set.univ) :
    IsMonotoneOver (singleRatio a b₀ b) {S | n₀ ∈ S} ∧
      IsMonotoneOver (singleRatio a b₀ b) {S | n₀ ∉ S} := by
  have hℱ : IsLowerSet (Set.univ : Set (Finset N)) := fun _ _ _ _ ↦ Set.mem_univ _
  refine ⟨?_, ?_⟩
  · have hmem := singleRatio_isMonotoneOver_mem_of_isSubmodularOver hb₀ hb hℱ hmin hsub
    simpa using hmem
  · have hℱ₂ : IsLowerSet {S : Finset N | n₀ ∉ S} :=
      fun _ _ hAB hB hnA ↦ hB (hAB hnA)
    rw [isMonotoneOver_iff_insert hℱ₂]
    intro S j hj hjS
    have hn_ins : n₀ ∉ insert j S := hjS
    have hjn : j ≠ n₀ := fun heq ↦ hn_ins (heq ▸ Finset.mem_insert_self j S)
    have hnS : n₀ ∉ S := fun hm ↦ hn_ins (Finset.mem_insert_of_mem hm)
    exact singleRatio_le_insert_of_notMem_of_isSubmodularOver hb₀ hb hℱ hmin hsub
      hnS hjn (Set.mem_univ _)

/-- Over a cardinality-constrained family `cardFamily p`, submodularity of `singleRatio a b₀ b`
implies monotonicity over `{S ∈ cardFamily p | n₀ ∈ S}` whenever `0 < b₀`, `0 < b i` for all `i`,
and `n₀` minimizes `a j / b j`. -/
theorem singleRatio_isMonotoneOver_cardFamily_mem {N : Type*} [DecidableEq N]
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {n₀ : N} {p : ℕ}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i)
    (hmin : ∀ j : N, a n₀ / b n₀ ≤ a j / b j)
    (hsub : IsSubmodularOver (singleRatio a b₀ b) (cardFamily p)) :
    IsMonotoneOver (singleRatio a b₀ b) {S ∈ cardFamily p | n₀ ∈ S} :=
  singleRatio_isMonotoneOver_mem_of_isSubmodularOver hb₀ hb (isLowerSet_cardFamily p) hmin hsub

/-- For cardinality cap `p = 1`, when `0 ≤ a i`, `0 ≤ b₀`, and `0 ≤ b i` for all `i`,
`singleRatio a b₀ b` is monotone over `{S ∈ cardFamily 1 | n₀ ∉ S}`. -/
theorem singleRatio_isMonotoneOver_cardFamily_one_notMem {N : Type*}
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {n₀ : N}
    (ha : ∀ i, 0 ≤ a i) (hb₀ : 0 ≤ b₀) (hb : ∀ i, 0 ≤ b i) :
    IsMonotoneOver (singleRatio a b₀ b) {S ∈ cardFamily 1 | n₀ ∉ S} := by
  rw [isMonotoneOver_iff]
  intro S T _ hT hST
  by_cases hEq : S = T
  · rw [hEq]
  · have hlt : S.card < T.card := Finset.card_lt_card (lt_of_le_of_ne hST hEq)
    have hTcard : T.card ≤ 1 := mem_cardFamily_iff.mp hT.1
    have hScard : S.card = 0 := by omega
    rw [Finset.card_eq_zero.mp hScard, singleRatio_empty]
    exact singleRatio_nonneg (fun i _ ↦ ha i) hb₀ (fun i _ ↦ hb i)

/-- Repaired cardinality-constrained monotonicity off `n₀` (shrinking the target cap): if
`singleRatio a b₀ b` is submodular over `cardFamily p` with `0 < b₀`, `0 < b i` for all `i`, and
`n₀` minimizing `a j / b j`, then `singleRatio a b₀ b` is monotone over
`{S ∈ cardFamily (p - 1) | n₀ ∉ S}`. -/
theorem singleRatio_isMonotoneOver_cardFamily_pred_notMem {N : Type*} [DecidableEq N]
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {n₀ : N} {p : ℕ}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i)
    (hmin : ∀ j : N, a n₀ / b n₀ ≤ a j / b j)
    (hsub : IsSubmodularOver (singleRatio a b₀ b) (cardFamily p)) :
    IsMonotoneOver (singleRatio a b₀ b) {S ∈ cardFamily (p - 1) | n₀ ∉ S} := by
  have hℱ₂ : IsLowerSet {S ∈ cardFamily (N := N) (p - 1) | n₀ ∉ S} := fun A B hAB hB ↦
    ⟨isLowerSet_cardFamily (p - 1) hAB hB.1, fun hnA ↦ hB.2 (hAB hnA)⟩
  rw [isMonotoneOver_iff_insert hℱ₂]
  intro S j hj hjS
  have hcard_ins : (insert j S).card ≤ p - 1 := mem_cardFamily_iff.mp hjS.1
  rw [Finset.card_insert_of_notMem hj] at hcard_ins
  have hn_ins : n₀ ∉ insert j S := hjS.2
  have hjn : j ≠ n₀ := fun heq ↦ hn_ins (heq ▸ Finset.mem_insert_self j S)
  have hnS : n₀ ∉ S := fun hm ↦ hn_ins (Finset.mem_insert_of_mem hm)
  have hj_not_nS : j ∉ insert n₀ S := by simp [hj, hjn]
  have hSjn : insert j (insert n₀ S) ∈ cardFamily p := by
    rw [mem_cardFamily_iff, Finset.card_insert_of_notMem hj_not_nS,
      Finset.card_insert_of_notMem hnS]
    omega
  exact singleRatio_le_insert_of_notMem_of_isSubmodularOver hb₀ hb (isLowerSet_cardFamily p)
    hmin hsub hnS hjn hSjn

/-- Repaired cardinality-constrained monotonicity off `n₀` (strengthening submodularity by one): if
`singleRatio a b₀ b` is submodular over `cardFamily (p + 1)` with `0 < b₀`, `0 < b i` for all `i`,
and `n₀` minimizing `a j / b j`, then `singleRatio a b₀ b` is monotone over
`{S ∈ cardFamily p | n₀ ∉ S}`. -/
theorem singleRatio_isMonotoneOver_cardFamily_notMem_of_succ {N : Type*} [DecidableEq N]
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {n₀ : N} {p : ℕ}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i)
    (hmin : ∀ j : N, a n₀ / b n₀ ≤ a j / b j)
    (hsub : IsSubmodularOver (singleRatio a b₀ b) (cardFamily (p + 1))) :
    IsMonotoneOver (singleRatio a b₀ b) {S ∈ cardFamily p | n₀ ∉ S} :=
  singleRatio_isMonotoneOver_cardFamily_pred_notMem (p := p + 1) hb₀ hb hmin hsub

/-- Counterexample on `Fin 3` with cardinality cap `p = 2` (`p ∈ {1, …, n - 1}` for `n = 3`)
showing that `singleRatio (![10, 1, 1 / 2]) 1 ![1, 1, 1]` satisfies all standing and ordering
assumptions, is submodular over `cardFamily 2`, and is monotone over
`{S ∈ cardFamily 2 | (2 : Fin 3) ∈ S}`, yet is not monotone over
`{S ∈ cardFamily 2 | (2 : Fin 3) ∉ S}`. -/
theorem counterexample_cor_nearmonotonicity1 :
    let a : Fin 3 → ℝ := ![10, 1, 1 / 2]
    let b : Fin 3 → ℝ := ![1, 1, 1]
    (∀ S ∈ cardFamily 2, 0 < (1 : ℝ) + ∑ i ∈ S, b i) ∧
      ((∀ i, 0 ≤ a i) ∧ (0 : ℝ) ≤ 1 ∧ ∀ i, 0 < b i) ∧
      Antitone (fun i ↦ a i / b i) ∧
      IsSubmodularOver (singleRatio a 1 b) (cardFamily 2) ∧
      IsMonotoneOver (singleRatio a 1 b) {S ∈ cardFamily 2 | (2 : Fin 3) ∈ S} ∧
      ¬ IsMonotoneOver (singleRatio a 1 b) {S ∈ cardFamily 2 | (2 : Fin 3) ∉ S} := by
  obtain ⟨hA1, hA2, hℱ, hant, hsub, h0mem, _, h01mem, _, hlt⟩ :=
    counterexample_prop_nonMonotone_ii
  refine ⟨hA1, hA2, hant, hsub, ?_, ?_⟩
  · exact singleRatio_isMonotoneOver_mem_of_antitone (m := 2) zero_lt_one hA2.2.2 hℱ hant hsub
  · intro hmono
    have h01_F2 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) ∈
        {S ∈ cardFamily 2 | (2 : Fin 3) ∉ S} := ⟨h01mem, by decide⟩
    have hle := hmono h0mem h01_F2 (Finset.subset_insert 1 {0})
    linarith

/-- Three-variable benchmark on `Fin 3` (`a = ![3, 2, 1]`, `b₀ = 2`, `b = ![1, 1, 1]`):
`singleRatio a 2 b` is submodular over `Set.univ` (`2^N`), not monotone over `Set.univ` (since
`singleRatio a 2 b {0, 1, 2} = 6 / 5 < 5 / 4 = singleRatio a 2 b {0, 1}`), monotone over both
partition halves `{S | (2 : Fin 3) ∈ S}` and `{S | (2 : Fin 3) ∉ S}`, and attains all eight
exact rational values `1 / 3, 1, 3 / 4, 6 / 5` and `0, 1, 2 / 3, 5 / 4`. -/
theorem exampleCounter_submodular_not_monotone :
    let a : Fin 3 → ℝ := ![3, 2, 1]
    let b : Fin 3 → ℝ := ![1, 1, 1]
    IsSubmodularOver (singleRatio a 2 b) Set.univ ∧
      ¬ IsMonotoneOver (singleRatio a 2 b) Set.univ ∧
      IsMonotoneOver (singleRatio a 2 b) {S | (2 : Fin 3) ∈ S} ∧
      IsMonotoneOver (singleRatio a 2 b) {S | (2 : Fin 3) ∉ S} ∧
      singleRatio a 2 b {2} = 1 / 3 ∧
      singleRatio a 2 b {0, 2} = 1 ∧
      singleRatio a 2 b {1, 2} = 3 / 4 ∧
      singleRatio a 2 b {0, 1, 2} = 6 / 5 ∧
      singleRatio a 2 b ∅ = 0 ∧
      singleRatio a 2 b {0} = 1 ∧
      singleRatio a 2 b {1} = 2 / 3 ∧
      singleRatio a 2 b {0, 1} = 5 / 4 := by
  dsimp only
  let a : Fin 3 → ℝ := ![3, 2, 1]
  let b : Fin 3 → ℝ := ![1, 1, 1]
  have hb : ∀ i, 0 < b i := by
    intro i
    fin_cases i <;> norm_num [b]
  have hmax : ∀ S : Finset (Fin 3), singleRatio a 2 b S ≤ 5 / 4 := by
    intro S
    rw [singleRatio_fin_three]
    by_cases h0 : (0 : Fin 3) ∈ S <;>
      by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;>
      simp only [h0, h1, h2, ↓reduceIte] <;>
      norm_num [a, b]
  have hpair_lb : ∀ {i j : Fin 3}, i ≠ j → 3 ≤ a i / b i + a j / b j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (hij rfl) | norm_num [a, b]
  have hsub : IsSubmodularOver (singleRatio a 2 b) Set.univ := by
    rw [singleRatio_isSubmodularOver_iff (by norm_num) hb (fun _ _ _ _ ↦ Set.mem_univ _)]
    intro S i j _ _ hij _
    linarith [hmax (insert i S), hmax (insert j S), hpair_lb hij]
  have hmin : ∀ j : Fin 3, a 2 / b 2 ≤ a j / b j := by
    intro j
    fin_cases j <;> norm_num [a, b]
  obtain ⟨hmono1, hmono2⟩ := singleRatio_isMonotoneOver_univ_split (by norm_num) hb hmin hsub
  have hv_2 : singleRatio a 2 b {2} = 1 / 3 := by
    rw [singleRatio_fin_three]
    norm_num [a, b]
  have hv_02 : singleRatio a 2 b {0, 2} = 1 := by
    rw [singleRatio_fin_three]
    norm_num [a, b]
  have hv_12 : singleRatio a 2 b {1, 2} = 3 / 4 := by
    rw [singleRatio_fin_three]
    norm_num [a, b]
  have hv_012 : singleRatio a 2 b {0, 1, 2} = 6 / 5 := by
    rw [singleRatio_fin_three]
    norm_num [a, b]
  have hv_emp : singleRatio a 2 b ∅ = 0 := singleRatio_empty a 2 b
  have hv_0 : singleRatio a 2 b {0} = 1 := by
    rw [singleRatio_fin_three]
    norm_num [a, b]
  have hv_1 : singleRatio a 2 b {1} = 2 / 3 := by
    rw [singleRatio_fin_three]
    norm_num [a, b]
  have hv_01 : singleRatio a 2 b {0, 1} = 5 / 4 := by
    rw [singleRatio_fin_three]
    norm_num [a, b]
  have hnot_mono : ¬ IsMonotoneOver (singleRatio a 2 b) Set.univ := by
    intro hmono
    have hsub01 : ({0, 1} : Finset (Fin 3)) ⊆ {0, 1, 2} := by decide
    have hle := hmono (Set.mem_univ _) (Set.mem_univ _) hsub01
    rw [hv_01, hv_012] at hle
    norm_num at hle
  exact ⟨hsub, hnot_mono, hmono1, hmono2, hv_2, hv_02, hv_12, hv_012, hv_emp, hv_0, hv_1, hv_01⟩

end NonMonotone

/-! ### Section 3.4: Homogeneous fractional functions (`b₀ = 0`) -/

section Homogeneous
variable {N : Type*} [DecidableEq N]

/-- In the homogeneous case `b₀ = 0`, if `0 < b i` for all `i`, `ℱ` is downward closed, and a
feasible set `S ∈ ℱ` contains three elements `i₁, i₂, i₃` with strictly increasing standalone
ratios `a i₁ / b i₁ < a i₂ / b i₂ < a i₃ / b i₃`, then
`marginalReturn (singleRatio a 0 b) i₁ {i₃} < marginalReturn (singleRatio a 0 b) i₁ {i₂, i₃}`
and `singleRatio a 0 b` is not submodular over `ℱ`. -/
theorem singleRatio_not_isSubmodularOver_of_three_ordered
    {a : N → ℝ} {b : N → ℝ} {ℱ : Set (Finset N)} {S : Finset N} {i₁ i₂ i₃ : N}
    (hb : ∀ i, 0 < b i) (hℱ : IsLowerSet ℱ) (hS : S ∈ ℱ)
    (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hi₃ : i₃ ∈ S)
    (h12 : a i₁ / b i₁ < a i₂ / b i₂) (h23 : a i₂ / b i₂ < a i₃ / b i₃) :
    marginalReturn (singleRatio a 0 b) i₁ {i₃} <
        marginalReturn (singleRatio a 0 b) i₁ {i₂, i₃} ∧
      ¬ IsSubmodularOver (singleRatio a 0 b) ℱ := by
  have h13 : a i₁ / b i₁ < a i₃ / b i₃ := h12.trans h23
  have hne12 : i₁ ≠ i₂ := fun heq ↦ (heq ▸ h12).false
  have hne23 : i₂ ≠ i₃ := fun heq ↦ (heq ▸ h23).false
  have hne13 : i₁ ≠ i₃ := fun heq ↦ (heq ▸ h13).false
  have hb1 : 0 < b i₁ := hb i₁
  have hb2 : 0 < b i₂ := hb i₂
  have hb3 : 0 < b i₃ := hb i₃
  have hi1_not_23 : i₁ ∉ ({i₂, i₃} : Finset N) := by simp [hne12, hne13]
  have hi2_not_3 : i₂ ∉ ({i₃} : Finset N) := by simp [hne23]
  have hi1_not_3 : i₁ ∉ ({i₃} : Finset N) := by simp [hne13]
  have hf_3 : singleRatio a 0 b {i₃} = a i₃ / b i₃ := by
    rw [singleRatio_def, Finset.sum_singleton, Finset.sum_singleton, zero_add]
  have hf_13 : singleRatio a 0 b (insert i₁ {i₃}) = (a i₁ + a i₃) / (b i₁ + b i₃) := by
    rw [singleRatio_def, Finset.sum_insert hi1_not_3, Finset.sum_singleton,
      Finset.sum_insert hi1_not_3, Finset.sum_singleton, zero_add]
  have hf_23 : singleRatio a 0 b {i₂, i₃} = (a i₂ + a i₃) / (b i₂ + b i₃) := by
    rw [singleRatio_def, Finset.sum_insert hi2_not_3, Finset.sum_singleton,
      Finset.sum_insert hi2_not_3, Finset.sum_singleton, zero_add]
  have hf_123 : singleRatio a 0 b (insert i₁ {i₂, i₃}) =
      (a i₁ + a i₂ + a i₃) / (b i₁ + b i₂ + b i₃) := by
    rw [singleRatio_def, Finset.sum_insert hi1_not_23, Finset.sum_insert hi2_not_3,
      Finset.sum_singleton, Finset.sum_insert hi1_not_23, Finset.sum_insert hi2_not_3,
      Finset.sum_singleton, zero_add, add_assoc, add_assoc]
  have hlt : marginalReturn (singleRatio a 0 b) i₁ {i₃} <
      marginalReturn (singleRatio a 0 b) i₁ {i₂, i₃} := by
    rw [marginalReturn_def, marginalReturn_def, hf_3, hf_13, hf_23, hf_123]
    have hb1_ne : b i₁ ≠ 0 := hb1.ne'
    have hb2_ne : b i₂ ≠ 0 := hb2.ne'
    have hb3_ne : b i₃ ≠ 0 := hb3.ne'
    have hb13_pos : 0 < b i₁ + b i₃ := add_pos hb1 hb3
    have hb23_pos : 0 < b i₂ + b i₃ := add_pos hb2 hb3
    have hb123_pos : 0 < b i₁ + b i₂ + b i₃ := add_pos (add_pos hb1 hb2) hb3
    have hb13_ne : b i₁ + b i₃ ≠ 0 := hb13_pos.ne'
    have hb23_ne : b i₂ + b i₃ ≠ 0 := hb23_pos.ne'
    have hb123_ne : b i₁ + b i₂ + b i₃ ≠ 0 := hb123_pos.ne'
    have hdiff_eq :
        ((a i₁ + a i₂ + a i₃) / (b i₁ + b i₂ + b i₃) - (a i₂ + a i₃) / (b i₂ + b i₃)) -
          ((a i₁ + a i₃) / (b i₁ + b i₃) - a i₃ / b i₃) =
        b i₁ * b i₂ / ((b i₁ + b i₃) * (b i₁ + b i₂ + b i₃)) * (a i₃ / b i₃ - a i₁ / b i₁) +
          b i₁ * b i₂ / ((b i₂ + b i₃) * (b i₁ + b i₂ + b i₃)) *
            (a i₃ / b i₃ - a i₂ / b i₂) := by
      field_simp
      ring
    have hd1 : 0 < a i₃ / b i₃ - a i₁ / b i₁ := sub_pos.mpr h13
    have hd2 : 0 < a i₃ / b i₃ - a i₂ / b i₂ := sub_pos.mpr h23
    have hpos :
        0 < b i₁ * b i₂ / ((b i₁ + b i₃) * (b i₁ + b i₂ + b i₃)) *
            (a i₃ / b i₃ - a i₁ / b i₁) +
          b i₁ * b i₂ / ((b i₂ + b i₃) * (b i₁ + b i₂ + b i₃)) *
            (a i₃ / b i₃ - a i₂ / b i₂) := by
      positivity
    linarith
  refine ⟨hlt, fun hsub ↦ ?_⟩
  have hsub_123 : insert i₁ ({i₂, i₃} : Finset N) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hi₁
    · exact hi₂
    · exact hi₃
  have hmem_123 : insert i₁ ({i₂, i₃} : Finset N) ∈ ℱ := hℱ hsub_123 hS
  have hle := hsub.apply (Finset.subset_insert i₂ {i₃}) hi1_not_23 hmem_123
  exact hlt.not_ge hle

/-- In the homogeneous case `b₀ = 0`, if `0 < b i` for all `i`, `ℱ` is downward closed, and some
feasible set `S ∈ ℱ` attains at least three distinct values of `a i / b i`, then
`singleRatio a 0 b` is not submodular over `ℱ`. -/
theorem singleRatio_not_isSubmodularOver_of_three_distinct_ratios
    {a : N → ℝ} {b : N → ℝ} {ℱ : Set (Finset N)} {S : Finset N}
    (hb : ∀ i, 0 < b i) (hℱ : IsLowerSet ℱ) (hS : S ∈ ℱ)
    (h3 : 3 ≤ (S.image (fun i ↦ a i / b i)).card) :
    ¬ IsSubmodularOver (singleRatio a 0 b) ℱ := by
  let I : Finset ℝ := S.image (fun i ↦ a i / b i)
  have hI_card : 3 ≤ I.card := h3
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  let r₁ : ℝ := I.min' hI_ne
  have hr₁_mem : r₁ ∈ I := Finset.min'_mem I hI_ne
  let I' : Finset ℝ := I.erase r₁
  have hI'_card : 2 ≤ I'.card := by
    have hcard : I'.card = I.card - 1 := Finset.card_erase_of_mem hr₁_mem
    omega
  have hI'_ne : I'.Nonempty := Finset.card_pos.mp (by omega)
  let r₂ : ℝ := I'.min' hI'_ne
  have hr₂_mem' : r₂ ∈ I' := Finset.min'_mem I' hI'_ne
  have hr₂_ne_r₁ : r₂ ≠ r₁ := (Finset.mem_erase.mp hr₂_mem').1
  have hr₂_mem : r₂ ∈ I := (Finset.mem_erase.mp hr₂_mem').2
  have hr₁₂ : r₁ < r₂ := lt_of_le_of_ne (Finset.min'_le I r₂ hr₂_mem) hr₂_ne_r₁.symm
  let I'' : Finset ℝ := I'.erase r₂
  have hI''_card : 1 ≤ I''.card := by
    have hcard : I''.card = I'.card - 1 := Finset.card_erase_of_mem hr₂_mem'
    omega
  have hI''_ne : I''.Nonempty := Finset.card_pos.mp (by omega)
  let r₃ : ℝ := I''.min' hI''_ne
  have hr₃_mem'' : r₃ ∈ I'' := Finset.min'_mem I'' hI''_ne
  have hr₃_ne_r₂ : r₃ ≠ r₂ := (Finset.mem_erase.mp hr₃_mem'').1
  have hr₃_mem' : r₃ ∈ I' := (Finset.mem_erase.mp hr₃_mem'').2
  have hr₃_mem : r₃ ∈ I := (Finset.mem_erase.mp hr₃_mem').2
  have hr₂₃ : r₂ < r₃ := lt_of_le_of_ne (Finset.min'_le I' r₃ hr₃_mem') hr₃_ne_r₂.symm
  obtain ⟨i₁, hi₁, hri₁⟩ := Finset.mem_image.mp hr₁_mem
  obtain ⟨i₂, hi₂, hri₂⟩ := Finset.mem_image.mp hr₂_mem
  obtain ⟨i₃, hi₃, hri₃⟩ := Finset.mem_image.mp hr₃_mem
  have h12 : a i₁ / b i₁ < a i₂ / b i₂ := by rwa [hri₁, hri₂]
  have h23 : a i₂ / b i₂ < a i₃ / b i₃ := by rwa [hri₂, hri₃]
  exact (singleRatio_not_isSubmodularOver_of_three_ordered hb hℱ hS hi₁ hi₂ hi₃ h12 h23).2

end Homogeneous

end Papers.arxiv_2012_07235
