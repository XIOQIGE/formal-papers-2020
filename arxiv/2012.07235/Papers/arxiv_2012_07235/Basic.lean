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

public import PaperLib.Optimization.SubmodularityRatio.Constrained

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional 0–1 Programming: Set–Vector Correspondence, Feasible Families, and Ratio Objectives

Foundational definitions and structural lemmas for single-ratio and multiple-ratio fractional
0–1 (hyperbolic 0–1) optimization problems over downward-closed feasible families:

1. **Set–vector correspondence and downward-closed feasible families**: characteristic vectors
   `indicatorVec`, injectivity and `0`–`1` vector reconstruction (`exists_finset_of_zero_one`,
   `existsUnique_finset_of_zero_one`), linear inequality feasible regions in vector and set form
   (`polytopeVecFeasible`, `polytopeSetFamily`), cardinality-constrained families (`cardFamily`),
   and single-knapsack capacity families (`capacityFamily`), together with their `IsLowerSet`
   closure laws.
2. **Single-ratio and multiple-ratio objectives**: vector and set forms (`singleRatioVec`,
   `singleRatio`, `multiRatioVec`, `multiRatioObj`), equivalence on characteristic vectors and
   polytope feasible regions, denominator positivity under strict intercept or nonempty support
   (`singleRatio_denom_pos`, `singleRatio_pos_denom_of_isLowerSet`), and closure of
   `multiRatioObj` under `IsMonotoneOver` and `IsSubmodularOver`.
3. **Convex-combination decomposition and greedy contraction**: single-element insertion identity
   `singleRatio_insert_eq_convexCombo`, exact marginal-comparison equivalences comparing
   `singleRatio a b₀ b S` and `singleRatio a b₀ b (insert i S)` against `a i / b i`, the direct
   pairwise-set marginal-return upper bound `singleRatio_sub_le_sum_marginalReturn_of_le_ratio`,
   and the resulting $(1 - (1 - 1/p)^p)$ and $(1 - e^{-1})$ cardinality-constrained greedy
   approximation guarantees for `multiRatioObj`.

## Main declarations

* `Papers.arxiv_2012_07235.indicatorVec`,
  `Papers.arxiv_2012_07235.indicatorVec_injective`,
  `Papers.arxiv_2012_07235.sum_mul_indicatorVec`,
  `Papers.arxiv_2012_07235.sum_indicatorVec_eq_card`,
  `Papers.arxiv_2012_07235.exists_finset_of_zero_one`,
  `Papers.arxiv_2012_07235.existsUnique_finset_of_zero_one`.
* `Papers.arxiv_2012_07235.polytopeVecFeasible`,
  `Papers.arxiv_2012_07235.polytopeSetFamily`,
  `Papers.arxiv_2012_07235.indicatorVec_mem_polytopeVecFeasible_iff`,
  `Papers.arxiv_2012_07235.isLowerSet_polytopeSetFamily`,
  `Papers.arxiv_2012_07235.cardFamily`,
  `Papers.arxiv_2012_07235.isLowerSet_cardFamily`,
  `Papers.arxiv_2012_07235.empty_mem_cardFamily`,
  `Papers.arxiv_2012_07235.cardFamily_eq_univ_subset`,
  `Papers.arxiv_2012_07235.capacityFamily`,
  `Papers.arxiv_2012_07235.isLowerSet_capacityFamily`,
  `Papers.arxiv_2012_07235.empty_mem_capacityFamily`.
* `Papers.arxiv_2012_07235.singleRatioVec`,
  `Papers.arxiv_2012_07235.singleRatio`,
  `Papers.arxiv_2012_07235.singleRatio_eq_singleRatioVec_indicatorVec`,
  `Papers.arxiv_2012_07235.singleRatio_denom_pos`,
  `Papers.arxiv_2012_07235.singleRatio_nonneg`,
  `Papers.arxiv_2012_07235.singleRatio_pos_denom_of_isLowerSet`,
  `Papers.arxiv_2012_07235.multiRatioVec`,
  `Papers.arxiv_2012_07235.multiRatioObj`,
  `Papers.arxiv_2012_07235.image_multiRatioVec_polytopeVecFeasible_eq`,
  `Papers.arxiv_2012_07235.multiRatioObj_isMonotoneOver`,
  `Papers.arxiv_2012_07235.multiRatioObj_isSubmodularOver`.
* `Papers.arxiv_2012_07235.singleRatio_insert_eq_convexCombo`,
  `Papers.arxiv_2012_07235.singleRatio_le_insert_iff`,
  `Papers.arxiv_2012_07235.singleRatio_insert_lt_iff`,
  `Papers.arxiv_2012_07235.ratio_lt_singleRatio_insert_of_lt`,
  `Papers.arxiv_2012_07235.singleRatio_insert_le_ratio_of_le`,
  `Papers.arxiv_2012_07235.singleRatio_le_ratio_of_insert_le`,
  `Papers.arxiv_2012_07235.singleRatio_isMonotoneOver_of_le_ratio`,
  `Papers.arxiv_2012_07235.singleRatio_sub_le_sum_marginalReturn_of_le_ratio`,
  `Papers.arxiv_2012_07235.multiRatioObj_greedy_approx_of_le_ratio`,
  `Papers.arxiv_2012_07235.multiRatioObj_greedyFamilyOut_approx_of_le_ratio`,
  `Papers.arxiv_2012_07235.multiRatioObj_greedy_approx_of_isSubmodularOver`,
  `Papers.arxiv_2012_07235.multiRatioObj_greedyFamilyOut_approx_of_isSubmodularOver`,
  `Papers.arxiv_2012_07235.exists_two_ratio_greedyFamilyOut_fin_three`.

## Source correspondence

* `0-1fractional_programming-FINAL.tex` (`arXiv:2012.07235v1`, `2020-12-13`):
  * Section 1 (Eq. (1), Assumptions A1–A2):
    `polytopeVecFeasible`, `singleRatioVec`, `multiRatioVec`, `singleRatio_denom_pos`,
    `singleRatio_nonneg`.
  * Section 2 (Eq. (2), Assumption A3, Eq. (3), Algorithm 1): `indicatorVec`,
    `exists_finset_of_zero_one`, `polytopeSetFamily`, `cardFamily`, `capacityFamily`, `singleRatio`,
    `multiRatioObj`, `image_multiRatioVec_polytopeVecFeasible_eq`,
    `singleRatio_pos_denom_of_isLowerSet`, `multiRatioObj_isMonotoneOver`,
    `multiRatioObj_isSubmodularOver`, `singleRatio_insert_eq_convexCombo`,
    `singleRatio_sub_le_sum_marginalReturn_of_le_ratio`,
    `multiRatioObj_greedy_approx_of_le_ratio`, `multiRatioObj_greedy_approx_of_isSubmodularOver`.
-/

public section

namespace Papers.arxiv_2012_07235

/-! ### Characteristic vectors and downward-closed feasible families -/

section IndicatorVec
variable {N : Type*} [DecidableEq N]

/-- Real-valued `0`–`1` characteristic vector `1_S : N → ℝ` of a finite subset `S : Finset N`,
taking value `1` on `S` and `0` outside `S`. -/
@[expose] def indicatorVec (S : Finset N) (i : N) : ℝ :=
  if i ∈ S then 1 else 0

/-- Definitional formula for `indicatorVec`. -/
theorem indicatorVec_def (S : Finset N) (i : N) :
    indicatorVec S i = if i ∈ S then 1 else 0 := rfl

@[simp, grind =]
theorem indicatorVec_apply (S : Finset N) (i : N) :
    indicatorVec S i = if i ∈ S then 1 else 0 := rfl

@[simp]
theorem indicatorVec_empty : indicatorVec (∅ : Finset N) = 0 := by
  ext i
  simp

/-- Every coordinate of `indicatorVec S` belongs to `{0, 1}`. -/
theorem indicatorVec_eq_zero_or_one (S : Finset N) (i : N) :
    indicatorVec S i = 0 ∨ indicatorVec S i = 1 := by
  by_cases hi : i ∈ S <;> simp [hi]

/-- The map `S ↦ indicatorVec S` from finite subsets of `N` to `N → ℝ` is injective. -/
theorem indicatorVec_injective : Function.Injective (indicatorVec (N := N)) := by
  intro S T hST
  ext i
  have hi := congr_fun hST i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

/-- Weighted coordinate sum against `indicatorVec S` restricts to the sum over `S`. -/
theorem sum_mul_indicatorVec [Fintype N] (c : N → ℝ) (S : Finset N) :
    ∑ i : N, c i * indicatorVec S i = ∑ i ∈ S, c i := by
  simp [indicatorVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem]

/-- Coordinate sum of `indicatorVec S` over a finite ground type `N` equals `(S.card : ℝ)`. -/
theorem sum_indicatorVec_eq_card [Fintype N] (S : Finset N) :
    ∑ i : N, indicatorVec S i = (S.card : ℝ) := by
  simp

/-- Every `0`–`1` vector `x : N → ℝ` on a finite ground type `N` is the characteristic vector of
the finite subset `{i | x i = 1}`. -/
theorem exists_finset_of_zero_one [Finite N] {x : N → ℝ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) :
    ∃ S : Finset N, indicatorVec S = x := by
  classical
  cases nonempty_fintype N
  refine ⟨Finset.univ.filter (fun i ↦ x i = 1), ?_⟩
  ext i
  rcases hx i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every `0`–`1` vector `x : N → ℝ` on a finite ground type `N` corresponds to a unique finite
subset `S : Finset N` with `indicatorVec S = x`. -/
theorem existsUnique_finset_of_zero_one [Finite N] {x : N → ℝ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) :
    ∃! S : Finset N, indicatorVec S = x := by
  obtain ⟨S, hS⟩ := exists_finset_of_zero_one hx
  exact ⟨S, hS, fun T hT ↦ indicatorVec_injective (hT.trans hS.symm)⟩

end IndicatorVec

section FeasibleFamilies

/-- Binary polytope feasible region `{x ∈ {0, 1}^N | ∀ r, ∑ i, D r i * x i ≤ d r}` in vector
form. -/
@[expose] def polytopeVecFeasible {Q N : Type*} [Fintype N] (D : Q → N → ℝ) (d : Q → ℝ) :
    Set (N → ℝ) :=
  {x | (∀ i, x i = 0 ∨ x i = 1) ∧ ∀ r, ∑ i : N, D r i * x i ≤ d r}

/-- Definitional formula for `polytopeVecFeasible`. -/
theorem polytopeVecFeasible_def {Q N : Type*} [Fintype N] (D : Q → N → ℝ) (d : Q → ℝ) :
    polytopeVecFeasible D d =
      {x | (∀ i, x i = 0 ∨ x i = 1) ∧ ∀ r, ∑ i : N, D r i * x i ≤ d r} := rfl

@[simp, grind =]
theorem mem_polytopeVecFeasible_iff {Q N : Type*} [Fintype N]
    {D : Q → N → ℝ} {d : Q → ℝ} {x : N → ℝ} :
    x ∈ polytopeVecFeasible D d ↔
      (∀ i, x i = 0 ∨ x i = 1) ∧ ∀ r, ∑ i : N, D r i * x i ≤ d r := Iff.rfl

/-- Set-family form `{S : Finset N | ∀ r, ∑ i ∈ S, D r i ≤ d r}` of a linear inequality feasible
region. -/
@[expose] def polytopeSetFamily {Q N : Type*} (D : Q → N → ℝ) (d : Q → ℝ) : Set (Finset N) :=
  {S | ∀ r, ∑ i ∈ S, D r i ≤ d r}

/-- Definitional formula for `polytopeSetFamily`. -/
theorem polytopeSetFamily_def {Q N : Type*} (D : Q → N → ℝ) (d : Q → ℝ) :
    polytopeSetFamily D d = {S | ∀ r, ∑ i ∈ S, D r i ≤ d r} := rfl

@[simp, grind =]
theorem mem_polytopeSetFamily_iff {Q N : Type*} {D : Q → N → ℝ} {d : Q → ℝ} {S : Finset N} :
    S ∈ polytopeSetFamily D d ↔ ∀ r, ∑ i ∈ S, D r i ≤ d r := Iff.rfl

/-- A characteristic vector `indicatorVec S` lies in `polytopeVecFeasible D d` if and only if `S`
lies in `polytopeSetFamily D d`. -/
theorem indicatorVec_mem_polytopeVecFeasible_iff {Q N : Type*} [Fintype N] [DecidableEq N]
    {D : Q → N → ℝ} {d : Q → ℝ} {S : Finset N} :
    indicatorVec S ∈ polytopeVecFeasible D d ↔ S ∈ polytopeSetFamily D d := by
  simp only [mem_polytopeVecFeasible_iff, mem_polytopeSetFamily_iff, sum_mul_indicatorVec]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨indicatorVec_eq_zero_or_one S, h⟩⟩

/-- When all constraint coefficients `D r i` are nonnegative, `polytopeSetFamily D d` is downward
closed (`IsLowerSet`). -/
theorem isLowerSet_polytopeSetFamily {Q N : Type*} {D : Q → N → ℝ} (d : Q → ℝ)
    (hD : ∀ r i, 0 ≤ D r i) : IsLowerSet (polytopeSetFamily D d) := by
  intro A B hAB hB r
  exact (Finset.sum_le_sum_of_subset_of_nonneg hAB fun i _ _ ↦ hD r i).trans (hB r)

/-- Cardinality-constrained set family `{S : Finset N | S.card ≤ p}`. -/
@[expose] def cardFamily {N : Type*} (p : ℕ) : Set (Finset N) :=
  {S | S.card ≤ p}

/-- Definitional formula for `cardFamily`. -/
theorem cardFamily_def {N : Type*} (p : ℕ) :
    cardFamily (N := N) p = {S | S.card ≤ p} := rfl

@[simp, grind =]
theorem mem_cardFamily_iff {N : Type*} {p : ℕ} {S : Finset N} :
    S ∈ cardFamily p ↔ S.card ≤ p := Iff.rfl

/-- Every cardinality-constrained family `cardFamily p` is downward closed (`IsLowerSet`). -/
theorem isLowerSet_cardFamily {N : Type*} (p : ℕ) : IsLowerSet (cardFamily (N := N) p) := by
  intro A B hAB hB
  exact (Finset.card_le_card hAB).trans hB

/-- The empty set belongs to `cardFamily p` for every `p : ℕ`. -/
theorem empty_mem_cardFamily {N : Type*} (p : ℕ) : (∅ : Finset N) ∈ cardFamily p := by
  simp

/-- On a finite ground type `N`, `cardFamily p` coincides with the `Finset.univ`-relativized
cardinality family `{S : Finset N | S ⊆ Finset.univ ∧ S.card ≤ p}`. -/
theorem cardFamily_eq_univ_subset {N : Type*} [Fintype N] (p : ℕ) :
    cardFamily (N := N) p = {S : Finset N | S ⊆ Finset.univ ∧ S.card ≤ p} := by
  ext S
  simp

/-- Single-knapsack capacity-constrained set family `{S : Finset N | ∑ i ∈ S, w i ≤ c}`. -/
@[expose] def capacityFamily {N : Type*} (w : N → ℝ) (c : ℝ) : Set (Finset N) :=
  {S | ∑ i ∈ S, w i ≤ c}

/-- Definitional formula for `capacityFamily`. -/
theorem capacityFamily_def {N : Type*} (w : N → ℝ) (c : ℝ) :
    capacityFamily w c = {S | ∑ i ∈ S, w i ≤ c} := rfl

@[simp, grind =]
theorem mem_capacityFamily_iff {N : Type*} {w : N → ℝ} {c : ℝ} {S : Finset N} :
    S ∈ capacityFamily w c ↔ ∑ i ∈ S, w i ≤ c := Iff.rfl

/-- When all item weights `w i` are nonnegative, `capacityFamily w c` is downward closed
(`IsLowerSet`). -/
theorem isLowerSet_capacityFamily {N : Type*} {w : N → ℝ} (c : ℝ) (hw : ∀ i, 0 ≤ w i) :
    IsLowerSet (capacityFamily w c) := by
  intro A B hAB hB
  exact (Finset.sum_le_sum_of_subset_of_nonneg hAB fun i _ _ ↦ hw i).trans hB

/-- When the capacity bound `c` is nonnegative, `∅ ∈ capacityFamily w c`. -/
theorem empty_mem_capacityFamily {N : Type*} (w : N → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∅ : Finset N) ∈ capacityFamily w c := by
  simpa using hc

end FeasibleFamilies

/-! ### Single-ratio and multiple-ratio objectives -/

section Objectives

/-- Single-ratio fractional objective in vector form:
`(∑ i : N, a i * x i) / (b₀ + ∑ i : N, b i * x i)`. -/
@[expose] noncomputable def singleRatioVec {N : Type*} [Fintype N] (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ)
    (x : N → ℝ) : ℝ :=
  (∑ i : N, a i * x i) / (b₀ + ∑ i : N, b i * x i)

/-- Definitional formula for `singleRatioVec`. -/
theorem singleRatioVec_def {N : Type*} [Fintype N] (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ)
    (x : N → ℝ) :
    singleRatioVec a b₀ b x = (∑ i : N, a i * x i) / (b₀ + ∑ i : N, b i * x i) := rfl

/-- Single-ratio fractional objective in set-function form:
`h(S; a, b) = (∑ i ∈ S, a i) / (b₀ + ∑ i ∈ S, b i)`. -/
@[expose] noncomputable def singleRatio {N : Type*} (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ)
    (S : Finset N) : ℝ :=
  (∑ i ∈ S, a i) / (b₀ + ∑ i ∈ S, b i)

/-- Definitional formula for `singleRatio`. -/
theorem singleRatio_def {N : Type*} (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ) (S : Finset N) :
    singleRatio a b₀ b S = (∑ i ∈ S, a i) / (b₀ + ∑ i ∈ S, b i) := rfl

/-- Evaluating `singleRatioVec` at the characteristic vector `indicatorVec S` agrees with the set
objective `singleRatio a b₀ b S`. -/
theorem singleRatio_eq_singleRatioVec_indicatorVec {N : Type*} [Fintype N] [DecidableEq N]
    (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ) (S : Finset N) :
    singleRatio a b₀ b S = singleRatioVec a b₀ b (indicatorVec S) := by
  rw [singleRatio_def, singleRatioVec_def, sum_mul_indicatorVec, sum_mul_indicatorVec]

@[simp, grind =]
theorem singleRatio_empty {N : Type*} (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ) :
    singleRatio a b₀ b ∅ = 0 := by
  simp [singleRatio_def]

/-- When `b i > 0` for all `i ∈ S`, the denominator `b₀ + ∑ i ∈ S, b i` of `singleRatio` is
strictly positive whenever either `0 < b₀` or `b₀ = 0 ∧ S.Nonempty`. -/
theorem singleRatio_denom_pos {N : Type*} {b₀ : ℝ} {b : N → ℝ} {S : Finset N}
    (hb : ∀ i ∈ S, 0 < b i) (h : 0 < b₀ ∨ b₀ = 0 ∧ S.Nonempty) :
    0 < b₀ + ∑ i ∈ S, b i := by
  rcases h with hb₀ | ⟨rfl, hne⟩
  · exact add_pos_of_pos_of_nonneg hb₀ (Finset.sum_nonneg fun i hi ↦ (hb i hi).le)
  · rw [zero_add]
    exact Finset.sum_pos hb hne

/-- When `0 ≤ a i` on `S` and the denominator `b₀ + ∑ i ∈ S, b i` is nonnegative,
`singleRatio a b₀ b S` is nonnegative. -/
theorem singleRatio_nonneg_of_denom_nonneg {N : Type*} {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ}
    {S : Finset N} (ha : ∀ i ∈ S, 0 ≤ a i) (hb : 0 ≤ b₀ + ∑ i ∈ S, b i) :
    0 ≤ singleRatio a b₀ b S :=
  div_nonneg (Finset.sum_nonneg ha) hb

/-- When `0 ≤ a i` on `S`, `0 ≤ b₀`, and `0 ≤ b i` on `S`, `singleRatio a b₀ b S` is
nonnegative. -/
theorem singleRatio_nonneg {N : Type*} {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {S : Finset N}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb₀ : 0 ≤ b₀) (hb : ∀ i ∈ S, 0 ≤ b i) :
    0 ≤ singleRatio a b₀ b S :=
  singleRatio_nonneg_of_denom_nonneg ha (add_nonneg hb₀ (Finset.sum_nonneg hb))

/-- If the denominator `b₀ + ∑ i ∈ T, b i` is strictly positive on every feasible set `T ∈ ℱ` and
`ℱ` is downward closed (`IsLowerSet ℱ`) and inhabited (`S ∈ ℱ`), then `∅ ∈ ℱ` forces `0 < b₀`. -/
theorem singleRatio_pos_denom_of_isLowerSet {N : Type*} {ℱ : Set (Finset N)} {b₀ : ℝ}
    {b : N → ℝ} {S : Finset N} (hA1 : ∀ T ∈ ℱ, 0 < b₀ + ∑ i ∈ T, b i)
    (hℱ : IsLowerSet ℱ) (hS : S ∈ ℱ) : 0 < b₀ := by
  have hemp : (∅ : Finset N) ∈ ℱ := hℱ (Finset.empty_subset S) hS
  simpa using hA1 ∅ hemp

/-- Multiple-ratio fractional objective in vector form:
`∑ k : M, singleRatioVec (a k) (b₀ k) (b k) x`. -/
@[expose] noncomputable def multiRatioVec {M N : Type*} [Fintype M] [Fintype N]
    (a : M → N → ℝ) (b₀ : M → ℝ) (b : M → N → ℝ) (x : N → ℝ) : ℝ :=
  ∑ k : M, singleRatioVec (a k) (b₀ k) (b k) x

/-- Definitional formula for `multiRatioVec`. -/
theorem multiRatioVec_def {M N : Type*} [Fintype M] [Fintype N]
    (a : M → N → ℝ) (b₀ : M → ℝ) (b : M → N → ℝ) (x : N → ℝ) :
    multiRatioVec a b₀ b x = ∑ k : M, singleRatioVec (a k) (b₀ k) (b k) x := rfl

/-- Multiple-ratio fractional objective in set-function form:
`∑ k : M, singleRatio (a k) (b₀ k) (b k) S`. -/
@[expose] noncomputable def multiRatioObj {M N : Type*} [Fintype M]
    (a : M → N → ℝ) (b₀ : M → ℝ) (b : M → N → ℝ) (S : Finset N) : ℝ :=
  ∑ k : M, singleRatio (a k) (b₀ k) (b k) S

/-- Definitional formula for `multiRatioObj`. -/
theorem multiRatioObj_def {M N : Type*} [Fintype M]
    (a : M → N → ℝ) (b₀ : M → ℝ) (b : M → N → ℝ) (S : Finset N) :
    multiRatioObj a b₀ b S = ∑ k : M, singleRatio (a k) (b₀ k) (b k) S := rfl

@[simp, grind =]
theorem multiRatioObj_empty {M N : Type*} [Fintype M]
    (a : M → N → ℝ) (b₀ : M → ℝ) (b : M → N → ℝ) :
    multiRatioObj a b₀ b ∅ = 0 := by
  simp [multiRatioObj_def]

/-- Evaluating `multiRatioVec` at `indicatorVec S` agrees with `multiRatioObj a b₀ b S`. -/
theorem multiRatioObj_eq_multiRatioVec_indicatorVec {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] (a : M → N → ℝ) (b₀ : M → ℝ) (b : M → N → ℝ) (S : Finset N) :
    multiRatioObj a b₀ b S = multiRatioVec a b₀ b (indicatorVec S) := by
  simp only [multiRatioObj_def, multiRatioVec_def, singleRatio_eq_singleRatioVec_indicatorVec]

/-- The set of objective values attained by `multiRatioVec a b₀ b` over `polytopeVecFeasible D d`
equals the set of objective values attained by `multiRatioObj a b₀ b` over
`polytopeSetFamily D d`. -/
theorem image_multiRatioVec_polytopeVecFeasible_eq {M Q N : Type*} [Fintype M] [Fintype N]
    (a : M → N → ℝ) (b₀ : M → ℝ) (b : M → N → ℝ) (D : Q → N → ℝ) (d : Q → ℝ) :
    multiRatioVec a b₀ b '' polytopeVecFeasible D d =
      multiRatioObj a b₀ b '' polytopeSetFamily D d := by
  classical
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨S, rfl⟩ := exists_finset_of_zero_one hx.1
    exact ⟨S, indicatorVec_mem_polytopeVecFeasible_iff.mp hx,
      multiRatioObj_eq_multiRatioVec_indicatorVec a b₀ b S⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨indicatorVec S, indicatorVec_mem_polytopeVecFeasible_iff.mpr hS,
      (multiRatioObj_eq_multiRatioVec_indicatorVec a b₀ b S).symm⟩

/-- If every component `singleRatio (a k) (b₀ k) (b k)` is monotone over `ℱ`, then
`multiRatioObj a b₀ b` is monotone over `ℱ`. -/
theorem multiRatioObj_isMonotoneOver {M N : Type*} [Fintype M]
    {a : M → N → ℝ} {b₀ : M → ℝ} {b : M → N → ℝ} {ℱ : Set (Finset N)}
    (h : ∀ k : M, IsMonotoneOver (singleRatio (a k) (b₀ k) (b k)) ℱ) :
    IsMonotoneOver (multiRatioObj a b₀ b) ℱ :=
  IsMonotoneOver.sum fun k _ ↦ h k

/-- If every component `singleRatio (a k) (b₀ k) (b k)` is submodular over `ℱ`, then
`multiRatioObj a b₀ b` is submodular over `ℱ`. -/
theorem multiRatioObj_isSubmodularOver {M N : Type*} [Fintype M] [DecidableEq N]
    {a : M → N → ℝ} {b₀ : M → ℝ} {b : M → N → ℝ} {ℱ : Set (Finset N)}
    (h : ∀ k : M, IsSubmodularOver (singleRatio (a k) (b₀ k) (b k)) ℱ) :
    IsSubmodularOver (multiRatioObj a b₀ b) ℱ :=
  IsSubmodularOver.sum fun k _ ↦ h k

end Objectives

/-! ### Convex-combination identities, marginal comparisons, and greedy contraction -/

section ConvexCombo
variable {N : Type*} [DecidableEq N]

/-- For `i ∉ S` with `0 < b₀ + ∑ j ∈ S, b j` and `0 < b i`, `singleRatio a b₀ b (insert i S)` is
a strict convex combination of `singleRatio a b₀ b S` and the standalone ratio `a i / b i`. -/
theorem singleRatio_insert_eq_convexCombo {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ}
    {S : Finset N} {i : N} (hi : i ∉ S) (hB : 0 < b₀ + ∑ j ∈ S, b j) (hbi : 0 < b i) :
    singleRatio a b₀ b (insert i S) =
      ((b₀ + ∑ j ∈ S, b j) / (b₀ + ∑ j ∈ S, b j + b i)) * singleRatio a b₀ b S +
        (b i / (b₀ + ∑ j ∈ S, b j + b i)) * (a i / b i) := by
  have hB' : b₀ + ∑ j ∈ S, b j ≠ 0 := hB.ne'
  have hbi' : b i ≠ 0 := hbi.ne'
  have hBs : b₀ + ∑ j ∈ S, b j + b i ≠ 0 := (add_pos hB hbi).ne'
  have hden : b₀ + ∑ j ∈ insert i S, b j = b₀ + ∑ j ∈ S, b j + b i := by
    rw [Finset.sum_insert hi]
    ring
  rw [singleRatio_def, singleRatio_def, Finset.sum_insert hi, hden]
  field_simp
  ring

private lemma singleRatio_insert_sub_self {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ}
    {S : Finset N} {i : N} (hi : i ∉ S) (hB : 0 < b₀ + ∑ j ∈ S, b j) (hbi : 0 < b i) :
    singleRatio a b₀ b (insert i S) - singleRatio a b₀ b S =
      (b i / (b₀ + ∑ j ∈ S, b j + b i)) * (a i / b i - singleRatio a b₀ b S) := by
  have hBs : b₀ + ∑ j ∈ S, b j + b i ≠ 0 := (add_pos hB hbi).ne'
  rw [singleRatio_insert_eq_convexCombo hi hB hbi]
  field_simp
  ring

private lemma ratio_sub_singleRatio_insert {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ}
    {S : Finset N} {i : N} (hi : i ∉ S) (hB : 0 < b₀ + ∑ j ∈ S, b j) (hbi : 0 < b i) :
    a i / b i - singleRatio a b₀ b (insert i S) =
      ((b₀ + ∑ j ∈ S, b j) / (b₀ + ∑ j ∈ S, b j + b i)) *
        (a i / b i - singleRatio a b₀ b S) := by
  have hBs : b₀ + ∑ j ∈ S, b j + b i ≠ 0 := (add_pos hB hbi).ne'
  rw [singleRatio_insert_eq_convexCombo hi hB hbi]
  field_simp
  ring

/-- Adjoining `i ∉ S` does not decrease `singleRatio a b₀ b` if and only if
`singleRatio a b₀ b S ≤ a i / b i`. -/
theorem singleRatio_le_insert_iff {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {S : Finset N} {i : N}
    (hi : i ∉ S) (hB : 0 < b₀ + ∑ j ∈ S, b j) (hbi : 0 < b i) :
    singleRatio a b₀ b S ≤ singleRatio a b₀ b (insert i S) ↔
      singleRatio a b₀ b S ≤ a i / b i := by
  have hw : 0 < b i / (b₀ + ∑ j ∈ S, b j + b i) := div_pos hbi (add_pos hB hbi)
  rw [← sub_nonneg, singleRatio_insert_sub_self hi hB hbi, mul_nonneg_iff_of_pos_left hw,
    sub_nonneg]

/-- Adjoining `i ∉ S` strictly decreases `singleRatio a b₀ b` if and only if
`a i / b i < singleRatio a b₀ b S`. -/
theorem singleRatio_insert_lt_iff {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {S : Finset N} {i : N}
    (hi : i ∉ S) (hB : 0 < b₀ + ∑ j ∈ S, b j) (hbi : 0 < b i) :
    singleRatio a b₀ b (insert i S) < singleRatio a b₀ b S ↔
      a i / b i < singleRatio a b₀ b S := by
  rw [← not_le, singleRatio_le_insert_iff hi hB hbi, not_le]

/-- Equivalence between `singleRatio a b₀ b (insert i S) ≤ a i / b i` and
`singleRatio a b₀ b S ≤ a i / b i` for `i ∉ S`. -/
theorem singleRatio_insert_le_ratio_iff {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {S : Finset N} {i : N}
    (hi : i ∉ S) (hB : 0 < b₀ + ∑ j ∈ S, b j) (hbi : 0 < b i) :
    singleRatio a b₀ b (insert i S) ≤ a i / b i ↔ singleRatio a b₀ b S ≤ a i / b i := by
  have hw : 0 < (b₀ + ∑ j ∈ S, b j) / (b₀ + ∑ j ∈ S, b j + b i) := div_pos hB (add_pos hB hbi)
  rw [← sub_nonneg, ratio_sub_singleRatio_insert hi hB hbi, mul_nonneg_iff_of_pos_left hw,
    sub_nonneg]

/-- Equivalence between `a i / b i < singleRatio a b₀ b (insert i S)` and
`a i / b i < singleRatio a b₀ b S` for `i ∉ S`. -/
theorem ratio_lt_singleRatio_insert_iff {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {S : Finset N} {i : N}
    (hi : i ∉ S) (hB : 0 < b₀ + ∑ j ∈ S, b j) (hbi : 0 < b i) :
    a i / b i < singleRatio a b₀ b (insert i S) ↔ a i / b i < singleRatio a b₀ b S := by
  rw [← not_le, singleRatio_insert_le_ratio_iff hi hB hbi, not_le]

/-- If `a i / b i < singleRatio a b₀ b S` and `i ∉ S`, then the convex combination
`singleRatio a b₀ b (insert i S)` remains strictly above `a i / b i`. -/
theorem ratio_lt_singleRatio_insert_of_lt {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {S : Finset N}
    {i : N} (hi : i ∉ S) (hB : 0 < b₀ + ∑ j ∈ S, b j) (hbi : 0 < b i)
    (hlt : a i / b i < singleRatio a b₀ b S) :
    a i / b i < singleRatio a b₀ b (insert i S) :=
  (ratio_lt_singleRatio_insert_iff hi hB hbi).mpr hlt

/-- If `singleRatio a b₀ b S ≤ a i / b i` and `i ∉ S`, then
`singleRatio a b₀ b (insert i S) ≤ a i / b i`. -/
theorem singleRatio_insert_le_ratio_of_le {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {S : Finset N}
    {i : N} (hi : i ∉ S) (hB : 0 < b₀ + ∑ j ∈ S, b j) (hbi : 0 < b i)
    (hle : singleRatio a b₀ b S ≤ a i / b i) :
    singleRatio a b₀ b (insert i S) ≤ a i / b i :=
  (singleRatio_insert_le_ratio_iff hi hB hbi).mpr hle

/-- If `singleRatio a b₀ b (insert i S) ≤ a i / b i` and `i ∉ S`, then
`singleRatio a b₀ b S ≤ a i / b i`. -/
theorem singleRatio_le_ratio_of_insert_le {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {S : Finset N}
    {i : N} (hi : i ∉ S) (hB : 0 < b₀ + ∑ j ∈ S, b j) (hbi : 0 < b i)
    (hle : singleRatio a b₀ b (insert i S) ≤ a i / b i) :
    singleRatio a b₀ b S ≤ a i / b i :=
  (singleRatio_insert_le_ratio_iff hi hB hbi).mp hle

/-- On a downward-closed family `ℱ`, if `0 < b₀ + ∑ j ∈ S, b j` for all `S ∈ ℱ`, `0 < b i` for
all `i`, and `singleRatio a b₀ b S ≤ a i / b i` whenever `i ∉ S` and `insert i S ∈ ℱ`, then
`singleRatio a b₀ b` is monotone over `ℱ`. -/
theorem singleRatio_isMonotoneOver_of_le_ratio {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ}
    {ℱ : Set (Finset N)} (hℱ : IsLowerSet ℱ)
    (hB : ∀ S ∈ ℱ, 0 < b₀ + ∑ j ∈ S, b j) (hb : ∀ i, 0 < b i)
    (hratio : ∀ ⦃S : Finset N⦄ ⦃i : N⦄, i ∉ S → insert i S ∈ ℱ →
      singleRatio a b₀ b S ≤ a i / b i) :
    IsMonotoneOver (singleRatio a b₀ b) ℱ := by
  rw [isMonotoneOver_iff_insert hℱ]
  intro S i hi hiS
  have hS : S ∈ ℱ := hℱ (Finset.subset_insert i S) hiS
  exact (singleRatio_le_insert_iff hi (hB S hS) (hb i)).mpr (hratio hi hiS)

/-- Direct marginal-return contraction bound for a single ratio: when `0 < b₀`, `∀ i, 0 < b i`,
`singleRatio a b₀ b T ≤ a i / b i` for all `i ∈ S \ T`, and `singleRatio a b₀ b S ≤ a j / b j`
for all `j ∈ T \ S`, the difference `singleRatio a b₀ b T - singleRatio a b₀ b S` is bounded
above by `∑ j ∈ T \ S, marginalReturn (singleRatio a b₀ b) j S` without requiring submodularity
or monotonicity on sets of cardinality beyond `S` and `T`. -/
theorem singleRatio_sub_le_sum_marginalReturn_of_le_ratio
    {a : N → ℝ} {b₀ : ℝ} {b : N → ℝ} {S T : Finset N}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i)
    (hST : ∀ i ∈ S \ T, singleRatio a b₀ b T ≤ a i / b i)
    (hTS : ∀ j ∈ T \ S, singleRatio a b₀ b S ≤ a j / b j) :
    singleRatio a b₀ b T - singleRatio a b₀ b S ≤
      ∑ j ∈ T \ S, marginalReturn (singleRatio a b₀ b) j S := by
  let B : Finset N → ℝ := fun X ↦ b₀ + ∑ i ∈ X, b i
  have hBpos : ∀ X : Finset N, 0 < B X := fun X ↦
    add_pos_of_pos_of_nonneg hb₀ (Finset.sum_nonneg fun i _ ↦ (hb i).le)
  have hsum_a : ∀ X : Finset N, ∑ i ∈ X, a i = singleRatio a b₀ b X * B X := fun X ↦ by
    rw [singleRatio_def]
    exact (div_mul_cancel₀ _ (hBpos X).ne').symm
  -- Step 1: `singleRatio a b₀ b T ≤ singleRatio a b₀ b (S ∪ T)`.
  have hT_le_union : singleRatio a b₀ b T ≤ singleRatio a b₀ b (S ∪ T) := by
    have hunion : T ∪ (S \ T) = S ∪ T := by
      rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]
    have hdisj : Disjoint T (S \ T) := Finset.disjoint_sdiff
    have hsdiff_le : singleRatio a b₀ b T * ∑ i ∈ S \ T, b i ≤ ∑ i ∈ S \ T, a i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ (le_div_iff₀ (hb i)).mp (hST i hi)
    have hBSU : B (S ∪ T) = B T + ∑ i ∈ S \ T, b i := by
      dsimp [B]
      rw [← hunion, Finset.sum_union hdisj, add_assoc]
    have hASU : ∑ i ∈ S ∪ T, a i = ∑ i ∈ T, a i + ∑ i ∈ S \ T, a i := by
      rw [← hunion, Finset.sum_union hdisj]
    rw [singleRatio_def (S := S ∪ T)]
    change singleRatio a b₀ b T ≤ (∑ i ∈ S ∪ T, a i) / B (S ∪ T)
    rw [le_div_iff₀ (hBpos (S ∪ T)), hBSU, mul_add, ← hsum_a T, hASU]
    linarith
  -- Step 2: `singleRatio a b₀ b (S ∪ T) - singleRatio a b₀ b S ≤ ∑ j ∈ T \ S, marginalReturn ...`.
  have hunion_sub_le :
      singleRatio a b₀ b (S ∪ T) - singleRatio a b₀ b S ≤
        ∑ j ∈ T \ S, marginalReturn (singleRatio a b₀ b) j S := by
    have hunion : S ∪ (T \ S) = S ∪ T := Finset.union_sdiff_self_eq_union
    have hdisj : Disjoint S (T \ S) := Finset.disjoint_sdiff
    have hBSU : B (S ∪ T) = B S + ∑ j ∈ T \ S, b j := by
      dsimp [B]
      rw [← hunion, Finset.sum_union hdisj, add_assoc]
    have hASU : ∑ i ∈ S ∪ T, a i = ∑ i ∈ S, a i + ∑ j ∈ T \ S, a j := by
      rw [← hunion, Finset.sum_union hdisj]
    have hlhs : singleRatio a b₀ b (S ∪ T) - singleRatio a b₀ b S =
        ∑ j ∈ T \ S, (a j - singleRatio a b₀ b S * b j) / B (S ∪ T) := by
      have hsum_div :
          ∑ j ∈ T \ S, (a j - singleRatio a b₀ b S * b j) / B (S ∪ T) =
            (∑ j ∈ T \ S, (a j - singleRatio a b₀ b S * b j)) / B (S ∪ T) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      rw [hsum_div, singleRatio_def (S := S ∪ T)]
      change (∑ i ∈ S ∪ T, a i) / B (S ∪ T) - singleRatio a b₀ b S = _
      rw [div_sub' (hBpos (S ∪ T)).ne']
      congr 1
      rw [hASU, hsum_a S, hBSU, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hlhs]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have hnum_nonneg : 0 ≤ a j - singleRatio a b₀ b S * b j :=
      sub_nonneg.mpr ((le_div_iff₀ (hb j)).mp (hTS j hj))
    have hden_pos : 0 < B S + b j := add_pos (hBpos S) (hb j)
    have hden_le : B S + b j ≤ B (S ∪ T) := by
      rw [hBSU]
      linarith [Finset.single_le_sum (fun k _ ↦ (hb k).le) hj]
    have hmarg : marginalReturn (singleRatio a b₀ b) j S =
        (a j - singleRatio a b₀ b S * b j) / (B S + b j) := by
      rw [marginalReturn_def, singleRatio_insert_sub_self hjS (hBpos S) (hb j)]
      have hbi_ne : b j ≠ 0 := (hb j).ne'
      have hden_ne : B S + b j ≠ 0 := hden_pos.ne'
      dsimp [B] at hden_ne ⊢
      field_simp
    rw [hmarg]
    exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  linarith

end ConvexCombo

section GreedyGuarantees
variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]

/-- **Cardinality-Constrained Greedy Approximation for Monotone Multiple-Ratio Objectives**: if
`1 ≤ p`, `0 < b₀ k`, `0 < b k i`, and `singleRatio (a k) (b₀ k) (b k) S ≤ a k i / b k i` for all
`k`, `S ∈ cardFamily p`, and `i : N`, then every greedy trajectory `(seq, out)` of
`multiRatioObj a b₀ b` on `cardFamily p` achieves both the `(1 - (1 - 1 / p) ^ p)` and
`(1 - exp (-1))` approximation factors against any `T ∈ cardFamily p`. -/
theorem multiRatioObj_greedy_approx_of_le_ratio
    {a : M → N → ℝ} {b₀ : M → ℝ} {b : M → N → ℝ} {p : ℕ}
    {seq : ℕ → Finset N} {out T : Finset N}
    (hp : 1 ≤ p) (hb₀ : ∀ k, 0 < b₀ k) (hb : ∀ k i, 0 < b k i)
    (hratio : ∀ k, ∀ S ∈ cardFamily p, ∀ i, singleRatio (a k) (b₀ k) (b k) S ≤ a k i / b k i)
    (hrun : IsGreedyFamilyRun (multiRatioObj a b₀ b) Finset.univ (cardFamily p) seq out)
    (hT : T ∈ cardFamily p) :
    (1 - (1 - 1 / (p : ℝ)) ^ p) * multiRatioObj a b₀ b T ≤ multiRatioObj a b₀ b out ∧
      (1 - Real.exp (-1)) * multiRatioObj a b₀ b T ≤ multiRatioObj a b₀ b out := by
  have hmono_k : ∀ k : M, IsMonotoneOver (singleRatio (a k) (b₀ k) (b k)) (cardFamily p) := by
    intro k
    refine singleRatio_isMonotoneOver_of_le_ratio (isLowerSet_cardFamily p)
      (fun S _ ↦ singleRatio_denom_pos (fun j _ ↦ hb k j) (Or.inl (hb₀ k))) (hb k) ?_
    intro S i _ hiS
    exact hratio k S (isLowerSet_cardFamily p (Finset.subset_insert i S) hiS) i
  have hmono : IsMonotoneOver (multiRatioObj a b₀ b) (cardFamily p) :=
    multiRatioObj_isMonotoneOver hmono_k
  have hcontract : ∀ ⦃S : Finset N⦄, S ⊆ Finset.univ → S.card < p →
      multiRatioObj a b₀ b T - multiRatioObj a b₀ b S ≤
        ∑ x ∈ T \ S, marginalReturn (multiRatioObj a b₀ b) x S := by
    intro S _ hSp
    have hS : S ∈ cardFamily p := mem_cardFamily_iff.mpr hSp.le
    calc
      multiRatioObj a b₀ b T - multiRatioObj a b₀ b S
          = ∑ k : M, (singleRatio (a k) (b₀ k) (b k) T -
              singleRatio (a k) (b₀ k) (b k) S) := by
            simp only [multiRatioObj_def, Finset.sum_sub_distrib]
      _ ≤ ∑ k : M, ∑ j ∈ T \ S, marginalReturn (singleRatio (a k) (b₀ k) (b k)) j S := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact singleRatio_sub_le_sum_marginalReturn_of_le_ratio (hb₀ k) (hb k)
              (fun i _ ↦ hratio k T hT i) (fun j _ ↦ hratio k S hS j)
      _ = ∑ j ∈ T \ S, marginalReturn (multiRatioObj a b₀ b) j S := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact (marginalReturn_sum Finset.univ
              (fun k : M ↦ singleRatio (a k) (b₀ k) (b k)) j S).symm
  rw [cardFamily_eq_univ_subset] at hmono hrun hT
  have happrox := hrun.approx_of_step_contract hp hmono hT hcontract
  simpa only [multiRatioObj_empty, sub_zero] using happrox

/-- Specialization of `multiRatioObj_greedy_approx_of_le_ratio` to the canonical constrained
greedy output `greedyFamilyOut`. -/
theorem multiRatioObj_greedyFamilyOut_approx_of_le_ratio
    {a : M → N → ℝ} {b₀ : M → ℝ} {b : M → N → ℝ} {p : ℕ} {T : Finset N}
    (hp : 1 ≤ p) (hb₀ : ∀ k, 0 < b₀ k) (hb : ∀ k i, 0 < b k i)
    (hratio : ∀ k, ∀ S ∈ cardFamily p, ∀ i, singleRatio (a k) (b₀ k) (b k) S ≤ a k i / b k i)
    (hT : T ∈ cardFamily p) :
    (1 - (1 - 1 / (p : ℝ)) ^ p) * multiRatioObj a b₀ b T ≤
        multiRatioObj a b₀ b
          (greedyFamilyOut (multiRatioObj a b₀ b) Finset.univ (cardFamily p)) ∧
      (1 - Real.exp (-1)) * multiRatioObj a b₀ b T ≤
        multiRatioObj a b₀ b
          (greedyFamilyOut (multiRatioObj a b₀ b) Finset.univ (cardFamily p)) :=
  multiRatioObj_greedy_approx_of_le_ratio hp hb₀ hb hratio
    (greedyFamilyOut_isGreedyFamilyRun _ _ _) hT

/-- **Cardinality-Constrained Greedy Approximation for Submodular Multiple-Ratio Objectives**: if
`1 ≤ p`, `multiRatioObj a b₀ b` is monotone over `cardFamily (2 * p)`, and each ratio
`singleRatio (a k) (b₀ k) (b k)` is submodular over `cardFamily (2 * p)`, then every greedy
trajectory `(seq, out)` on `cardFamily p` achieves both `(1 - (1 - 1 / p) ^ p)` and
`(1 - exp (-1))` against every `T ∈ cardFamily p`. -/
theorem multiRatioObj_greedy_approx_of_isSubmodularOver
    {a : M → N → ℝ} {b₀ : M → ℝ} {b : M → N → ℝ} {p : ℕ}
    {seq : ℕ → Finset N} {out T : Finset N}
    (hp : 1 ≤ p)
    (hmono : IsMonotoneOver (multiRatioObj a b₀ b) (cardFamily (2 * p)))
    (hsub : ∀ k : M, IsSubmodularOver (singleRatio (a k) (b₀ k) (b k)) (cardFamily (2 * p)))
    (hrun : IsGreedyFamilyRun (multiRatioObj a b₀ b) Finset.univ (cardFamily p) seq out)
    (hT : T ∈ cardFamily p) :
    (1 - (1 - 1 / (p : ℝ)) ^ p) * multiRatioObj a b₀ b T ≤ multiRatioObj a b₀ b out ∧
      (1 - Real.exp (-1)) * multiRatioObj a b₀ b T ≤ multiRatioObj a b₀ b out := by
  have hsub_sum : IsSubmodularOver (multiRatioObj a b₀ b) (cardFamily (2 * p)) :=
    multiRatioObj_isSubmodularOver hsub
  rw [cardFamily_eq_univ_subset] at hmono hsub_sum hrun hT
  exact hrun.approx_of_isSubmodularOver_of_nonneg hp (by simp) hmono hsub_sum hT

/-- Specialization of `multiRatioObj_greedy_approx_of_isSubmodularOver` to `greedyFamilyOut`. -/
theorem multiRatioObj_greedyFamilyOut_approx_of_isSubmodularOver
    {a : M → N → ℝ} {b₀ : M → ℝ} {b : M → N → ℝ} {p : ℕ} {T : Finset N}
    (hp : 1 ≤ p)
    (hmono : IsMonotoneOver (multiRatioObj a b₀ b) (cardFamily (2 * p)))
    (hsub : ∀ k : M, IsSubmodularOver (singleRatio (a k) (b₀ k) (b k)) (cardFamily (2 * p)))
    (hT : T ∈ cardFamily p) :
    (1 - (1 - 1 / (p : ℝ)) ^ p) * multiRatioObj a b₀ b T ≤
        multiRatioObj a b₀ b
          (greedyFamilyOut (multiRatioObj a b₀ b) Finset.univ (cardFamily p)) ∧
      (1 - Real.exp (-1)) * multiRatioObj a b₀ b T ≤
        multiRatioObj a b₀ b
          (greedyFamilyOut (multiRatioObj a b₀ b) Finset.univ (cardFamily p)) :=
  multiRatioObj_greedy_approx_of_isSubmodularOver hp hmono hsub
    (greedyFamilyOut_isGreedyFamilyRun _ _ _) hT

end GreedyGuarantees

/-! ### Concrete two-ratio witness on `Fin 3` -/

section Witness

/-- Concrete non-degenerate two-ratio fractional 0–1 instance on `Fin 3` with cardinality cap
`p = 2` jointly inhabiting all hypotheses of `multiRatioObj_greedyFamilyOut_approx_of_le_ratio`
with strictly positive objective values. -/
theorem exists_two_ratio_greedyFamilyOut_fin_three :
    ∃ (a : Fin 2 → Fin 3 → ℝ) (b₀ : Fin 2 → ℝ) (b : Fin 2 → Fin 3 → ℝ),
      (∀ k, 0 < b₀ k) ∧
        (∀ k i, 0 < b k i) ∧
        (∀ k, ∀ S ∈ cardFamily 2, ∀ i, singleRatio (a k) (b₀ k) (b k) S ≤ a k i / b k i) ∧
        0 < multiRatioObj a b₀ b ({0, 1} : Finset (Fin 3)) ∧
        (1 - Real.exp (-1)) * multiRatioObj a b₀ b ({0, 1} : Finset (Fin 3)) ≤
          multiRatioObj a b₀ b
            (greedyFamilyOut (multiRatioObj a b₀ b) Finset.univ (cardFamily 2)) := by
  let a : Fin 2 → Fin 3 → ℝ := fun k _ ↦ if k = 0 then 2 else 3
  let b₀ : Fin 2 → ℝ := fun _ ↦ 2
  let b : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1
  have hb₀ : ∀ k, 0 < b₀ k := fun _ ↦ by norm_num [b₀]
  have hb : ∀ k i, 0 < b k i := fun _ _ ↦ by norm_num [b]
  have hratio : ∀ k, ∀ S ∈ cardFamily 2, ∀ i,
      singleRatio (a k) (b₀ k) (b k) S ≤ a k i / b k i := by
    intro k S _ i
    let c : ℝ := if k = 0 then 2 else 3
    have hc : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
    have ha_eq : ∀ j, a k j = c := fun _ ↦ rfl
    have hden_pos : (0 : ℝ) < 2 + (S.card : ℝ) := by positivity
    rw [singleRatio_def]
    have hsum_a : ∑ j ∈ S, a k j = (S.card : ℝ) * c := by
      simp [ha_eq]
    have hsum_b : ∑ j ∈ S, b k j = (S.card : ℝ) := by simp [b]
    rw [hsum_a, hsum_b, ha_eq i]
    dsimp [b₀, b]
    rw [div_one, div_le_iff₀ hden_pos]
    nlinarith
  have hT : ({0, 1} : Finset (Fin 3)) ∈ cardFamily 2 := by
    rw [mem_cardFamily_iff]
    decide
  have hpos : 0 < multiRatioObj a b₀ b ({0, 1} : Finset (Fin 3)) := by
    rw [multiRatioObj_def, Fin.sum_univ_two, singleRatio_def, singleRatio_def]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [a, b₀, b]
  refine ⟨a, b₀, b, hb₀, hb, hratio, hpos, ?_⟩
  exact (multiRatioObj_greedyFamilyOut_approx_of_le_ratio (p := 2) (by norm_num)
    hb₀ hb hratio hT).2

end Witness

end Papers.arxiv_2012_07235
