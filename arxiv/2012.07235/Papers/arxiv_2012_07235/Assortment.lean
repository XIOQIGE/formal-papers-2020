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

public import Papers.arxiv_2012_07235.Submodularity
public import PaperLib.Optimization.Combinatorial.Greedy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Assortment Optimization under Multinomial and Mixed Multinomial Logit Choice Models

Assortment optimization under the multinomial logit (MNL) and mixed multinomial logit (MMNL)
choice models formulated as single-ratio and multiple-ratio fractional 0–1 programs:

1. **MNL and MMNL choice and revenue functions**: `mnlChoiceProb`, `mnlPurchaseProb`, `mnlRevenue`,
   `mmnlRevenue`, reductions to `singleRatio` and `multiRatioObj`, choice regularity, purchase
   monotonicity, and closure under `IsMonotoneOver` and `IsSubmodularOver`.
2. **Cannibalization and revenue spread**: `mnlRevenue_isSubmodularOver_of_isMonotoneOver`,
   `mnlRevenue_isMonotoneOver_univ_iff`, `mnlRevenue_isMonotoneOver_and_isSubmodularOver_univ_iff`,
   `dispersion_odds_iff_mul_le`, `mnlRevenue_monotone_submodular_of_mul_purchaseProb_le`, and
   `mnlRevenue_monotone_submodular_of_dispersion_odds`.
3. **Revenue-ordered assortments, greedy bounds, and value-conscious customers**:
   `IsRevenueOrdered`, `mmnlRevenue_revenueOrdered_approx`, `mmnlRevenue_chainPrefix_approx`,
   `maxPurchaseProb`, `mmnlRevenue_greedy_approx_of_ratio`, `IsValueConscious`, prefix dominance
   and optimality, greedy trajectory alignment and optimality, the non-monotone terminal-output
   counterexample (`counterexample_valueConscious_greedyOut_not_optimal`), and a two-segment
   three-product MMNL witness (`exists_mmnl_assortment_greedy_witness`).

## Main declarations

* `Papers.arxiv_2012_07235.mnlChoiceProb`, `Papers.arxiv_2012_07235.mnlPurchaseProb`,
  `Papers.arxiv_2012_07235.mnlRevenue`, `Papers.arxiv_2012_07235.mmnlRevenue`,
  `Papers.arxiv_2012_07235.mmnlRevenue_isSubmodularOver`.
* `Papers.arxiv_2012_07235.mnlRevenue_isSubmodularOver_of_isMonotoneOver`,
  `Papers.arxiv_2012_07235.mnlRevenue_isMonotoneOver_univ_iff`,
  `Papers.arxiv_2012_07235.dispersion_odds_iff_mul_le`,
  `Papers.arxiv_2012_07235.mnlRevenue_monotone_submodular_of_dispersion_odds`.
* `Papers.arxiv_2012_07235.IsRevenueOrdered`,
  `Papers.arxiv_2012_07235.mmnlRevenue_revenueOrdered_approx`,
  `Papers.arxiv_2012_07235.maxPurchaseProb`,
  `Papers.arxiv_2012_07235.mmnlRevenue_greedy_approx_of_ratio`,
  `Papers.arxiv_2012_07235.IsValueConscious`,
  `Papers.arxiv_2012_07235.mmnlRevenue_le_chainPrefix_of_isValueConscious`,
  `Papers.arxiv_2012_07235.mmnlRevenue_chainPrefix_isGreedyFamilyRun_of_isValueConscious`,
  `Papers.arxiv_2012_07235.mmnlRevenue_greedy_optimal_of_strict_valueConscious`,
  `Papers.arxiv_2012_07235.counterexample_valueConscious_greedyOut_not_optimal`,
  `Papers.arxiv_2012_07235.exists_mmnl_assortment_greedy_witness`.

## Source correspondence

* `0-1fractional_programming-FINAL.tex` (`arXiv:2012.07235v1`, `2020-12-13`, Section 4.1):
  * Eq. (8): `mnlChoiceProb`, `mnlPurchaseProb`, `mnlRevenue`, `mmnlRevenue`,
    `mnlRevenue_eq_singleRatio`, `mmnlRevenue_eq_multiRatioObj`, `mmnlRevenue_isSubmodularOver`.
  * Section 4.1.1 (Corollaries 3–4):
    `mnlRevenue_isSubmodularOver_of_isMonotoneOver`, `mnlRevenue_isMonotoneOver_univ_iff`,
    `mnlRevenue_isMonotoneOver_and_isSubmodularOver_univ_iff`.
  * Section 4.1.2 (Proposition 4, Eq. (9)): `dispersion_odds_iff_mul_le`,
    `mnlRevenue_monotone_submodular_of_mul_purchaseProb_le`,
    `mnlRevenue_monotone_submodular_of_dispersion_odds`.
  * Section 4.1.3 (Proposition 5, Eq. (10), Proposition 6, value-conscious customers):
    `IsRevenueOrdered`, `mmnlRevenue_revenueOrdered_approx`,
    `mmnlRevenue_chainPrefix_approx`, `maxPurchaseProb`, `mmnlRevenue_greedy_approx_of_ratio`,
    `mmnlRevenue_greedyFamilyOut_approx_of_ratio`, `IsValueConscious`,
    `mmnlRevenue_le_chainPrefix_of_isValueConscious`,
    `mmnlRevenue_exists_chainPrefix_optimal_univ_of_isValueConscious`,
    `mmnlRevenue_exists_chainPrefix_optimal_cardFamily_of_isValueConscious`,
    `mmnlRevenue_chainPrefix_isGreedyFamilyRun_of_isValueConscious`,
    `mmnlRevenue_greedy_optimal_of_strict_valueConscious`,
    `counterexample_valueConscious_greedyOut_not_optimal`.

## Formalization notes

Statement discrepancy in Section 4.1.3 of `arXiv:2012.07235v1` (lines 418–419; see also
`Papers/arxiv_2012_07235/README.md`): under `IsValueConscious`, revenue-ordered prefixes
`chainPrefix σ k` are unconditionally optimal and form the exact trajectory of Algorithm 1, so the
best iterate along the trajectory is optimal
(`mmnlRevenue_chainPrefix_isGreedyFamilyRun_of_isValueConscious`). However, Step 3 of Algorithm 1
adds elements while `A ≠ ∅` without stopping on negative marginal returns; when `mmnlRevenue` is
not monotone on `cardFamily q`, the terminal set of size `min(q, |N|)` can underperform an earlier
prefix (`counterexample_valueConscious_greedyOut_not_optimal`). Adding `IsMonotoneOver` yields
terminal optimality (`mmnlRevenue_greedy_optimal_of_strict_valueConscious`).
-/

public section
namespace Papers.arxiv_2012_07235

/-! ### Section 4.1: MNL and MMNL choice and expected-revenue functions -/

section MNL
variable {N : Type*}

/-- Multinomial logit (MNL) probability `q(i, S; v)` of choosing `i` from assortment `S`. -/
@[expose] noncomputable def mnlChoiceProb (v₀ : ℝ) (v : N → ℝ) (S : Finset N) (i : N) : ℝ := by
  classical exact if i ∈ S then v i / (v₀ + ∑ j ∈ S, v j) else 0
theorem mnlChoiceProb_def [DecidableEq N] (v₀ : ℝ) (v : N → ℝ) (S : Finset N) (i : N) :
    mnlChoiceProb v₀ v S i = if i ∈ S then v i / (v₀ + ∑ j ∈ S, v j) else 0 := by
  dsimp [mnlChoiceProb]; split_ifs <;> rfl
/-- For `i ∈ S`, `mnlChoiceProb v₀ v S i` evaluates to `v i / (v₀ + ∑ j ∈ S, v j)`. -/
theorem mnlChoiceProb_of_mem (v₀ : ℝ) (v : N → ℝ) {S : Finset N} {i : N} (hi : i ∈ S) :
    mnlChoiceProb v₀ v S i = v i / (v₀ + ∑ j ∈ S, v j) := by
  classical simp only [mnlChoiceProb_def, hi, ↓reduceIte]
@[simp, grind =] theorem mnlChoiceProb_of_notMem (v₀ : ℝ) (v : N → ℝ) {S : Finset N} {i : N}
    (hi : i ∉ S) : mnlChoiceProb v₀ v S i = 0 := by
  classical simp only [mnlChoiceProb_def, hi, ↓reduceIte]
/-- Under `0 ≤ v₀` and `0 ≤ v j` on `S`, every MNL choice probability is nonnegative. -/
theorem mnlChoiceProb_nonneg {v₀ : ℝ} {v : N → ℝ} {S : Finset N} {i : N}
    (hv₀ : 0 ≤ v₀) (hv : ∀ j ∈ S, 0 ≤ v j) : 0 ≤ mnlChoiceProb v₀ v S i := by
  by_cases hi : i ∈ S
  · rw [mnlChoiceProb_of_mem v₀ v hi]
    exact div_nonneg (hv i hi) (add_nonneg hv₀ (Finset.sum_nonneg hv))
  · rw [mnlChoiceProb_of_notMem v₀ v hi]
/-- Regularity of MNL choice probabilities under competitor removal (`U ⊆ T`, `i ∈ U`). -/
theorem mnlChoiceProb_le_of_subset {v₀ : ℝ} {v : N → ℝ} {U T : Finset N} {i : N}
    (hv₀ : 0 < v₀) (hv : ∀ j ∈ T, 0 ≤ v j) (hUT : U ⊆ T) (hi : i ∈ U) :
    mnlChoiceProb v₀ v T i ≤ mnlChoiceProb v₀ v U i := by
  rw [mnlChoiceProb_of_mem v₀ v (hUT hi), mnlChoiceProb_of_mem v₀ v hi]
  have hdenU := add_pos_of_pos_of_nonneg hv₀ (Finset.sum_nonneg fun j hj ↦ hv j (hUT hj))
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hUT fun j hj _ ↦ hv j hj
  exact div_le_div_of_nonneg_left (hv i (hUT hi)) hdenU (by linarith)

/-- Total assortment purchase probability `q(S; v) = ∑ i ∈ S, q(i, S; v)` under the MNL model. -/
@[expose] noncomputable def mnlPurchaseProb (v₀ : ℝ) (v : N → ℝ) (S : Finset N) : ℝ :=
  ∑ i ∈ S, mnlChoiceProb v₀ v S i
theorem mnlPurchaseProb_def (v₀ : ℝ) (v : N → ℝ) (S : Finset N) :
    mnlPurchaseProb v₀ v S = ∑ i ∈ S, mnlChoiceProb v₀ v S i := rfl
@[simp, grind =] theorem mnlPurchaseProb_empty (v₀ : ℝ) (v : N → ℝ) :
    mnlPurchaseProb v₀ v ∅ = 0 := by simp [mnlPurchaseProb_def]
/-- `mnlPurchaseProb v₀ v S` coincides with `singleRatio v v₀ v S`. -/
theorem mnlPurchaseProb_eq_singleRatio (v₀ : ℝ) (v : N → ℝ) (S : Finset N) :
    mnlPurchaseProb v₀ v S = singleRatio v v₀ v S := by
  rw [mnlPurchaseProb_def, singleRatio_def]; simp only [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [mnlChoiceProb_of_mem v₀ v hi, div_eq_mul_inv]
/-- Under `0 ≤ v₀` and `0 ≤ v i` on `S`, `0 ≤ mnlPurchaseProb v₀ v S`. -/
theorem mnlPurchaseProb_nonneg {v₀ : ℝ} {v : N → ℝ} {S : Finset N}
    (hv₀ : 0 ≤ v₀) (hv : ∀ i ∈ S, 0 ≤ v i) : 0 ≤ mnlPurchaseProb v₀ v S := by
  rw [mnlPurchaseProb_eq_singleRatio]; exact singleRatio_nonneg hv hv₀ hv
/-- Under `0 < v₀` and `0 < v i` for all `i`, `1 - q(S; v) = v₀ / (v₀ + ∑ i ∈ S, v i)`. -/
theorem one_sub_mnlPurchaseProb {v₀ : ℝ} {v : N → ℝ} (hv₀ : 0 < v₀) (hv : ∀ i, 0 < v i)
    (S : Finset N) : 1 - mnlPurchaseProb v₀ v S = v₀ / (v₀ + ∑ i ∈ S, v i) := by
  have hden := (singleRatio_denom_pos (S := S) (fun i _ ↦ hv i) (Or.inl hv₀)).ne'
  rw [mnlPurchaseProb_eq_singleRatio, singleRatio_def]; field_simp; ring
/-- Under `0 < v₀` and `0 < v i` for all `i`, `mnlPurchaseProb v₀ v S < 1`. -/
theorem mnlPurchaseProb_lt_one {v₀ : ℝ} {v : N → ℝ} (hv₀ : 0 < v₀) (hv : ∀ i, 0 < v i)
    (S : Finset N) : mnlPurchaseProb v₀ v S < 1 := by
  have hpos := div_pos hv₀ (singleRatio_denom_pos (S := S) (fun i _ ↦ hv i) (Or.inl hv₀))
  linarith [one_sub_mnlPurchaseProb hv₀ hv S]
/-- For any nonempty assortment `S` under `0 < v₀` and `0 < v i`, `0 < mnlPurchaseProb v₀ v S`. -/
theorem mnlPurchaseProb_pos_of_nonempty {v₀ : ℝ} {v : N → ℝ} {S : Finset N}
    (hv₀ : 0 < v₀) (hv : ∀ i, 0 < v i) (hS : S.Nonempty) : 0 < mnlPurchaseProb v₀ v S := by
  rw [mnlPurchaseProb_eq_singleRatio, singleRatio_def]
  exact div_pos (Finset.sum_pos (fun i _ ↦ hv i) hS)
    (singleRatio_denom_pos (fun i _ ↦ hv i) (Or.inl hv₀))
/-- Total MNL purchase probability `mnlPurchaseProb v₀ v` is monotone under assortment inclusion. -/
theorem mnlPurchaseProb_mono {v₀ : ℝ} {v : N → ℝ} (hv₀ : 0 < v₀) (hv : ∀ i, 0 < v i) :
    Monotone (mnlPurchaseProb v₀ v) := fun S T hST ↦ by
  have hdenS : 0 < v₀ + ∑ i ∈ S, v i := singleRatio_denom_pos (fun i _ ↦ hv i) (Or.inl hv₀)
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ (hv i).le
  have hdiv : v₀ / (v₀ + ∑ i ∈ T, v i) ≤ v₀ / (v₀ + ∑ i ∈ S, v i) :=
    div_le_div_of_nonneg_left hv₀.le hdenS (by linarith)
  linarith [one_sub_mnlPurchaseProb hv₀ hv S, one_sub_mnlPurchaseProb hv₀ hv T]

/-- Expected revenue `r(S; v) = ∑ i ∈ S, r_i q(i, S; v)` under the single-segment MNL model. -/
@[expose] noncomputable def mnlRevenue (r : N → ℝ) (v₀ : ℝ) (v : N → ℝ) (S : Finset N) : ℝ :=
  ∑ i ∈ S, r i * mnlChoiceProb v₀ v S i
theorem mnlRevenue_def (r : N → ℝ) (v₀ : ℝ) (v : N → ℝ) (S : Finset N) :
    mnlRevenue r v₀ v S = ∑ i ∈ S, r i * mnlChoiceProb v₀ v S i := rfl
@[simp, grind =] theorem mnlRevenue_empty (r : N → ℝ) (v₀ : ℝ) (v : N → ℝ) :
    mnlRevenue r v₀ v ∅ = 0 := by simp [mnlRevenue_def]
/-- `mnlRevenue r v₀ v S` coincides with `singleRatio (fun i ↦ r i * v i) v₀ v S`. -/
theorem mnlRevenue_eq_singleRatio (r : N → ℝ) (v₀ : ℝ) (v : N → ℝ) (S : Finset N) :
    mnlRevenue r v₀ v S = singleRatio (fun i ↦ r i * v i) v₀ v S := by
  rw [mnlRevenue_def, singleRatio_def]; simp only [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [mnlChoiceProb_of_mem v₀ v hi, div_eq_mul_inv, mul_assoc]
/-- Under nonnegative revenues and preference weights on `S`, `0 ≤ mnlRevenue r v₀ v S`. -/
theorem mnlRevenue_nonneg {r : N → ℝ} {v₀ : ℝ} {v : N → ℝ} {S : Finset N}
    (hr : ∀ i ∈ S, 0 ≤ r i) (hv₀ : 0 ≤ v₀) (hv : ∀ i ∈ S, 0 ≤ v i) : 0 ≤ mnlRevenue r v₀ v S :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hr i hi) (mnlChoiceProb_nonneg hv₀ hv)
/-- Upper bound `r(S; v) ≤ r_max * q(S; v)` on a nonempty finite product universe `N`. -/
theorem mnlRevenue_le_sup_mul_purchaseProb [Fintype N] {r : N → ℝ} {v₀ : ℝ} {v : N → ℝ}
    (hN : (Finset.univ : Finset N).Nonempty) (hv₀ : 0 ≤ v₀) (hv : ∀ i, 0 ≤ v i) (S : Finset N) :
    mnlRevenue r v₀ v S ≤ Finset.univ.sup' hN r * mnlPurchaseProb v₀ v S := by
  rw [mnlRevenue_def, mnlPurchaseProb_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (Finset.le_sup' r (Finset.mem_univ i)) (mnlChoiceProb_nonneg hv₀ fun j _ ↦ hv j)
/-- Under `0 ≤ r i`, `0 < v₀`, and `0 < v i`, `mnlRevenue r v₀ v S ≤ Finset.univ.sup' hN r`. -/
theorem mnlRevenue_le_sup [Fintype N] {r : N → ℝ} {v₀ : ℝ} {v : N → ℝ}
    (hN : (Finset.univ : Finset N).Nonempty) (hr : ∀ i, 0 ≤ r i)
    (hv₀ : 0 < v₀) (hv : ∀ i, 0 < v i) (S : Finset N) :
    mnlRevenue r v₀ v S ≤ Finset.univ.sup' hN r := by
  obtain ⟨i₀, hi₀⟩ := id hN
  have hrmax : 0 ≤ Finset.univ.sup' hN r := (hr i₀).trans (Finset.le_sup' r hi₀)
  exact (mnlRevenue_le_sup_mul_purchaseProb hN hv₀.le (fun i ↦ (hv i).le) S).trans
    (mul_le_of_le_one_right hrmax (mnlPurchaseProb_lt_one hv₀ hv S).le)
end MNL

section MMNL
variable {M N : Type*} [Fintype M]

/-- Expected revenue `∑ k : M, p k * r(S; v^k)` under the mixed multinomial logit (MMNL) model. -/
@[expose] noncomputable def mmnlRevenue (p : M → ℝ) (r : N → ℝ) (v₀ : M → ℝ) (v : M → N → ℝ)
    (S : Finset N) : ℝ := ∑ k : M, p k * mnlRevenue r (v₀ k) (v k) S
theorem mmnlRevenue_def (p : M → ℝ) (r : N → ℝ) (v₀ : M → ℝ) (v : M → N → ℝ) (S : Finset N) :
    mmnlRevenue p r v₀ v S = ∑ k : M, p k * mnlRevenue r (v₀ k) (v k) S := rfl
@[simp, grind =] theorem mmnlRevenue_empty (p : M → ℝ) (r : N → ℝ) (v₀ : M → ℝ) (v : M → N → ℝ) :
    mmnlRevenue p r v₀ v ∅ = 0 := by simp [mmnlRevenue_def]

/-- Reduction of `mmnlRevenue` to `multiRatioObj` with `a_{ki} = p_k r_i v_{ki}`. -/
theorem mmnlRevenue_eq_multiRatioObj (p : M → ℝ) (r : N → ℝ) (v₀ : M → ℝ) (v : M → N → ℝ)
    (S : Finset N) :
    mmnlRevenue p r v₀ v S = multiRatioObj (fun k i ↦ p k * r i * v k i) v₀ v S := by
  rw [mmnlRevenue_def, multiRatioObj_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mnlRevenue_eq_singleRatio, singleRatio_def, singleRatio_def, mul_div_assoc', Finset.mul_sum]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Under nonnegative segment weights, revenues, and preference weights, `0 ≤ mmnlRevenue`. -/
theorem mmnlRevenue_nonneg {p : M → ℝ} {r : N → ℝ} {v₀ : M → ℝ} {v : M → N → ℝ} {S : Finset N}
    (hp : ∀ k, 0 ≤ p k) (hr : ∀ i ∈ S, 0 ≤ r i)
    (hv₀ : ∀ k, 0 ≤ v₀ k) (hv : ∀ k, ∀ i ∈ S, 0 ≤ v k i) : 0 ≤ mmnlRevenue p r v₀ v S :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (mnlRevenue_nonneg hr (hv₀ k) (hv k))

/-- Nonnegative segment weights preserve `IsMonotoneOver` from `mnlRevenue` to `mmnlRevenue`. -/
theorem mmnlRevenue_isMonotoneOver {p : M → ℝ} {r : N → ℝ} {v₀ : M → ℝ} {v : M → N → ℝ}
    {ℱ : Set (Finset N)} (hp : ∀ k, 0 ≤ p k)
    (hmono : ∀ k, IsMonotoneOver (mnlRevenue r (v₀ k) (v k)) ℱ) :
    IsMonotoneOver (mmnlRevenue p r v₀ v) ℱ :=
  IsMonotoneOver.sum fun k _ ↦ (hmono k).smul (hp k)

/-- Nonnegative segment weights preserve `IsSubmodularOver` from `mnlRevenue` to `mmnlRevenue`. -/
theorem mmnlRevenue_isSubmodularOver [DecidableEq N] {p : M → ℝ} {r : N → ℝ} {v₀ : M → ℝ}
    {v : M → N → ℝ} {ℱ : Set (Finset N)} (hp : ∀ k, 0 ≤ p k)
    (hsub : ∀ k, IsSubmodularOver (mnlRevenue r (v₀ k) (v k)) ℱ) :
    IsSubmodularOver (mmnlRevenue p r v₀ v) ℱ :=
  IsSubmodularOver.sum fun k _ ↦ (hsub k).smul (hp k)

end MMNL

/-! ### Section 4.1.1: Cannibalization and submodularity -/

section Cannibalization
variable {N : Type*}

/-- Limited cannibalization implies submodularity: on any downward-closed family `ℱ` with `0 < v₀`
and `0 < v i` for all `i`, monotonicity of `mnlRevenue r v₀ v` over `ℱ` implies submodularity. -/
theorem mnlRevenue_isSubmodularOver_of_isMonotoneOver [DecidableEq N]
    {r : N → ℝ} {v₀ : ℝ} {v : N → ℝ} {ℱ : Set (Finset N)} (hv₀ : 0 < v₀) (hv : ∀ i, 0 < v i)
    (hℱ : IsLowerSet ℱ) (hmono : IsMonotoneOver (mnlRevenue r v₀ v) ℱ) :
    IsSubmodularOver (mnlRevenue r v₀ v) ℱ := by
  have heq := funext (mnlRevenue_eq_singleRatio r v₀ v); rw [heq] at hmono ⊢
  exact singleRatio_isSubmodularOver_of_isMonotoneOver
    (fun S _ ↦ singleRatio_denom_pos (fun i _ ↦ hv i) (Or.inl hv₀)) hv hℱ hmono
/-- On a nonempty finite product set `N` with `0 < v₀` and `0 < v i`, `mnlRevenue r v₀ v` is
monotone over `Set.univ` iff `mnlRevenue r v₀ v Finset.univ ≤ Finset.univ.inf' hN r`. -/
theorem mnlRevenue_isMonotoneOver_univ_iff [Fintype N] {r : N → ℝ} {v₀ : ℝ} {v : N → ℝ}
    (hN : (Finset.univ : Finset N).Nonempty) (hv₀ : 0 < v₀) (hv : ∀ i, 0 < v i) :
    IsMonotoneOver (mnlRevenue r v₀ v) Set.univ ↔
      mnlRevenue r v₀ v Finset.univ ≤ Finset.univ.inf' hN r := by
  have heq := funext (mnlRevenue_eq_singleRatio r v₀ v)
  have hrat : (fun i ↦ r i * v i / v i) = r := funext fun i ↦ mul_div_cancel_right₀ (r i) (hv i).ne'
  rw [heq, singleRatio_isMonotoneOver_univ_iff hN hv₀ hv, hrat]
/-- On a nonempty finite product set `N` with `0 < v₀` and `0 < v i`, `mnlRevenue r v₀ v` is both
monotone and submodular over `Set.univ` iff `mnlRevenue r v₀ v Finset.univ ≤ r_min`. -/
theorem mnlRevenue_isMonotoneOver_and_isSubmodularOver_univ_iff [Fintype N] [DecidableEq N]
    {r : N → ℝ} {v₀ : ℝ} {v : N → ℝ} (hN : (Finset.univ : Finset N).Nonempty)
    (hv₀ : 0 < v₀) (hv : ∀ i, 0 < v i) :
    (IsMonotoneOver (mnlRevenue r v₀ v) Set.univ ∧ IsSubmodularOver (mnlRevenue r v₀ v) Set.univ) ↔
      mnlRevenue r v₀ v Finset.univ ≤ Finset.univ.inf' hN r := by
  rw [← mnlRevenue_isMonotoneOver_univ_iff hN hv₀ hv]
  exact ⟨fun h ↦ h.1, fun hmono ↦ ⟨hmono,
    mnlRevenue_isSubmodularOver_of_isMonotoneOver hv₀ hv (fun _ _ _ _ ↦ Set.mem_univ _) hmono⟩⟩
end Cannibalization

/-! ### Section 4.1.2: Revenue spread, no-purchase odds, and submodularity -/

section Dispersion
variable {N : Type*} [Fintype N]

/-- For nonempty `S` under positive preference weights and revenues,
`(r_max - r_min) / r_min ≤ (1 - q(S; v)) / q(S; v)` is equivalent to `r_max * q(S; v) ≤ r_min`. -/
theorem dispersion_odds_iff_mul_le {r : N → ℝ} {v₀ : ℝ} {v : N → ℝ} {S : Finset N}
    (hN : (Finset.univ : Finset N).Nonempty) (hv₀ : 0 < v₀) (hv : ∀ i, 0 < v i)
    (hr : ∀ i, 0 < r i) (hS : S.Nonempty) :
    (Finset.univ.sup' hN r - Finset.univ.inf' hN r) / Finset.univ.inf' hN r ≤
        (1 - mnlPurchaseProb v₀ v S) / mnlPurchaseProb v₀ v S ↔
      Finset.univ.sup' hN r * mnlPurchaseProb v₀ v S ≤ Finset.univ.inf' hN r := by
  have hrmin : 0 < Finset.univ.inf' hN r := (Finset.lt_inf'_iff hN).mpr fun i _ ↦ hr i
  have hq : 0 < mnlPurchaseProb v₀ v S := mnlPurchaseProb_pos_of_nonempty hv₀ hv hS
  rw [div_le_div_iff₀ hrmin hq]; constructor <;> intro h <;> linarith
/-- Product-form revenue-dispersion criterion: if `0 < v₀`, `0 < v i`, `IsLowerSet ℱ`, and
`r_max * q(S; v) ≤ r_min` for all `S ∈ ℱ`, then `mnlRevenue r v₀ v` is monotone and submodular. -/
theorem mnlRevenue_monotone_submodular_of_mul_purchaseProb_le [DecidableEq N]
    {r : N → ℝ} {v₀ : ℝ} {v : N → ℝ} {ℱ : Set (Finset N)}
    (hN : (Finset.univ : Finset N).Nonempty) (hv₀ : 0 < v₀) (hv : ∀ i, 0 < v i) (hℱ : IsLowerSet ℱ)
    (hmul : ∀ S ∈ ℱ, Finset.univ.sup' hN r * mnlPurchaseProb v₀ v S ≤ Finset.univ.inf' hN r) :
    IsMonotoneOver (mnlRevenue r v₀ v) ℱ ∧ IsSubmodularOver (mnlRevenue r v₀ v) ℱ := by
  have heq := funext (mnlRevenue_eq_singleRatio r v₀ v)
  have hA1 : ∀ S ∈ ℱ, 0 < v₀ + ∑ i ∈ S, v i := fun S _ ↦
    singleRatio_denom_pos (fun i _ ↦ hv i) (Or.inl hv₀)
  have hle : ∀ S ∈ ℱ, ∀ j : N, singleRatio (fun i ↦ r i * v i) v₀ v S ≤ r j * v j / v j := by
    intro S hS j; rw [← mnlRevenue_eq_singleRatio, mul_div_cancel_right₀ (r j) (hv j).ne']
    exact (mnlRevenue_le_sup_mul_purchaseProb hN hv₀.le (fun i ↦ (hv i).le) S).trans
      ((hmul S hS).trans (Finset.inf'_le r (Finset.mem_univ j)))
  have hmono : IsMonotoneOver (mnlRevenue r v₀ v) ℱ := by
    rw [heq]; exact singleRatio_isMonotoneOver_of_max_le_min hA1 hv hℱ hle
  exact ⟨hmono, mnlRevenue_isSubmodularOver_of_isMonotoneOver hv₀ hv hℱ hmono⟩
/-- Odds-form revenue-dispersion criterion: if `0 < v₀`, `0 < v i`, `0 < r i`, `IsLowerSet ℱ`, and
`(r_max - r_min) / r_min ≤ (1 - q(S; v)) / q(S; v)` on nonempty `S ∈ ℱ`, then `mnlRevenue r v₀ v`
is monotone and submodular over `ℱ`. -/
theorem mnlRevenue_monotone_submodular_of_dispersion_odds [DecidableEq N]
    {r : N → ℝ} {v₀ : ℝ} {v : N → ℝ} {ℱ : Set (Finset N)}
    (hN : (Finset.univ : Finset N).Nonempty) (hv₀ : 0 < v₀) (hv : ∀ i, 0 < v i)
    (hr : ∀ i, 0 < r i) (hℱ : IsLowerSet ℱ)
    (hodds : ∀ S ∈ ℱ, S.Nonempty →
      (Finset.univ.sup' hN r - Finset.univ.inf' hN r) / Finset.univ.inf' hN r ≤
        (1 - mnlPurchaseProb v₀ v S) / mnlPurchaseProb v₀ v S) :
    IsMonotoneOver (mnlRevenue r v₀ v) ℱ ∧ IsSubmodularOver (mnlRevenue r v₀ v) ℱ := by
  refine mnlRevenue_monotone_submodular_of_mul_purchaseProb_le hN hv₀ hv hℱ fun S hS ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [mnlPurchaseProb_empty, mul_zero]; exact ((Finset.lt_inf'_iff hN).mpr fun i _ ↦ hr i).le
  · exact (dispersion_odds_iff_mul_le hN hv₀ hv hr hne).mp (hodds S hS hne)
end Dispersion

/-! ### Section 4.1.3: Revenue-ordered assortments, greedy bounds, and value-conscious customers -/

section RevenueOrdered

/-- An assortment `R : Finset N` is threshold revenue-ordered for `r : N → ℝ` if `R = {i | t ≤ r i}`
for some threshold `t : ℝ`. -/
@[expose] def IsRevenueOrdered {N : Type*} (r : N → ℝ) (R : Finset N) : Prop :=
  ∃ t : ℝ, ∀ i : N, i ∈ R ↔ t ≤ r i
theorem isRevenueOrdered_def {N : Type*} (r : N → ℝ) (R : Finset N) :
    IsRevenueOrdered r R = (∃ t : ℝ, ∀ i : N, i ∈ R ↔ t ≤ r i) := rfl
@[simp, grind =] theorem isRevenueOrdered_iff {N : Type*} {r : N → ℝ} {R : Finset N} :
    IsRevenueOrdered r R ↔ ∃ t : ℝ, ∀ i : N, i ∈ R ↔ t ≤ r i := Iff.rfl
/-- Every threshold revenue-ordered assortment `R` equals `chainPrefix σ ⟨R.card, hk⟩` along any
nonincreasing revenue enumeration `σ : Fin n ≃ N`. -/
theorem IsRevenueOrdered.exists_eq_chainPrefix {N : Type*} {n : ℕ}
    {r : N → ℝ} {R : Finset N} (hR : IsRevenueOrdered r R)
    (σ : Fin n ≃ N) (hσ : Antitone (r ∘ σ)) : ∃ k : Fin (n + 1), R = chainPrefix σ k := by
  obtain ⟨t, ht⟩ := hR
  obtain ⟨hk, heq⟩ := chainPrefix_eq_of_gt σ r hσ R fun x hx y hy ↦
    lt_of_lt_of_le (not_le.mp (mt (ht y).mpr hy)) ((ht x).mp hx)
  exact ⟨⟨R.card, hk⟩, heq.symm⟩
/-- Along any strictly decreasing revenue enumeration `σ : Fin n ≃ N`, every prefix
`chainPrefix σ k` is a threshold revenue-ordered assortment. -/
theorem isRevenueOrdered_chainPrefix_of_strictAnti {N : Type*} {n : ℕ}
    {r : N → ℝ} (σ : Fin n ≃ N) (hσ : StrictAnti (r ∘ σ)) (k : Fin (n + 1)) :
    IsRevenueOrdered r (chainPrefix σ k) := by
  rcases k with ⟨m, hm⟩; cases m with
  | zero =>
    change IsRevenueOrdered r (chainPrefix σ 0); rw [chainPrefix_zero]
    cases n with
    | zero => exact ⟨0, fun i ↦ False.elim (Fin.elim0 (σ.symm i))⟩
    | succ n' =>
      refine ⟨r (σ 0) + 1, fun i ↦ ⟨fun h ↦ False.elim (Finset.notMem_empty i h), fun hle ↦ ?_⟩⟩
      have htop : r i ≤ r (σ 0) := by simpa using hσ.antitone (Fin.zero_le (σ.symm i))
      linarith
  | succ m =>
    have hm' : m < n := Nat.lt_of_succ_lt_succ hm
    refine ⟨r (σ ⟨m, hm'⟩), fun i ↦ ?_⟩
    rw [mem_chainPrefix_iff]; change (σ.symm i).val < m + 1 ↔ r (σ ⟨m, hm'⟩) ≤ r i
    have hi_eq : r i = (r ∘ σ) (σ.symm i) := by simp
    rw [hi_eq, show r (σ ⟨m, hm'⟩) = (r ∘ σ) ⟨m, hm'⟩ from rfl, hσ.le_iff_ge, Fin.le_iff_val_le_val]
    dsimp; omega
private lemma sum_castSucc_sub_succ {m : ℕ} (g : Fin (m + 1) → ℝ) :
    ∑ j : Fin m, (g j.castSucc - g j.succ) = g 0 - g (Fin.last m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ j : Fin m, (g j.castSucc.castSucc - g j.castSucc.succ) =
        ∑ j : Fin m, (g j.castSucc.castSucc - g j.succ.castSucc) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl]
    rw [hcongr, ih (fun i ↦ g i.castSucc)]
    have h0 : g (0 : Fin (m + 1)).castSucc = g 0 := rfl
    have hlast : g (Fin.last m).succ = g (Fin.last (m + 1)) := by
      rw [show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext rfl]
    rw [h0, hlast]; ring

/-- **Berbeglia–Joret Revenue-Ordered Approximation for Unconstrained MMNL**: on a nonempty finite
product set `N` and finite segment set `M` with `0 ≤ p k`, `0 < v₀ k`, `0 < v k i`, and `0 < r i`,
there exists a single threshold revenue-ordered assortment `R : Finset N` achieving at least a
`1 / (1 + log (r_max / r_min))` fraction of `mmnlRevenue p r v₀ v S` for all `S : Finset N`. -/
theorem mmnlRevenue_revenueOrdered_approx {M N : Type*} [Fintype M] [Fintype N]
    {p : M → ℝ} {r : N → ℝ} {v₀ : M → ℝ} {v : M → N → ℝ} (hN : (Finset.univ : Finset N).Nonempty)
    (hp : ∀ k, 0 ≤ p k) (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i) (hr : ∀ i, 0 < r i) :
    ∃ R : Finset N, IsRevenueOrdered r R ∧ ∀ S : Finset N,
      (1 / (1 + Real.log (Finset.univ.sup' hN r / Finset.univ.inf' hN r))) *
        mmnlRevenue p r v₀ v S ≤ mmnlRevenue p r v₀ v R := by
  classical
  let rmin : ℝ := Finset.univ.inf' hN r; let rmax : ℝ := Finset.univ.sup' hN r
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff hN).mpr fun i _ ↦ hr i
  have hrmax_ge : rmin ≤ rmax := by
    obtain ⟨i₀, hi₀⟩ := id hN; exact (Finset.inf'_le r hi₀).trans (Finset.le_sup' r hi₀)
  have hrmax_pos : 0 < rmax := hrmin_pos.trans_le hrmax_ge
  have hden_pos : 0 < 1 + Real.log (rmax / rmin) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg ((one_le_div hrmin_pos).mpr hrmax_ge))
  let cand : N → Finset N := fun i ↦ Finset.univ.filter (fun j ↦ r i ≤ r j)
  obtain ⟨iStar, _, hiStar⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ mmnlRevenue p r v₀ v (cand i)) hN
  let Mrev : ℝ := mmnlRevenue p r v₀ v (cand iStar)
  have hMrev_nn : 0 ≤ Mrev := mmnlRevenue_nonneg hp (fun j _ ↦ (hr j).le) (fun k ↦ (hv₀ k).le)
    fun k j _ ↦ (hv k j).le
  refine ⟨cand iStar, ⟨r iStar, fun j ↦ by simp [cand]⟩, fun S ↦ ?_⟩
  rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · rw [mmnlRevenue_empty]; exact mul_nonneg hMrev_nn hden_pos.le
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hSne)
    let w : ↥S → ℝ := fun e ↦ r e.val
    let x : ↥S → ℝ := fun e ↦ ∑ k : M, p k * mnlChoiceProb (v₀ k) (v k) S e.val
    have hS_eq : mmnlRevenue p r v₀ v S = ∑ e : ↥S, w e * x e := by
      rw [Finset.univ_eq_attach,
        Finset.sum_attach S (fun i ↦ r i * ∑ k : M, p k * mnlChoiceProb (v₀ k) (v k) S i),
        mmnlRevenue_def]
      calc
        ∑ k : M, p k * mnlRevenue r (v₀ k) (v k) S
            = ∑ k : M, ∑ i ∈ S, p k * (r i * mnlChoiceProb (v₀ k) (v k) S i) :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [mnlRevenue_def, Finset.mul_sum]
        _ = ∑ i ∈ S, ∑ k : M, r i * (p k * mnlChoiceProb (v₀ k) (v k) S i) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i ∈ S, r i * ∑ k : M, p k * mnlChoiceProb (v₀ k) (v k) S i :=
              Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    obtain ⟨τ₀, hτ₀⟩ := exists_equiv_antitone w
    have hcard : Fintype.card ↥S = m + 1 := (Fintype.card_coe S).trans hm
    let τ : Fin (m + 1) ≃ ↥S := (Fin.castOrderIso hcard.symm).toEquiv.trans τ₀
    have hτ : Antitone (w ∘ τ) := hτ₀.comp_monotone (Fin.castOrderIso hcard.symm).monotone
    have hpref : ∀ (a : Fin (m + 1)) (P : Finset ↥S),
        (∀ e ∈ P, w (τ a) ≤ w e) → ∑ e ∈ P, x e ≤ Mrev / w (τ a) := by
      intro a P hP
      let ia : N := (τ a).val; let P' : Finset N := P.map (Function.Embedding.subtype _)
      have hP'S : P' ⊆ S := fun u hu ↦ by obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hu; exact e.prop
      have hP'cand : P' ⊆ cand ia := fun u hu ↦ by
        obtain ⟨e, heP, rfl⟩ := Finset.mem_map.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP e heP⟩
      have hseg : ∀ k : M, r ia * ∑ e ∈ P, mnlChoiceProb (v₀ k) (v k) S e.val ≤
          mnlRevenue r (v₀ k) (v k) (cand ia) := fun k ↦ by
        have hreg : ∑ e ∈ P, mnlChoiceProb (v₀ k) (v k) S e.val ≤
            mnlPurchaseProb (v₀ k) (v k) P' := by
          rw [mnlPurchaseProb_def, Finset.sum_map]
          exact Finset.sum_le_sum fun e heP ↦ mnlChoiceProb_le_of_subset (hv₀ k)
            (fun j _ ↦ (hv k j).le) hP'S (Finset.mem_map_of_mem (.subtype _) heP)
        have hrev : r ia * mnlPurchaseProb (v₀ k) (v k) (cand ia) ≤
            mnlRevenue r (v₀ k) (v k) (cand ia) := by
          rw [mnlPurchaseProb_def, mnlRevenue_def, Finset.mul_sum]
          exact Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_right
            (Finset.mem_filter.mp hu).2 (mnlChoiceProb_nonneg (hv₀ k).le fun j _ ↦ (hv k j).le)
        exact (mul_le_mul_of_nonneg_left
          (hreg.trans (mnlPurchaseProb_mono (hv₀ k) (hv k) hP'cand)) (hr ia).le).trans hrev
      have hswap : w (τ a) * ∑ e ∈ P, x e =
          ∑ k : M, p k * (r ia * ∑ e ∈ P, mnlChoiceProb (v₀ k) (v k) S e.val) := by
        dsimp [w, x, ia]; rw [Finset.mul_sum]
        calc
          ∑ e ∈ P, r (τ a).val * ∑ k : M, p k * mnlChoiceProb (v₀ k) (v k) S e.val
              = ∑ e ∈ P, ∑ k : M, p k * (r (τ a).val * mnlChoiceProb (v₀ k) (v k) S e.val) :=
                Finset.sum_congr rfl fun _ _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ∑ k : M, p k * (r (τ a).val * ∑ e ∈ P, mnlChoiceProb (v₀ k) (v k) S e.val) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
      have htot : w (τ a) * ∑ e ∈ P, x e ≤ Mrev := by
        rw [hswap]
        exact (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hseg k) (hp k)).trans
          (hiStar ia (Finset.mem_univ ia))
      exact (le_div_iff₀ (hr ia)).mpr (by linarith)
    rw [hS_eq, sum_mul_eq_sum_sub_mul_chainPrefix τ w x]
    have hsum_part : ∑ j : Fin m, (w (τ j.castSucc) - w (τ j.succ)) *
        ∑ e ∈ chainPrefix τ j.castSucc.succ, x e ≤ Mrev * Real.log (rmax / rmin) := by
      have hterm : ∀ j : Fin m,
          (w (τ j.castSucc) - w (τ j.succ)) * ∑ e ∈ chainPrefix τ j.castSucc.succ, x e ≤
            Mrev * (Real.log (w (τ j.castSucc)) - Real.log (w (τ j.succ))) := fun j ↦ by
        have hw_diff : 0 ≤ w (τ j.castSucc) - w (τ j.succ) :=
          sub_nonneg.mpr (hτ (Fin.castSucc_le_succ j))
        have hP_le := hpref j.castSucc (chainPrefix τ j.castSucc.succ) fun e he ↦ by
          rw [mem_chainPrefix_iff, Fin.val_succ] at he
          have hle_w := hτ (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp he))
          simpa [w] using hle_w
        have hw_c : 0 < w (τ j.castSucc) := hr (τ j.castSucc).val
        have hw_s : 0 < w (τ j.succ) := hr (τ j.succ).val
        have h1 : (w (τ j.castSucc) - w (τ j.succ)) * ∑ e ∈ chainPrefix τ j.castSucc.succ, x e ≤
            Mrev * (1 - w (τ j.succ) / w (τ j.castSucc)) := by
          refine (mul_le_mul_of_nonneg_left hP_le hw_diff).trans_eq ?_
          have hne : w (τ j.castSucc) ≠ 0 := hw_c.ne'; field_simp
        have hlog_div := Real.log_le_sub_one_of_pos (div_pos hw_s hw_c)
        rw [Real.log_div hw_s.ne' hw_c.ne'] at hlog_div
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hMrev_nn)
      calc
        ∑ j : Fin m, (w (τ j.castSucc) - w (τ j.succ)) * ∑ e ∈ chainPrefix τ j.castSucc.succ, x e
            ≤ ∑ j : Fin m, Mrev * (Real.log (w (τ j.castSucc)) - Real.log (w (τ j.succ))) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
        _ = Mrev * (Real.log (w (τ 0)) - Real.log (w (τ (Fin.last m)))) := by
              rw [← Finset.mul_sum, sum_castSucc_sub_succ (fun i ↦ Real.log (w (τ i)))]
        _ ≤ Mrev * Real.log (rmax / rmin) := by
              refine mul_le_mul_of_nonneg_left ?_ hMrev_nn
              rw [Real.log_div hrmax_pos.ne' hrmin_pos.ne']
              have hhi := Real.log_le_log (hr (τ 0).val) (Finset.le_sup' r (Finset.mem_univ _))
              have hlo := Real.log_le_log hrmin_pos
                (Finset.inf'_le r (Finset.mem_univ (τ (Fin.last m)).val))
              linarith
    have hlast_part : w (τ (Fin.last m)) * ∑ e : ↥S, x e ≤ Mrev := by
      have hP_le := hpref (Fin.last m) Finset.univ fun e _ ↦ by
        have hle_w := hτ (Fin.le_last (τ.symm e)); simpa [w] using hle_w
      have hw_pos : 0 < w (τ (Fin.last m)) := hr (τ (Fin.last m)).val
      exact (mul_le_mul_of_nonneg_left hP_le hw_pos.le).trans_eq (mul_div_cancel₀ Mrev hw_pos.ne')
    linarith
/-- Prefix form of `mmnlRevenue_revenueOrdered_approx`: along any nonincreasing revenue enumeration
`σ : Fin n ≃ N`, some prefix `chainPrefix σ k` achieves `1 / (1 + log (r_max / r_min))`. -/
theorem mmnlRevenue_chainPrefix_approx {M N : Type*} [Fintype M] [Fintype N] {n : ℕ}
    {p : M → ℝ} {r : N → ℝ} {v₀ : M → ℝ} {v : M → N → ℝ}
    (hN : (Finset.univ : Finset N).Nonempty) (σ : Fin n ≃ N) (hσ : Antitone (r ∘ σ))
    (hp : ∀ k, 0 ≤ p k) (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i) (hr : ∀ i, 0 < r i) :
    ∃ k : Fin (n + 1), ∀ S : Finset N,
      (1 / (1 + Real.log (Finset.univ.sup' hN r / Finset.univ.inf' hN r))) *
        mmnlRevenue p r v₀ v S ≤ mmnlRevenue p r v₀ v (chainPrefix σ k) := by
  obtain ⟨R, hR, happrox⟩ := mmnlRevenue_revenueOrdered_approx hN hp hv₀ hv hr
  obtain ⟨k, rfl⟩ := hR.exists_eq_chainPrefix σ hσ; exact ⟨k, happrox⟩
end RevenueOrdered

section MaxPurchaseAndGreedy
variable {M N : Type*} [Fintype M]

/-- Maximum purchase probability `α(S) = max_{k ∈ M} q(S; v^k)` across all customer segments. -/
@[expose] noncomputable def maxPurchaseProb (hM : (Finset.univ : Finset M).Nonempty)
    (v₀ : M → ℝ) (v : M → N → ℝ) (S : Finset N) : ℝ :=
  Finset.univ.sup' hM (fun k ↦ mnlPurchaseProb (v₀ k) (v k) S)
theorem maxPurchaseProb_def (hM : (Finset.univ : Finset M).Nonempty)
    (v₀ : M → ℝ) (v : M → N → ℝ) (S : Finset N) :
    maxPurchaseProb hM v₀ v S = Finset.univ.sup' hM (fun k ↦ mnlPurchaseProb (v₀ k) (v k) S) := rfl
@[simp, grind =] theorem maxPurchaseProb_empty (hM : (Finset.univ : Finset M).Nonempty)
    (v₀ : M → ℝ) (v : M → N → ℝ) : maxPurchaseProb hM v₀ v ∅ = 0 := by simp [maxPurchaseProb_def]
/-- Every segment's purchase probability is bounded above by `maxPurchaseProb`. -/
theorem mnlPurchaseProb_le_maxPurchaseProb (hM : (Finset.univ : Finset M).Nonempty)
    (v₀ : M → ℝ) (v : M → N → ℝ) (S : Finset N) (k : M) :
    mnlPurchaseProb (v₀ k) (v k) S ≤ maxPurchaseProb hM v₀ v S :=
  Finset.le_sup' (fun j ↦ mnlPurchaseProb (v₀ j) (v j) S) (Finset.mem_univ k)
/-- For any nonempty assortment `S` under positive preference weights, `0 < maxPurchaseProb`. -/
theorem maxPurchaseProb_pos_of_nonempty (hM : (Finset.univ : Finset M).Nonempty)
    {v₀ : M → ℝ} {v : M → N → ℝ} {S : Finset N}
    (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i) (hS : S.Nonempty) :
    0 < maxPurchaseProb hM v₀ v S := by
  obtain ⟨k₀, _⟩ := id hM
  exact (mnlPurchaseProb_pos_of_nonempty (hv₀ k₀) (hv k₀) hS).trans_le
    (mnlPurchaseProb_le_maxPurchaseProb hM v₀ v S k₀)
/-- Under positive preference weights, `maxPurchaseProb hM v₀ v S < 1`. -/
theorem maxPurchaseProb_lt_one (hM : (Finset.univ : Finset M).Nonempty)
    {v₀ : M → ℝ} {v : M → N → ℝ} (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i) (S : Finset N) :
    maxPurchaseProb hM v₀ v S < 1 :=
  (Finset.sup'_lt_iff hM).mpr fun k _ ↦ mnlPurchaseProb_lt_one (hv₀ k) (hv k) S
/-- Equivalence between `r_max / r_min ≤ 1 + (1 - α(S)) / α(S)` and `r_max * α(S) ≤ r_min` on
nonempty `S`. -/
theorem ratio_le_one_add_maxPurchaseProb_odds_iff [Fintype N]
    (hM : (Finset.univ : Finset M).Nonempty) (hN : (Finset.univ : Finset N).Nonempty)
    {r : N → ℝ} {v₀ : M → ℝ} {v : M → N → ℝ} {S : Finset N}
    (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i) (hr : ∀ i, 0 < r i) (hS : S.Nonempty) :
    Finset.univ.sup' hN r / Finset.univ.inf' hN r ≤
        1 + (1 - maxPurchaseProb hM v₀ v S) / maxPurchaseProb hM v₀ v S ↔
      Finset.univ.sup' hN r * maxPurchaseProb hM v₀ v S ≤ Finset.univ.inf' hN r := by
  have hrmin : 0 < Finset.univ.inf' hN r := (Finset.lt_inf'_iff hN).mpr fun i _ ↦ hr i
  have hα : 0 < maxPurchaseProb hM v₀ v S := maxPurchaseProb_pos_of_nonempty hM hv₀ hv hS
  have hrhs : 1 + (1 - maxPurchaseProb hM v₀ v S) / maxPurchaseProb hM v₀ v S =
      1 / maxPurchaseProb hM v₀ v S := by
    have hα_ne : maxPurchaseProb hM v₀ v S ≠ 0 := hα.ne'; field_simp; ring
  rw [hrhs, div_le_div_iff₀ hrmin hα, one_mul]

section GreedyBounds
variable [Fintype N] [DecidableEq N] {p : M → ℝ} {r : N → ℝ} {v₀ : M → ℝ} {v : M → N → ℝ} {q : ℕ}

/-- **Cardinality-Constrained Greedy Guarantee for MMNL Assortment Optimization (Product Form)**:
if `1 ≤ q`, `0 ≤ p k`, `0 < v₀ k`, `0 < v k i`, and `r_max * α(S) ≤ r_min` on `cardFamily q`,
every greedy run achieves `(1 - (1 - 1 / q) ^ q)` and `(1 - exp (-1))` on `cardFamily q`. -/
theorem mmnlRevenue_greedy_approx_of_mul_maxPurchaseProb_le
    (hM : (Finset.univ : Finset M).Nonempty) (hN : (Finset.univ : Finset N).Nonempty)
    {seq : ℕ → Finset N} {out T : Finset N} (hq : 1 ≤ q) (hp : ∀ k, 0 ≤ p k)
    (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i)
    (hmul : ∀ S ∈ cardFamily q,
      Finset.univ.sup' hN r * maxPurchaseProb hM v₀ v S ≤ Finset.univ.inf' hN r)
    (hrun : IsGreedyFamilyRun (mmnlRevenue p r v₀ v) Finset.univ (cardFamily q) seq out)
    (hT : T ∈ cardFamily q) :
    (1 - (1 - 1 / (q : ℝ)) ^ q) * mmnlRevenue p r v₀ v T ≤ mmnlRevenue p r v₀ v out ∧
      (1 - Real.exp (-1)) * mmnlRevenue p r v₀ v T ≤ mmnlRevenue p r v₀ v out := by
  have heq : mmnlRevenue p r v₀ v = multiRatioObj (fun k i ↦ p k * r i * v k i) v₀ v :=
    funext (mmnlRevenue_eq_multiRatioObj p r v₀ v)
  rw [heq] at hrun ⊢
  refine multiRatioObj_greedy_approx_of_le_ratio hq hv₀ hv (fun k S hS i ↦ ?_) hrun hT
  have hsingle : singleRatio (fun j ↦ p k * r j * v k j) (v₀ k) (v k) S =
      p k * mnlRevenue r (v₀ k) (v k) S := by
    rw [mnlRevenue_eq_singleRatio, singleRatio_def, singleRatio_def, mul_div_assoc', Finset.mul_sum]
    exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hsingle, mul_div_cancel_right₀ (p k * r i) (hv k i).ne']
  obtain ⟨i₀, hi₀⟩ := id hN
  have hrmin_nn : 0 ≤ Finset.univ.inf' hN r := by
    have h0 := hmul ∅ (empty_mem_cardFamily q); rwa [maxPurchaseProb_empty, mul_zero] at h0
  have hrmax_nn := hrmin_nn.trans ((Finset.inf'_le r hi₀).trans (Finset.le_sup' r hi₀))
  have hrev_le := (mnlRevenue_le_sup_mul_purchaseProb hN (hv₀ k).le (fun j ↦ (hv k j).le) S).trans
    ((mul_le_mul_of_nonneg_left (mnlPurchaseProb_le_maxPurchaseProb hM v₀ v S k) hrmax_nn).trans
      ((hmul S hS).trans (Finset.inf'_le r (Finset.mem_univ i))))
  exact mul_le_mul_of_nonneg_left hrev_le (hp k)
/-- Specialization of `mmnlRevenue_greedy_approx_of_mul_maxPurchaseProb_le` to `greedyFamilyOut`. -/
theorem mmnlRevenue_greedyFamilyOut_approx_of_mul_maxPurchaseProb_le
    (hM : (Finset.univ : Finset M).Nonempty) (hN : (Finset.univ : Finset N).Nonempty)
    {T : Finset N} (hq : 1 ≤ q) (hp : ∀ k, 0 ≤ p k) (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i)
    (hmul : ∀ S ∈ cardFamily q,
      Finset.univ.sup' hN r * maxPurchaseProb hM v₀ v S ≤ Finset.univ.inf' hN r)
    (hT : T ∈ cardFamily q) :
    (1 - (1 - 1 / (q : ℝ)) ^ q) * mmnlRevenue p r v₀ v T ≤
        mmnlRevenue p r v₀ v (greedyFamilyOut (mmnlRevenue p r v₀ v) Finset.univ (cardFamily q)) ∧
      (1 - Real.exp (-1)) * mmnlRevenue p r v₀ v T ≤
        mmnlRevenue p r v₀ v (greedyFamilyOut (mmnlRevenue p r v₀ v) Finset.univ (cardFamily q)) :=
  mmnlRevenue_greedy_approx_of_mul_maxPurchaseProb_le hM hN hq hp hv₀ hv hmul
    (greedyFamilyOut_isGreedyFamilyRun _ _ _) hT
/-- **Cardinality-Constrained Greedy Guarantee for MMNL Assortment Optimization (Ratio Form)**:
if `1 ≤ q`, `0 ≤ p k`, `0 < v₀ k`, `0 < v k i`, `0 < r i`, and
`r_max / r_min ≤ 1 + (1 - α(S)) / α(S)` on nonempty `S ∈ cardFamily q`, every greedy run achieves
`(1 - (1 - 1 / q) ^ q)` and `(1 - exp (-1))` against `T ∈ cardFamily q`. -/
theorem mmnlRevenue_greedy_approx_of_ratio
    (hM : (Finset.univ : Finset M).Nonempty) (hN : (Finset.univ : Finset N).Nonempty)
    {seq : ℕ → Finset N} {out T : Finset N} (hq : 1 ≤ q) (hp : ∀ k, 0 ≤ p k)
    (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i) (hr : ∀ i, 0 < r i)
    (hratio : ∀ S ∈ cardFamily q, S.Nonempty → Finset.univ.sup' hN r / Finset.univ.inf' hN r ≤
      1 + (1 - maxPurchaseProb hM v₀ v S) / maxPurchaseProb hM v₀ v S)
    (hrun : IsGreedyFamilyRun (mmnlRevenue p r v₀ v) Finset.univ (cardFamily q) seq out)
    (hT : T ∈ cardFamily q) :
    (1 - (1 - 1 / (q : ℝ)) ^ q) * mmnlRevenue p r v₀ v T ≤ mmnlRevenue p r v₀ v out ∧
      (1 - Real.exp (-1)) * mmnlRevenue p r v₀ v T ≤ mmnlRevenue p r v₀ v out := by
  refine mmnlRevenue_greedy_approx_of_mul_maxPurchaseProb_le hM hN hq hp hv₀ hv
    (fun S hS ↦ ?_) hrun hT
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [maxPurchaseProb_empty, mul_zero]; exact ((Finset.lt_inf'_iff hN).mpr fun i _ ↦ hr i).le
  · exact (ratio_le_one_add_maxPurchaseProb_odds_iff hM hN hv₀ hv hr hne).mp (hratio S hS hne)
/-- Specialization of `mmnlRevenue_greedy_approx_of_ratio` to `greedyFamilyOut`. -/
theorem mmnlRevenue_greedyFamilyOut_approx_of_ratio
    (hM : (Finset.univ : Finset M).Nonempty) (hN : (Finset.univ : Finset N).Nonempty)
    {T : Finset N} (hq : 1 ≤ q) (hp : ∀ k, 0 ≤ p k) (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i)
    (hr : ∀ i, 0 < r i)
    (hratio : ∀ S ∈ cardFamily q, S.Nonempty → Finset.univ.sup' hN r / Finset.univ.inf' hN r ≤
      1 + (1 - maxPurchaseProb hM v₀ v S) / maxPurchaseProb hM v₀ v S)
    (hT : T ∈ cardFamily q) :
    (1 - (1 - 1 / (q : ℝ)) ^ q) * mmnlRevenue p r v₀ v T ≤
        mmnlRevenue p r v₀ v (greedyFamilyOut (mmnlRevenue p r v₀ v) Finset.univ (cardFamily q)) ∧
      (1 - Real.exp (-1)) * mmnlRevenue p r v₀ v T ≤
        mmnlRevenue p r v₀ v (greedyFamilyOut (mmnlRevenue p r v₀ v) Finset.univ (cardFamily q)) :=
  mmnlRevenue_greedy_approx_of_ratio hM hN hq hp hv₀ hv hr hratio
    (greedyFamilyOut_isGreedyFamilyRun _ _ _) hT
end GreedyBounds
end MaxPurchaseAndGreedy

section ValueConscious

/-- Customers across segments `M` are value-conscious along `σ : Fin n ≃ N` if `v k ∘ σ` is
nondecreasing (`Monotone`) and `fun i ↦ r (σ i) * v k (σ i)` is nonincreasing (`Antitone`). -/
@[expose] def IsValueConscious {M N : Type*} {n : ℕ} (σ : Fin n ≃ N) (r : N → ℝ)
    (v : M → N → ℝ) : Prop :=
  ∀ k : M, Monotone (fun i ↦ v k (σ i)) ∧ Antitone (fun i ↦ r (σ i) * v k (σ i))
theorem isValueConscious_def {M N : Type*} {n : ℕ} (σ : Fin n ≃ N) (r : N → ℝ) (v : M → N → ℝ) :
    IsValueConscious σ r v =
      (∀ k : M, Monotone (fun i ↦ v k (σ i)) ∧ Antitone (fun i ↦ r (σ i) * v k (σ i))) := rfl
@[simp, grind =] theorem isValueConscious_iff {M N : Type*} {n : ℕ} {σ : Fin n ≃ N} {r : N → ℝ}
    {v : M → N → ℝ} : IsValueConscious σ r v ↔
      ∀ k : M, Monotone (fun i ↦ v k (σ i)) ∧ Antitone (fun i ↦ r (σ i) * v k (σ i)) := Iff.rfl

/-- Value consciousness with `0 ≤ r i` and `0 < v k₀ i` implies `Antitone (r ∘ σ)`. -/
theorem IsValueConscious.antitone_revenue {M N : Type*} {n : ℕ} {σ : Fin n ≃ N}
    {r : N → ℝ} {v : M → N → ℝ} (hvc : IsValueConscious σ r v) (k₀ : M)
    (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 < v k₀ i) : Antitone (r ∘ σ) := fun _ _ hij ↦
  le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left ((hvc k₀).1 hij) (hr _)).trans
    ((hvc k₀).2 hij)) (hv _)

private lemma card_le_of_equiv_fin {N : Type*} {n : ℕ} (σ : Fin n ≃ N) (S : Finset N) :
    S.card ≤ n := by
  rw [← Finset.card_map σ.symm.toEmbedding]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private lemma sum_sdiff_le_of_sep {N : Type*} [DecidableEq N] {S P : Finset N} (f : N → ℝ) (c : ℝ)
    (hcard : (P \ S).card = (S \ P).card)
    (hSP : ∀ b ∈ S \ P, f b ≤ c) (hPS : ∀ a ∈ P \ S, c ≤ f a) :
    ∑ x ∈ S, f x ≤ ∑ x ∈ P, f x := by
  have hsplit : ∀ X Y : Finset N, ∑ x ∈ X, f x = ∑ x ∈ X ∩ Y, f x + ∑ x ∈ X \ Y, f x := by
    intro X Y
    have hdisj : Disjoint (X ∩ Y) (X \ Y) := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hunion : (X ∩ Y) ∪ (X \ Y) = X := Finset.ext fun x ↦ by
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
        (Classical.em (x ∈ Y)).elim (fun hy ↦ Or.inl ⟨hx, hy⟩) (fun hy ↦ Or.inr ⟨hx, hy⟩)⟩
    have hs := Finset.sum_union (f := f) hdisj; rwa [hunion] at hs
  have hB : ∑ b ∈ S \ P, f b ≤ ((S \ P).card : ℝ) * c := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (S \ P) f c hSP
  have hA : ((P \ S).card : ℝ) * c ≤ ∑ a ∈ P \ S, f a := by
    simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum (P \ S) f c hPS
  rw [hsplit S P, hsplit P S, Finset.inter_comm P S]; rw [← hcard] at hB; linarith

section ValueConsciousMain
variable {M N : Type*} [Fintype M] {n : ℕ} {σ : Fin n ≃ N}
  {p : M → ℝ} {r : N → ℝ} {v₀ : M → ℝ} {v : M → N → ℝ}

/-- Under value consciousness, every assortment `S : Finset N` is dominated in expected MMNL
revenue by the revenue-ordered prefix `chainPrefix σ ⟨S.card, hk⟩` of equal cardinality. -/
theorem mmnlRevenue_le_chainPrefix_of_isValueConscious (hvc : IsValueConscious σ r v)
    (hp : ∀ k, 0 ≤ p k) (hr : ∀ i, 0 ≤ r i) (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i)
    (S : Finset N) :
    ∃ hk : S.card < n + 1,
      mmnlRevenue p r v₀ v S ≤ mmnlRevenue p r v₀ v (chainPrefix σ ⟨S.card, hk⟩) := by
  classical
  have hk : S.card < n + 1 := Nat.lt_succ_of_le (card_le_of_equiv_fin σ S); refine ⟨hk, ?_⟩
  let P : Finset N := chainPrefix σ ⟨S.card, hk⟩
  have hPcard : P.card = S.card := card_chainPrefix σ ⟨S.card, hk⟩
  rw [mmnlRevenue_def, mmnlRevenue_def]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hp k)
  change mnlRevenue r (v₀ k) (v k) S ≤ mnlRevenue r (v₀ k) (v k) P
  by_cases hdiff : (P \ S).Nonempty
  · have hScard_pos : 1 ≤ S.card := by
      obtain ⟨a, ha⟩ := hdiff
      have hpos : 0 < P.card := Finset.card_pos.mpr ⟨a, (Finset.mem_sdiff.mp ha).1⟩; omega
    have hcard_eq : (P \ S).card = (S \ P).card := by
      have h1 := Finset.card_sdiff_add_card_inter P S
      have h2 := Finset.card_sdiff_add_card_inter S P; rw [Finset.inter_comm] at h1; omega
    let sep : Fin n := ⟨S.card - 1, by omega⟩
    have ha_le : ∀ a ∈ P \ S, σ.symm a ≤ sep := fun a ha ↦ by
      have haP : a ∈ P := (Finset.mem_sdiff.mp ha).1
      rw [mem_chainPrefix_iff] at haP; change (σ.symm a).val < S.card at haP
      exact Fin.le_iff_val_le_val.mpr (by dsimp [sep]; omega)
    have hb_ge : ∀ b ∈ S \ P, sep ≤ σ.symm b := fun b hb ↦ by
      have hbP : b ∉ P := (Finset.mem_sdiff.mp hb).2
      rw [mem_chainPrefix_iff] at hbP; change ¬ (σ.symm b).val < S.card at hbP
      exact Fin.le_iff_val_le_val.mpr (by dsimp [sep]; omega)
    have hnum_le := sum_sdiff_le_of_sep (fun x ↦ r x * v k x) (r (σ sep) * v k (σ sep)) hcard_eq
      (fun b hb ↦ by simpa using (hvc k).2 (hb_ge b hb))
      (fun a ha ↦ by simpa using (hvc k).2 (ha_le a ha))
    have hden_ge := sum_sdiff_le_of_sep (v k) (v k (σ sep)) hcard_eq.symm
      (fun a ha ↦ by simpa using (hvc k).1 (ha_le a ha))
      (fun b hb ↦ by simpa using (hvc k).1 (hb_ge b hb))
    rw [mnlRevenue_eq_singleRatio, mnlRevenue_eq_singleRatio, singleRatio_def, singleRatio_def]
    have hnumP_nn := Finset.sum_nonneg (s := P) fun x _ ↦ mul_nonneg (hr x) (hv k x).le
    have hdenP := singleRatio_denom_pos (S := P) (fun x _ ↦ hv k x) (Or.inl (hv₀ k))
    have hdenS := singleRatio_denom_pos (S := S) (fun x _ ↦ hv k x) (Or.inl (hv₀ k))
    exact (div_le_div_of_nonneg_right hnum_le hdenS.le).trans
      (div_le_div_of_nonneg_left hnumP_nn hdenP (by linarith))
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hdiff
    rw [Finset.eq_of_subset_of_card_le hdiff hPcard.symm.le]
/-- **Unconstrained Optimality of Revenue-Ordered Prefixes for Value-Conscious Customers**: some
prefix `chainPrefix σ k` globally maximizes `mmnlRevenue p r v₀ v` over all `S : Finset N`. -/
theorem mmnlRevenue_exists_chainPrefix_optimal_univ_of_isValueConscious
    (hvc : IsValueConscious σ r v)
    (hp : ∀ k, 0 ≤ p k) (hr : ∀ i, 0 ≤ r i) (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i) :
    ∃ k : Fin (n + 1), ∀ S : Finset N,
      mmnlRevenue p r v₀ v S ≤ mmnlRevenue p r v₀ v (chainPrefix σ k) := by
  obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ mmnlRevenue p r v₀ v (chainPrefix σ j)) ⟨0, Finset.mem_univ 0⟩
  refine ⟨k, fun S ↦ ?_⟩
  obtain ⟨hk, hle⟩ := mmnlRevenue_le_chainPrefix_of_isValueConscious hvc hp hr hv₀ hv S
  exact hle.trans (hkmax ⟨S.card, hk⟩ (Finset.mem_univ _))
/-- **Cardinality-Constrained Optimality of Revenue-Ordered Prefixes for Value-Conscious
Customers**: for every cap `q : ℕ`, some `chainPrefix σ k ∈ cardFamily q` globally maximizes
`mmnlRevenue p r v₀ v` over `cardFamily q`. -/
theorem mmnlRevenue_exists_chainPrefix_optimal_cardFamily_of_isValueConscious
    (hvc : IsValueConscious σ r v)
    (hp : ∀ k, 0 ≤ p k) (hr : ∀ i, 0 ≤ r i) (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i)
    (q : ℕ) :
    ∃ k : Fin (n + 1), chainPrefix σ k ∈ cardFamily q ∧
      ∀ S ∈ cardFamily q, mmnlRevenue p r v₀ v S ≤ mmnlRevenue p r v₀ v (chainPrefix σ k) := by
  let feas : Finset (Fin (n + 1)) := Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val ≤ q)
  obtain ⟨k, hkfeas, hkmax⟩ := Finset.exists_max_image feas
    (fun j ↦ mmnlRevenue p r v₀ v (chainPrefix σ j)) ⟨0, by simp [feas]⟩
  have hk_mem : chainPrefix σ k ∈ cardFamily q := by
    rw [mem_cardFamily_iff, card_chainPrefix]; exact (Finset.mem_filter.mp hkfeas).2
  refine ⟨k, hk_mem, fun S hS ↦ ?_⟩
  obtain ⟨hk, hle⟩ := mmnlRevenue_le_chainPrefix_of_isValueConscious hvc hp hr hv₀ hv S
  exact hle.trans (hkmax ⟨S.card, hk⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_cardFamily_iff.mp hS⟩))
end ValueConsciousMain

private lemma mnlRevenue_insert_eq {N : Type*} [DecidableEq N]
    {r : N → ℝ} {v₀ : ℝ} {v : N → ℝ} {S : Finset N} {x : N} (hx : x ∉ S) :
    mnlRevenue r v₀ v (insert x S) =
      ((∑ y ∈ S, r y * v y) + r x * v x) / ((v₀ + ∑ y ∈ S, v y) + v x) := by
  rw [mnlRevenue_eq_singleRatio, singleRatio_def, Finset.sum_insert hx, Finset.sum_insert hx]
  ring_nf
private lemma mnlRevenue_insert_le_of_valueConscious {N : Type*} [DecidableEq N] {n : ℕ}
    {σ : Fin n ≃ N} {r : N → ℝ} {v₀ : ℝ} {v : N → ℝ}
    (hv_mono : Monotone (fun i ↦ v (σ i))) (hrv_anti : Antitone (fun i ↦ r (σ i) * v (σ i)))
    (hr : ∀ i, 0 ≤ r i) (hv₀ : 0 < v₀) (hv : ∀ i, 0 < v i)
    {S : Finset N} {i₁ i₂ : Fin n} (h1 : σ i₁ ∉ S) (h2 : σ i₂ ∉ S) (h12 : i₁ ≤ i₂) :
    mnlRevenue r v₀ v (insert (σ i₂) S) ≤ mnlRevenue r v₀ v (insert (σ i₁) S) := by
  rw [mnlRevenue_insert_eq h1, mnlRevenue_insert_eq h2]
  let A : ℝ := ∑ x ∈ S, r x * v x; let B : ℝ := v₀ + ∑ x ∈ S, v x
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hr x) (hv x).le
  have hB_pos : 0 < B := singleRatio_denom_pos (fun x _ ↦ hv x) (Or.inl hv₀)
  have hnum_le : A + r (σ i₂) * v (σ i₂) ≤ A + r (σ i₁) * v (σ i₁) := by linarith [hrv_anti h12]
  have hden_le : B + v (σ i₁) ≤ B + v (σ i₂) := by linarith [hv_mono h12]
  have hnum1_nn := add_nonneg hA_nn (mul_nonneg (hr (σ i₁)) (hv (σ i₁)).le)
  exact (div_le_div_of_nonneg_right hnum_le (add_pos hB_pos (hv (σ i₂))).le).trans
    (div_le_div_of_nonneg_left hnum1_nn (add_pos hB_pos (hv (σ i₁))) hden_le)
private lemma chainPrefix_mem_greedyCandidates_cardFamily {N : Type*} [Fintype N] [DecidableEq N]
    {n q : ℕ} (σ : Fin n ≃ N) (idx : Fin n) (hiq : idx.val + 1 ≤ q) :
    σ idx ∈ greedyCandidates Finset.univ (cardFamily q) (chainPrefix σ idx.castSucc) := by
  rw [mem_greedyCandidates_iff]; refine ⟨Finset.mem_univ _, notMem_chainPrefix_castSucc σ idx, ?_⟩
  rw [mem_cardFamily_iff, Finset.card_insert_of_notMem (notMem_chainPrefix_castSucc σ idx),
    card_chainPrefix]; exact hiq
private lemma le_symm_of_mem_greedyCandidates_chainPrefix {N : Type*} [Fintype N] [DecidableEq N]
    {n q : ℕ} (σ : Fin n ≃ N) (idx : Fin n) {y : N}
    (hy : y ∈ greedyCandidates Finset.univ (cardFamily q) (chainPrefix σ idx.castSucc)) :
    idx ≤ σ.symm y := by
  have hy_not := (mem_greedyCandidates_iff.mp hy).2.1
  rw [mem_chainPrefix_iff, Fin.val_castSucc] at hy_not
  exact Fin.le_iff_val_le_val.mpr (Nat.le_of_not_lt hy_not)
private lemma card_out_eq_min_of_equiv {N : Type*} [Fintype N] [DecidableEq N] {n q : ℕ}
    (σ : Fin n ≃ N) {f : Finset N → ℝ} {seq : ℕ → Finset N} {out : Finset N}
    (hrun : IsGreedyFamilyRun f Finset.univ (cardFamily q) seq out) : out.card = min q n := by
  have hcardN := Finset.card_univ.trans ((Fintype.card_congr σ.symm).trans (Fintype.card_fin n))
  have hrun' : IsGreedyFamilyRun f Finset.univ
      {S : Finset N | S ⊆ Finset.univ ∧ S.card ≤ q} seq out := by rwa [← cardFamily_eq_univ_subset]
  simpa [hcardN] using hrun'.card_eq_min

section ValueConsciousGreedy
variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N] {n : ℕ} {σ : Fin n ≃ N}
  {p : M → ℝ} {r : N → ℝ} {v₀ : M → ℝ} {v : M → N → ℝ}

/-- **Greedy Trajectory Alignment and Optimality for Value-Conscious Customers**: if customers are
value-conscious along `σ : Fin n ≃ N`, then for every cap `q : ℕ`, the revenue-ordered prefix
trajectory `seq i = chainPrefix σ ⟨min i (min q n), …⟩` is an `IsGreedyFamilyRun` on `cardFamily q`,
its best iterate `seq i` is unconditionally optimal over `cardFamily q`, and under `IsMonotoneOver`
on `cardFamily q`, the terminal output `out` is globally optimal. -/
theorem mmnlRevenue_chainPrefix_isGreedyFamilyRun_of_isValueConscious
    (hvc : IsValueConscious σ r v)
    (hp : ∀ k, 0 ≤ p k) (hr : ∀ i, 0 ≤ r i) (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i)
    (q : ℕ) :
    let seq : ℕ → Finset N := fun i ↦ chainPrefix σ
      ⟨min i (min q n), Nat.lt_succ_of_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    let out : Finset N := chainPrefix σ ⟨min q n, Nat.lt_succ_of_le (min_le_right _ _)⟩
    IsGreedyFamilyRun (mmnlRevenue p r v₀ v) Finset.univ (cardFamily q) seq out ∧
      (∃ i ≤ min q n, ∀ S ∈ cardFamily q, mmnlRevenue p r v₀ v S ≤ mmnlRevenue p r v₀ v (seq i)) ∧
      (IsMonotoneOver (mmnlRevenue p r v₀ v) (cardFamily q) →
        ∀ S ∈ cardFamily q, mmnlRevenue p r v₀ v S ≤ mmnlRevenue p r v₀ v out) := by
  intro seq out
  have hcand_end : greedyCandidates Finset.univ (cardFamily q) out = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro ℓ hℓ
    have hm := mem_greedyCandidates_iff.mp hℓ
    have hcard_ins : (insert ℓ out).card = min q n + 1 := by
      rw [Finset.card_insert_of_notMem hm.2.1]; dsimp [out]; rw [card_chainPrefix]
    have hle_q : min q n + 1 ≤ q := hcard_ins ▸ mem_cardFamily_iff.mp hm.2.2
    have hle_n : min q n + 1 ≤ n := hcard_ins ▸ card_le_of_equiv_fin σ (insert ℓ out); omega
  have hseq_end : seq (min q n) = out := by dsimp [seq, out]; congr 1; exact Fin.ext (min_self _)
  have hrun : IsGreedyFamilyRun (mmnlRevenue p r v₀ v) Finset.univ (cardFamily q) seq out := by
    refine ⟨by simp [seq], fun i ↦ ?_, min q n, hseq_end ▸ hcand_end, hseq_end.symm⟩
    by_cases hi : i < min q n
    · refine Or.inr ?_
      let idx : Fin n := ⟨i, lt_of_lt_of_le hi (min_le_right q n)⟩
      have hiq : idx.val + 1 ≤ q := Nat.succ_le_of_lt (lt_of_lt_of_le hi (min_le_left q n))
      have hseq_i : seq i = chainPrefix σ idx.castSucc := by
        dsimp [seq, idx]; congr 1; exact Fin.ext (min_eq_left hi.le)
      have hseq_succ : seq (i + 1) = chainPrefix σ idx.succ := by
        dsimp [seq, idx]; congr 1; exact Fin.ext (min_eq_left (Nat.succ_le_of_lt hi))
      have hnot : σ idx ∉ seq i := hseq_i ▸ notMem_chainPrefix_castSucc σ idx
      have hmem_cand := hseq_i ▸ chainPrefix_mem_greedyCandidates_cardFamily σ idx hiq
      refine ⟨σ idx, hmem_cand, by rw [hseq_succ, hseq_i, chainPrefix_succ], fun y hy ↦ ?_⟩
      have hidx_le := le_symm_of_mem_greedyCandidates_chainPrefix σ idx (hseq_i ▸ hy)
      have hy_not' : σ (σ.symm y) ∉ seq i := by simpa using (mem_greedyCandidates_iff.mp hy).2.1
      rw [marginalReturn_def, marginalReturn_def, sub_le_sub_iff_right,
        mmnlRevenue_def, mmnlRevenue_def]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hp k)
      simpa using mnlRevenue_insert_le_of_valueConscious (hvc k).1 (hvc k).2 hr
        (hv₀ k) (hv k) hnot hy_not' hidx_le
    · have hge : min q n ≤ i := Nat.le_of_not_lt hi
      have hseq_eq : seq i = out := by dsimp [seq, out]; congr 1; exact Fin.ext (min_eq_right hge)
      have hseq_s : seq (i + 1) = out := by
        dsimp [seq, out]; congr 1; exact Fin.ext (min_eq_right (hge.trans (Nat.le_succ i)))
      exact Or.inl ⟨hseq_eq ▸ hcand_end, hseq_s.trans hseq_eq.symm⟩
  have hbest : ∃ i ≤ min q n, ∀ S ∈ cardFamily q,
      mmnlRevenue p r v₀ v S ≤ mmnlRevenue p r v₀ v (seq i) := by
    obtain ⟨k, hk_mem, hk_opt⟩ :=
      mmnlRevenue_exists_chainPrefix_optimal_cardFamily_of_isValueConscious hvc hp hr hv₀ hv q
    have hk_le_min : k.val ≤ min q n :=
      le_min (by simpa using mem_cardFamily_iff.mp hk_mem) (Nat.le_of_lt_succ k.isLt)
    refine ⟨k.val, hk_le_min, fun S hS ↦ (hk_opt S hS).trans_eq ?_⟩
    dsimp [seq]; congr 2; exact Fin.ext (min_eq_left hk_le_min).symm
  refine ⟨hrun, hbest, fun hmono S hS ↦ ?_⟩; obtain ⟨i, _, hi_opt⟩ := hbest
  have hseq_sub : seq i ⊆ out :=
    chainPrefix_mono σ (Fin.le_iff_val_le_val.mpr (min_le_right i (min q n)))
  have hseq_mem : seq i ∈ cardFamily q := by
    rw [mem_cardFamily_iff]; dsimp [seq]; rw [card_chainPrefix]
    exact (min_le_right i (min q n)).trans (min_le_left q n)
  have hout_mem : out ∈ cardFamily q := by
    rw [mem_cardFamily_iff]; dsimp [out]; rw [card_chainPrefix]; exact min_le_left q n
  exact (hi_opt S hS).trans (hmono hseq_mem hout_mem hseq_sub)

/-- Under strict value consciousness on some active segment `k₀` (`0 < p k₀`) with positive revenues
and `IsMonotoneOver` on `cardFamily q`, every greedy trajectory `(seq, out)` terminates at
`out = chainPrefix σ ⟨min q n, …⟩` and is globally optimal over `cardFamily q`. -/
theorem mmnlRevenue_greedy_optimal_of_strict_valueConscious {q : ℕ}
    {seq : ℕ → Finset N} {out : Finset N} (hvc : IsValueConscious σ r v)
    (hp : ∀ k, 0 ≤ p k) (hr : ∀ i, 0 < r i) (hv₀ : ∀ k, 0 < v₀ k) (hv : ∀ k i, 0 < v k i)
    {k₀ : M} (hpk₀ : 0 < p k₀)
    (hstrict : StrictMono (fun i ↦ v k₀ (σ i)) ∨ StrictAnti (fun i ↦ r (σ i) * v k₀ (σ i)))
    (hrun : IsGreedyFamilyRun (mmnlRevenue p r v₀ v) Finset.univ (cardFamily q) seq out)
    (hmono : IsMonotoneOver (mmnlRevenue p r v₀ v) (cardFamily q)) :
    out = chainPrefix σ ⟨min q n, Nat.lt_succ_of_le (min_le_right _ _)⟩ ∧
      ∀ S ∈ cardFamily q, mmnlRevenue p r v₀ v S ≤ mmnlRevenue p r v₀ v out := by
  have hstrict_step : ∀ {S : Finset N} {i₁ i₂ : Fin n}, σ i₁ ∉ S → σ i₂ ∉ S → i₁ < i₂ →
      marginalReturn (mmnlRevenue p r v₀ v) (σ i₂) S <
        marginalReturn (mmnlRevenue p r v₀ v) (σ i₁) S := by
    intro S i₁ i₂ h1 h2 h12
    rw [marginalReturn_def, marginalReturn_def, sub_lt_sub_iff_right, mmnlRevenue_def,
      mmnlRevenue_def]
    refine Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left
      (mnlRevenue_insert_le_of_valueConscious (hvc k).1 (hvc k).2 (fun i ↦ (hr i).le)
        (hv₀ k) (hv k) h1 h2 h12.le) (hp k)) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    refine mul_lt_mul_of_pos_left ?_ hpk₀
    rw [mnlRevenue_insert_eq h1, mnlRevenue_insert_eq h2]
    let A : ℝ := ∑ x ∈ S, r x * v k₀ x
    let B : ℝ := v₀ k₀ + ∑ x ∈ S, v k₀ x
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hr x).le (hv k₀ x).le
    have hB_pos : 0 < B := singleRatio_denom_pos (fun x _ ↦ hv k₀ x) (Or.inl (hv₀ k₀))
    have hnum2_pos := add_pos_of_nonneg_of_pos hA_nn (mul_pos (hr (σ i₂)) (hv k₀ (σ i₂)))
    have hden1_pos : 0 < B + v k₀ (σ i₁) := add_pos hB_pos (hv k₀ (σ i₁))
    rcases hstrict with hv_s | hrv_s
    · have hnum_le : A + r (σ i₂) * v k₀ (σ i₂) ≤ A + r (σ i₁) * v k₀ (σ i₁) := by
        linarith [(hvc k₀).2 h12.le]
      exact (div_lt_div_of_pos_left hnum2_pos hden1_pos (by linarith [hv_s h12])).trans_le
        (div_le_div_of_nonneg_right hnum_le hden1_pos.le)
    · have hnum_lt : A + r (σ i₂) * v k₀ (σ i₂) < A + r (σ i₁) * v k₀ (σ i₁) := by
        linarith [hrv_s h12]
      exact (div_le_div_of_nonneg_left hnum2_pos.le hden1_pos
        (by linarith [(hvc k₀).1 h12.le])).trans_lt (div_lt_div_of_pos_right hnum_lt hden1_pos)
  have hseq_prefix : ∀ i (hi : i ≤ min q n),
      seq i = chainPrefix σ ⟨i, Nat.lt_succ_of_le (hi.trans (min_le_right q n))⟩ := by
    intro i hi; induction i with
    | zero => simp [hrun.1]
    | succ j ih =>
      have hj : j < min q n := Nat.lt_of_succ_le hi
      let idx : Fin n := ⟨j, lt_of_lt_of_le hj (min_le_right q n)⟩
      have hjq : idx.val + 1 ≤ q := Nat.succ_le_of_lt (lt_of_lt_of_le hj (min_le_left q n))
      have hj_eq : seq j = chainPrefix σ idx.castSucc := ih hj.le
      have hnot_idx : σ idx ∉ seq j := hj_eq ▸ notMem_chainPrefix_castSucc σ idx
      have hcand_idx := hj_eq ▸ chainPrefix_mem_greedyCandidates_cardFamily σ idx hjq
      rcases hrun.2.1 j with ⟨hemp, _⟩ | ⟨m, hm, hstep_eq, hmax⟩
      · exact False.elim ((Finset.ne_empty_of_mem hcand_idx) hemp)
      · have hidx_le := le_symm_of_mem_greedyCandidates_chainPrefix σ idx (hj_eq ▸ hm)
        have hm_eq : m = σ idx := by
          rcases eq_or_lt_of_le hidx_le with heq | hlt
          · exact ((congrArg σ heq).trans (σ.apply_symm_apply m)).symm
          · have hm_not' : σ (σ.symm m) ∉ seq j := by
              simpa using (mem_greedyCandidates_iff.mp hm).2.1
            have hlt_marg := hstrict_step hnot_idx hm_not' hlt
            rw [σ.apply_symm_apply m] at hlt_marg
            exact False.elim (hlt_marg.not_ge (hmax (σ idx) hcand_idx))
        rw [hstep_eq, hm_eq, hj_eq, ← chainPrefix_succ]; rfl
  have hout_card := card_out_eq_min_of_equiv σ hrun
  obtain ⟨k_end, _, rfl⟩ := hrun.2.2
  have hkend_ge : min q n ≤ k_end := by
    by_contra hlt; push Not at hlt
    have hc : (seq k_end).card = k_end := by rw [hseq_prefix k_end hlt.le, card_chainPrefix]
    omega
  let outPref : Finset N := chainPrefix σ ⟨min q n, Nat.lt_succ_of_le (min_le_right q n)⟩
  have hsub_end : outPref ⊆ seq k_end := by
    dsimp [outPref]; rw [← hseq_prefix (min q n) le_rfl]; exact hrun.seq_mono hkend_ge
  have hc_pref : outPref.card = min q n := card_chainPrefix σ _
  have hout_eq := (Finset.eq_of_subset_of_card_le hsub_end (hout_card.trans hc_pref.symm).le).symm
  refine ⟨hout_eq, ?_⟩; rw [hout_eq]
  exact (mmnlRevenue_chainPrefix_isGreedyFamilyRun_of_isValueConscious hvc hp
    (fun i ↦ (hr i).le) hv₀ hv q).2.2 hmono
end ValueConsciousGreedy

/-- Non-monotone value-conscious MMNL instance (`M = Fin 1`, `N = Fin 2`, `p = ![1]`,
`r = ![10, 1 / 2]`, `v₀ = ![1]`, `v 0 = ![1, 2]`, `q = 2`) where every greedy trajectory on
`cardFamily 2` terminates at `{0, 1}` with revenue `11 / 4 < 5 = mmnlRevenue p r v₀ v {0}`. -/
theorem counterexample_valueConscious_greedyOut_not_optimal :
    let p : Fin 1 → ℝ := ![1]
    let r : Fin 2 → ℝ := ![10, 1 / 2]
    let v₀ : Fin 1 → ℝ := ![1]
    let v : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 2]
    (∀ k, 0 < p k) ∧ (∀ i, 0 < r i) ∧ (∀ k, 0 < v₀ k) ∧ (∀ k i, 0 < v k i) ∧
      IsValueConscious (Equiv.refl (Fin 2)) r v ∧ ({0} : Finset (Fin 2)) ∈ cardFamily 2 ∧
      ∀ (seq : ℕ → Finset (Fin 2)) (out : Finset (Fin 2)),
        IsGreedyFamilyRun (mmnlRevenue p r v₀ v) Finset.univ (cardFamily 2) seq out →
          mmnlRevenue p r v₀ v out < mmnlRevenue p r v₀ v {0} := by
  dsimp only
  let p : Fin 1 → ℝ := ![1]; let r : Fin 2 → ℝ := ![10, 1 / 2]
  let v₀ : Fin 1 → ℝ := ![1]; let v : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 2]
  have hp : ∀ k, 0 < p k := fun k ↦ by fin_cases k; norm_num [p]
  have hr : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hv₀ : ∀ k, 0 < v₀ k := fun k ↦ by fin_cases k; norm_num [v₀]
  have hv : ∀ k i, 0 < v k i := fun k i ↦ by fin_cases k; fin_cases i <;> norm_num [v]
  have hvc : IsValueConscious (Equiv.refl (Fin 2)) r v := fun k ↦ by
    fin_cases k; refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> (fin_cases i <;> fin_cases j <;>
      first | exact False.elim ((by decide : ¬ _) hij) | norm_num [r, v])
  refine ⟨hp, hr, hv₀, hv, hvc, by rw [mem_cardFamily_iff]; decide, fun seq out hrun ↦ ?_⟩
  have hcard : out.card = 2 := card_out_eq_min_of_equiv (Equiv.refl (Fin 2)) hrun
  have hout_univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ out) (by simp [hcard])
  have huniv_eq : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [hout_univ, huniv_eq, mmnlRevenue_def, mmnlRevenue_def, Fin.sum_univ_one, Fin.sum_univ_one,
    mnlRevenue_eq_singleRatio, mnlRevenue_eq_singleRatio, singleRatio_def, singleRatio_def,
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
  norm_num [p, r, v₀, v]
end ValueConscious

/-! ### Concrete two-segment three-product MMNL witness -/

section Witness

/-- Concrete non-degenerate two-segment (`Fin 2`) three-product (`Fin 3`) MMNL instance with
distinct positive revenues `r = ![6, 5, 4]`, distinct segment preference profiles, and cap `q = 2`
jointly inhabiting the ratio condition, submodularity and monotonicity on `cardFamily 2`, value
consciousness, and the `(1 - exp (-1))` and exact greedy guarantees. -/
theorem exists_mmnl_assortment_greedy_witness :
    ∃ (p : Fin 2 → ℝ) (r : Fin 3 → ℝ) (v₀ : Fin 2 → ℝ) (v : Fin 2 → Fin 3 → ℝ),
      (∀ k, 0 < p k) ∧ ∑ k : Fin 2, p k = 1 ∧ StrictAnti r ∧ (∀ i, 0 < r i) ∧
        (∀ k, 0 < v₀ k) ∧ (∀ k i, 0 < v k i) ∧ v 0 ≠ v 1 ∧
        (∀ S ∈ cardFamily 2, S.Nonempty →
          Finset.univ.sup' Finset.univ_nonempty r / Finset.univ.inf' Finset.univ_nonempty r ≤
            1 + (1 - maxPurchaseProb Finset.univ_nonempty v₀ v S) /
              maxPurchaseProb Finset.univ_nonempty v₀ v S) ∧
        IsSubmodularOver (mmnlRevenue p r v₀ v) (cardFamily 2) ∧
        IsMonotoneOver (mmnlRevenue p r v₀ v) (cardFamily 2) ∧
        IsValueConscious (Equiv.refl (Fin 3)) r v ∧
        0 < mmnlRevenue p r v₀ v ({0, 1} : Finset (Fin 3)) ∧
        (1 - Real.exp (-1)) * mmnlRevenue p r v₀ v ({0, 1} : Finset (Fin 3)) ≤ mmnlRevenue p r v₀ v
          (greedyFamilyOut (mmnlRevenue p r v₀ v) Finset.univ (cardFamily 2)) ∧
        ∀ S ∈ cardFamily 2, mmnlRevenue p r v₀ v S ≤ mmnlRevenue p r v₀ v
          (greedyFamilyOut (mmnlRevenue p r v₀ v) Finset.univ (cardFamily 2)) := by
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let r : Fin 3 → ℝ := ![6, 5, 4]
  let v₀ : Fin 2 → ℝ := ![25, 24]
  let v : Fin 2 → Fin 3 → ℝ := fun k ↦ if k = 0 then ![10, 11, 12] else ![8, 9, 10]
  have hp : ∀ k, 0 < p k := fun k ↦ by fin_cases k <;> norm_num [p]
  have hpsum : ∑ k : Fin 2, p k = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  have hr_anti : StrictAnti r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact False.elim ((by decide : ¬ _) hij) | norm_num [r]
  have hr : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hv₀ : ∀ k, 0 < v₀ k := fun k ↦ by fin_cases k <;> norm_num [v₀]
  have hv : ∀ k i, 0 < v k i := fun k i ↦ by fin_cases k <;> fin_cases i <;> norm_num [v]
  have hv_ne : v 0 ≠ v 1 := fun heq ↦ by have h0 := congr_fun heq 0; norm_num [v] at h0
  have hrmax : Finset.univ.sup' Finset.univ_nonempty r = 6 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [r])
      (Finset.le_sup' r (Finset.mem_univ (0 : Fin 3)))
  have hrmin : Finset.univ.inf' Finset.univ_nonempty r = 4 :=
    le_antisymm (Finset.inf'_le r (Finset.mem_univ (2 : Fin 3)))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [r])
  have hmul_seg : ∀ (k : Fin 2), ∀ S ∈ cardFamily (N := Fin 3) 2,
      Finset.univ.sup' Finset.univ_nonempty r * mnlPurchaseProb (v₀ k) (v k) S ≤
        Finset.univ.inf' Finset.univ_nonempty r := by
    intro k S hS
    have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast mem_cardFamily_iff.mp hS
    have hden := singleRatio_denom_pos (S := S) (fun i _ ↦ hv k i) (Or.inl (hv₀ k))
    rw [hrmax, hrmin, mnlPurchaseProb_eq_singleRatio, singleRatio_def, mul_div_assoc',
      div_le_iff₀ hden]
    have hns := Finset.sum_le_card_nsmul S (v k) 12 fun i _ ↦ by
      fin_cases k <;> fin_cases i <;> norm_num [v]
    have hv0_ge : (24 : ℝ) ≤ v₀ k := by fin_cases k <;> norm_num [v₀]
    simp only [nsmul_eq_mul] at hns; linarith
  have hmul : ∀ S ∈ cardFamily (N := Fin 3) 2,
      Finset.univ.sup' Finset.univ_nonempty r * maxPurchaseProb Finset.univ_nonempty v₀ v S ≤
        Finset.univ.inf' Finset.univ_nonempty r := by
    intro S hS; rw [maxPurchaseProb_def, hrmax]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ mnlPurchaseProb (v₀ k) (v k) S) ≤
        Finset.univ.inf' Finset.univ_nonempty r / 6 :=
      Finset.sup'_le _ _ fun k _ ↦ by have hk := hmul_seg k S hS; rw [hrmax] at hk; linarith
    linarith
  have hratio : ∀ S ∈ cardFamily (N := Fin 3) 2, S.Nonempty →
      Finset.univ.sup' Finset.univ_nonempty r / Finset.univ.inf' Finset.univ_nonempty r ≤
        1 + (1 - maxPurchaseProb Finset.univ_nonempty v₀ v S) /
          maxPurchaseProb Finset.univ_nonempty v₀ v S := fun S hS hne ↦
    (ratio_le_one_add_maxPurchaseProb_odds_iff Finset.univ_nonempty Finset.univ_nonempty
      hv₀ hv hr hne).mpr (hmul S hS)
  have hseg_ms := fun k ↦ mnlRevenue_monotone_submodular_of_mul_purchaseProb_le
    Finset.univ_nonempty (hv₀ k) (hv k) (isLowerSet_cardFamily 2) (hmul_seg k)
  have hmono := mmnlRevenue_isMonotoneOver (fun k ↦ (hp k).le) fun k ↦ (hseg_ms k).1
  have hsub := mmnlRevenue_isSubmodularOver (fun k ↦ (hp k).le) fun k ↦ (hseg_ms k).2
  have hvc : IsValueConscious (Equiv.refl (Fin 3)) r v := fun k ↦ by
    fin_cases k <;> refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> (fin_cases i <;> fin_cases j <;>
      first | exact False.elim ((by decide : ¬ _) hij) | norm_num [r, v])
  have hstrict0 : StrictMono (fun i ↦ v 0 (Equiv.refl (Fin 3) i)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact False.elim ((by decide : ¬ _) hij) | norm_num [v]
  have h01_mem : ({0, 1} : Finset (Fin 3)) ∈ cardFamily 2 := by rw [mem_cardFamily_iff]; decide
  have hpos : 0 < mmnlRevenue p r v₀ v ({0, 1} : Finset (Fin 3)) := by
    rw [mmnlRevenue_def, Fin.sum_univ_two, mnlRevenue_eq_singleRatio, mnlRevenue_eq_singleRatio,
      singleRatio_def, singleRatio_def]
    have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
    rw [Finset.sum_insert h01, Finset.sum_singleton, Finset.sum_insert h01, Finset.sum_singleton,
      Finset.sum_insert h01, Finset.sum_singleton, Finset.sum_insert h01, Finset.sum_singleton]
    norm_num [p, r, v₀, v]
  have happrox := (mmnlRevenue_greedyFamilyOut_approx_of_ratio Finset.univ_nonempty
    Finset.univ_nonempty (by norm_num) (fun k ↦ (hp k).le) hv₀ hv hr hratio h01_mem).2
  have hopt := (mmnlRevenue_greedy_optimal_of_strict_valueConscious hvc (fun k ↦ (hp k).le)
    hr hv₀ hv (hp 0) (Or.inl hstrict0) (greedyFamilyOut_isGreedyFamilyRun _ _ _) hmono).2
  exact ⟨p, r, v₀, v, hp, hpsum, hr_anti, hr, hv₀, hv, hv_ne, hratio, hsub, hmono, hvc,
    hpos, happrox, hopt⟩
end Witness
end Papers.arxiv_2012_07235
