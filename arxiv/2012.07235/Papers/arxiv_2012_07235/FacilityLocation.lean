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

public import PaperLib.Optimization.Combinatorial.LovaszExtension
public import Papers.arxiv_2012_07235.Submodularity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `p`-Choice Facility Location Problem and Submodular Ratio Decomposition

Application of single-ratio and multiple-ratio submodularity theory to the `p`-choice facility
location problem and to submodular decompositions of fractional 0–1 minimization objectives:

1. **Homogeneous and shifted facility location objectives**: single-segment and multi-segment
   market share (`facilitySegmentShare`, `facilityMarketShare`), sum-swap identity
   (`facilityMarketShare_eq_swap_sum`), non-submodularity under three distinct weights
   (`facilitySegmentShare_not_isSubmodularOver_of_three_distinct`), and the `δ`-scaled shift
   (`facilityVMin`, `shiftedFacilitySegment`, `shiftedFacilityObj`) agreeing on `{S | S.card = p}`
   (`shiftedFacilityObj_eq_facilityMarketShare_of_card`).
2. **Cardinality relaxation and standalone-ratio monotonicity**: monotonicity and submodularity over
   `cardFamily p` (`shiftedFacilitySegment_monotone_submodular_of_pChoice`,
   `shiftedFacilityObj_monotone_submodular_of_pChoice`), subset extension and equal optima
   (`shiftedFacilityObj_relaxation_eq`, `sSup_shiftedFacilityObj_cardFamily_eq`), and uniform
   utilities and weights (`shiftedFacilitySegment_pChoice_of_const`).
3. **Utility–weight spread condition and greedy approximation**: spread bound
   `vMax / vMin ≤ wMin / wMax + 1` implying monotonicity and submodularity over `cardFamily p`
   (`shiftedFacilitySegment_monotone_submodular_of_spread`), `(1 - (1 - 1 / p) ^ p)` and
   `(1 - exp (-1))` greedy guarantees (`facilityMarketShare_greedy_approx_of_spread`,
   `facilityMarketShare_greedyFamilyOut_approx_of_spread`), and a `Fin 2 × Fin 3` witness
   (`exists_facilityLocation_greedy_witness`).
4. **Lovász extension epigraph and submodular ratio decomposition**: cutting-plane epigraph
   characterization (`lovaszExtension_le_iff_forall_basePolyhedron`,
   `submodular_epigraph_indicatorVec_iff`), decomposition of `singleRatio a b₀ b` into a
   polymatroid ratio `singleRatioSubmodPart` with convex `lovaszExtension` plus a nonnegative
   remainder `singleRatioRemPart` (`singleRatio_eq_submodPart_add_remPart`,
   `isPolymatroidFn_singleRatioSubmodPart`, `convexOn_lovaszExtension_singleRatioSubmodPart`), and
   a `Fin 3` witness (`exists_not_submodular_singleRatio_decomposition_fin_three`).

## Main declarations

* `Papers.arxiv_2012_07235.facilitySegmentShare`,
  `Papers.arxiv_2012_07235.facilityMarketShare`,
  `Papers.arxiv_2012_07235.facilityMarketShare_eq_swap_sum`,
  `Papers.arxiv_2012_07235.facilitySegmentShare_not_isSubmodularOver_of_three_distinct`,
  `Papers.arxiv_2012_07235.facilityVMin`,
  `Papers.arxiv_2012_07235.shiftedFacilitySegment`,
  `Papers.arxiv_2012_07235.shiftedFacilitySegment_denom_eq_of_card`,
  `Papers.arxiv_2012_07235.shiftedFacilitySegment_eq_facilitySegmentShare_of_card`,
  `Papers.arxiv_2012_07235.shiftedFacilityObj`,
  `Papers.arxiv_2012_07235.shiftedFacilityObj_eq_facilityMarketShare_of_card`.
* `Papers.arxiv_2012_07235.shiftedFacilitySegment_monotone_submodular_of_pChoice`,
  `Papers.arxiv_2012_07235.shiftedFacilityObj_monotone_submodular_of_pChoice`,
  `Papers.arxiv_2012_07235.shiftedFacilityObj_relaxation_eq`,
  `Papers.arxiv_2012_07235.sSup_shiftedFacilityObj_cardFamily_eq`,
  `Papers.arxiv_2012_07235.shiftedFacilitySegment_pChoice_of_const`.
* `Papers.arxiv_2012_07235.shiftedFacilitySegment_monotone_submodular_of_spread`,
  `Papers.arxiv_2012_07235.facilityMarketShare_greedy_approx_of_pChoice`,
  `Papers.arxiv_2012_07235.facilityMarketShare_greedy_approx_of_spread`,
  `Papers.arxiv_2012_07235.facilityMarketShare_greedyFamilyOut_approx_of_spread`,
  `Papers.arxiv_2012_07235.exists_facilityLocation_greedy_witness`.
* `Papers.arxiv_2012_07235.lovaszExtension_le_iff_forall_basePolyhedron`,
  `Papers.arxiv_2012_07235.submodular_epigraph_indicatorVec_iff`,
  `Papers.arxiv_2012_07235.singleRatio_decomp_of_univ_le_inf`,
  `Papers.arxiv_2012_07235.singleRatioSubmodPart`,
  `Papers.arxiv_2012_07235.singleRatioRemPart`,
  `Papers.arxiv_2012_07235.singleRatio_eq_submodPart_add_remPart`,
  `Papers.arxiv_2012_07235.isPolymatroidFn_singleRatioSubmodPart`,
  `Papers.arxiv_2012_07235.convexOn_lovaszExtension_singleRatioSubmodPart`,
  `Papers.arxiv_2012_07235.singleRatio_submodPart_epigraph_lower_bound`,
  `Papers.arxiv_2012_07235.exists_not_submodular_singleRatio_decomposition_fin_three`.

## Source correspondence

* `0-1fractional_programming-FINAL.tex` (`arXiv:2012.07235v1`, `2020-12-13`):
  * Section 4.2 (Eqs. (11)–(12)): `facilitySegmentShare`,
    `facilityMarketShare`, `facilityMarketShare_eq_swap_sum`,
    `facilityMarketShare_eq_multiRatioObj`,
    `facilitySegmentShare_not_isSubmodularOver_of_three_distinct`, `facilityVMin`,
    `facilityVMin_pos`, `sub_facilityVMin_pos`, `shiftedFacilitySegment`,
    `shiftedFacilitySegment_denom_eq_of_card`,
    `shiftedFacilitySegment_eq_facilitySegmentShare_of_card`, `shiftedFacilityObj`,
    `shiftedFacilityObj_eq_facilityMarketShare_of_card`.
  * Section 4.2 (Eq. (13), cardinality relaxation, uniform benchmark):
    `shiftedFacilitySegment_monotone_submodular_of_pChoice`,
    `shiftedFacilityObj_monotone_submodular_of_pChoice`, `shiftedFacilityObj_relaxation_eq`,
    `sSup_shiftedFacilityObj_cardFamily_eq`, `shiftedFacilitySegment_pChoice_of_const`,
    `shiftedFacilitySegment_monotone_submodular_of_const`.
  * Section 4.2 (Proposition 7, Eq. (14), greedy):
    `shiftedFacilitySegment_monotone_submodular_of_spread`,
    `facilityMarketShare_greedy_approx_of_pChoice`, `facilityMarketShare_greedy_approx_of_spread`,
    `facilityMarketShare_greedyFamilyOut_approx_of_spread`,
    `exists_facilityLocation_greedy_witness`.
  * Section 4.3 (minimization, Lovász epigraph, ratio decomposition):
    `lovaszExtension_le_iff_forall_basePolyhedron`, `submodular_epigraph_indicatorVec_iff`,
    `singleRatio_decomp_of_univ_le_inf`, `singleRatioSubmodPart`, `singleRatioRemPart`,
    `singleRatio_eq_submodPart_add_remPart`, `isPolymatroidFn_singleRatioSubmodPart`,
    `convexOn_lovaszExtension_singleRatioSubmodPart`, `singleRatio_submodPart_epigraph_lower_bound`,
    `exists_not_submodular_singleRatio_decomposition_fin_three`.
-/

public section

namespace Papers.arxiv_2012_07235

/-! ### Section 4.2: Homogeneous and shifted `p`-choice facility location objectives -/

section Objectives

/-- Weighted market-share ratio `(∑ i ∈ S, v i * w i) / (∑ i ∈ S, v i)` of a single customer
segment for facility weights `w : N → ℝ` and location utilities `v : N → ℝ`. -/
@[expose] noncomputable def facilitySegmentShare {N : Type*} (w v : N → ℝ) (S : Finset N) : ℝ :=
  (∑ i ∈ S, v i * w i) / ∑ i ∈ S, v i

theorem facilitySegmentShare_def {N : Type*} (w v : N → ℝ) (S : Finset N) :
    facilitySegmentShare w v S = (∑ i ∈ S, v i * w i) / ∑ i ∈ S, v i := rfl

/-- `facilitySegmentShare w v` coincides with `singleRatio (fun i ↦ v i * w i) 0 v`. -/
theorem facilitySegmentShare_eq_singleRatio {N : Type*} (w v : N → ℝ) (S : Finset N) :
    facilitySegmentShare w v S = singleRatio (fun i ↦ v i * w i) 0 v S := by
  rw [facilitySegmentShare_def, singleRatio_def, zero_add]

@[simp, grind =] theorem facilitySegmentShare_empty {N : Type*} (w v : N → ℝ) :
    facilitySegmentShare w v ∅ = 0 := by simp [facilitySegmentShare_def]

/-- Total weighted market share `∑ k : M, d k * facilitySegmentShare w (v k) S` across customer
demand points `k : M` with demands `d : M → ℝ`, weights `w : N → ℝ`, and utilities
`v : M → N → ℝ`. -/
@[expose] noncomputable def facilityMarketShare {M N : Type*} [Fintype M]
    (d : M → ℝ) (w : N → ℝ) (v : M → N → ℝ) (S : Finset N) : ℝ :=
  ∑ k : M, d k * facilitySegmentShare w (v k) S

theorem facilityMarketShare_def {M N : Type*} [Fintype M]
    (d : M → ℝ) (w : N → ℝ) (v : M → N → ℝ) (S : Finset N) :
    facilityMarketShare d w v S = ∑ k : M, d k * facilitySegmentShare w (v k) S := rfl

@[simp, grind =] theorem facilityMarketShare_empty {M N : Type*} [Fintype M]
    (d : M → ℝ) (w : N → ℝ) (v : M → N → ℝ) :
    facilityMarketShare d w v ∅ = 0 := by simp [facilityMarketShare_def]

/-- Interchanging the facility and customer-segment sums rewrites `facilityMarketShare d w v S` as
`∑ i ∈ S, w i * ∑ k : M, d k * (v k i / ∑ j ∈ S, v k j)`. -/
theorem facilityMarketShare_eq_swap_sum {M N : Type*} [Fintype M]
    (d : M → ℝ) (w : N → ℝ) (v : M → N → ℝ) (S : Finset N) :
    facilityMarketShare d w v S = ∑ i ∈ S, w i * ∑ k : M, d k * (v k i / ∑ j ∈ S, v k j) := by
  have hswap : ∑ i ∈ S, w i * ∑ k : M, d k * (v k i / ∑ j ∈ S, v k j) =
      ∑ k : M, ∑ i ∈ S, w i * (d k * (v k i / ∑ j ∈ S, v k j)) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap, facilityMarketShare_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [facilitySegmentShare_def]; simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `facilityMarketShare d w v` is an instance of `multiRatioObj` with `b₀ = 0`. -/
theorem facilityMarketShare_eq_multiRatioObj {M N : Type*} [Fintype M]
    (d : M → ℝ) (w : N → ℝ) (v : M → N → ℝ) (S : Finset N) :
    facilityMarketShare d w v S = multiRatioObj (fun k i ↦ d k * (v k i * w i)) 0 v S := by
  rw [facilityMarketShare_def, multiRatioObj_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [facilitySegmentShare_def, singleRatio_def, Pi.zero_apply, zero_add, mul_div_assoc',
    Finset.mul_sum]

/-- Because `facilitySegmentShare w v` is homogeneous (`b₀ = 0`) with standalone ratios
`(v i * w i) / v i = w i`, it fails to be submodular over any downward-closed family `ℱ` containing
a set `S ∈ ℱ` that attains at least three distinct weights `w i`, whenever `0 < v i` for all `i`. -/
theorem facilitySegmentShare_not_isSubmodularOver_of_three_distinct {N : Type*} [DecidableEq N]
    {w v : N → ℝ} {ℱ : Set (Finset N)} {S : Finset N}
    (hv : ∀ i, 0 < v i) (hℱ : IsLowerSet ℱ) (hS : S ∈ ℱ) (h3 : 3 ≤ (S.image w).card) :
    ¬ IsSubmodularOver (facilitySegmentShare w v) ℱ := by
  have himg : S.image (fun i ↦ v i * w i / v i) = S.image w :=
    Finset.image_congr fun i _ ↦ mul_div_cancel_left₀ (w i) (hv i).ne'
  rw [funext (facilitySegmentShare_eq_singleRatio w v)]
  exact singleRatio_not_isSubmodularOver_of_three_distinct_ratios hv hℱ hS (himg.symm ▸ h3)

/-- Scaled minimum utility `δ * Finset.univ.inf' hN v` shifting the homogeneous facility location
denominator into a strictly positive non-homogeneous form. -/
@[expose] noncomputable def facilityVMin {N : Type*} [Fintype N]
    (hN : (Finset.univ : Finset N).Nonempty) (δ : ℝ) (v : N → ℝ) : ℝ :=
  δ * Finset.univ.inf' hN v

theorem facilityVMin_def {N : Type*} [Fintype N]
    (hN : (Finset.univ : Finset N).Nonempty) (δ : ℝ) (v : N → ℝ) :
    facilityVMin hN δ v = δ * Finset.univ.inf' hN v := rfl

/-- When `0 < δ` and `0 < v i` for all `i`, `facilityVMin hN δ v` is strictly positive. -/
theorem facilityVMin_pos {N : Type*} [Fintype N] (hN : (Finset.univ : Finset N).Nonempty)
    {δ : ℝ} {v : N → ℝ} (hδ : 0 < δ) (hv : ∀ i, 0 < v i) : 0 < facilityVMin hN δ v :=
  mul_pos hδ ((Finset.lt_inf'_iff hN).mpr fun i _ ↦ hv i)

/-- When `δ < 1` and `0 < v i` for all `i`, `facilityVMin hN δ v < v j` for every location `j`. -/
theorem facilityVMin_lt {N : Type*} [Fintype N] (hN : (Finset.univ : Finset N).Nonempty)
    {δ : ℝ} {v : N → ℝ} (hδ : δ < 1) (hv : ∀ i, 0 < v i) (j : N) :
    facilityVMin hN δ v < v j :=
  (mul_lt_of_lt_one_left ((Finset.lt_inf'_iff hN).mpr fun i _ ↦ hv i) hδ).trans_le
    (Finset.inf'_le v (Finset.mem_univ j))

/-- When `δ < 1` and `0 < v i` for all `i`, `0 < v j - facilityVMin hN δ v` for every `j`. -/
theorem sub_facilityVMin_pos {N : Type*} [Fintype N] (hN : (Finset.univ : Finset N).Nonempty)
    {δ : ℝ} {v : N → ℝ} (hδ : δ < 1) (hv : ∀ i, 0 < v i) (j : N) :
    0 < v j - facilityVMin hN δ v := sub_pos.mpr (facilityVMin_lt hN hδ hv j)

/-- For a constant utility profile `v i = vConst`, `facilityVMin hN δ v = δ * vConst`. -/
theorem facilityVMin_eq_of_const {N : Type*} [Fintype N] (hN : (Finset.univ : Finset N).Nonempty)
    (δ : ℝ) {v : N → ℝ} {vConst : ℝ} (hv : ∀ i, v i = vConst) :
    facilityVMin hN δ v = δ * vConst := by
  rw [facilityVMin_def]; congr 1; have ⟨i₀, hi₀⟩ := hN
  exact le_antisymm ((Finset.inf'_le v hi₀).trans_eq (hv i₀))
    (Finset.le_inf' hN v fun i _ ↦ (hv i).symm.le)

/-- Shifted non-homogeneous segment market-share ratio:
`singleRatio (fun i ↦ v i * w i) ((p : ℝ) * vMin) (fun i ↦ v i - vMin) S`. -/
@[expose] noncomputable def shiftedFacilitySegment {N : Type*}
    (w v : N → ℝ) (vMin : ℝ) (p : ℕ) (S : Finset N) : ℝ :=
  singleRatio (fun i ↦ v i * w i) ((p : ℝ) * vMin) (fun i ↦ v i - vMin) S

theorem shiftedFacilitySegment_def {N : Type*} (w v : N → ℝ) (vMin : ℝ) (p : ℕ) (S : Finset N) :
    shiftedFacilitySegment w v vMin p S =
      singleRatio (fun i ↦ v i * w i) ((p : ℝ) * vMin) (fun i ↦ v i - vMin) S := rfl

theorem shiftedFacilitySegment_apply {N : Type*} (w v : N → ℝ) (vMin : ℝ) (p : ℕ) (S : Finset N) :
    shiftedFacilitySegment w v vMin p S =
      (∑ i ∈ S, v i * w i) / ((p : ℝ) * vMin + ∑ i ∈ S, (v i - vMin)) := singleRatio_def _ _ _ S

@[simp, grind =] theorem shiftedFacilitySegment_empty {N : Type*} (w v : N → ℝ) (vMin : ℝ) (p : ℕ) :
    shiftedFacilitySegment w v vMin p ∅ = 0 := singleRatio_empty _ _ _

/-- When `1 ≤ p`, `0 < vMin`, and `vMin < v i` on `S`, the shifted denominator is positive. -/
theorem shiftedFacilitySegment_denom_pos {N : Type*} {v : N → ℝ} {vMin : ℝ} {p : ℕ} {S : Finset N}
    (hp : 1 ≤ p) (hvMin : 0 < vMin) (hv : ∀ i ∈ S, vMin < v i) :
    0 < (p : ℝ) * vMin + ∑ i ∈ S, (v i - vMin) :=
  singleRatio_denom_pos (fun i hi ↦ sub_pos.mpr (hv i hi))
    (Or.inl (mul_pos (Nat.cast_pos.mpr (by omega)) hvMin))

/-- On any subset `S` with `S.card = p`, `(p : ℝ) * vMin + ∑ i ∈ S, (v i - vMin) = ∑ i ∈ S, v i`. -/
theorem shiftedFacilitySegment_denom_eq_of_card {N : Type*} (v : N → ℝ) (vMin : ℝ) {p : ℕ}
    {S : Finset N} (hS : S.card = p) : (p : ℝ) * vMin + ∑ i ∈ S, (v i - vMin) = ∑ i ∈ S, v i := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hS]; ring

/-- On `{S | S.card = p}`, `shiftedFacilitySegment` agrees with `facilitySegmentShare`. -/
theorem shiftedFacilitySegment_eq_facilitySegmentShare_of_card {N : Type*} (w v : N → ℝ) (vMin : ℝ)
    {p : ℕ} {S : Finset N} (hS : S.card = p) :
    shiftedFacilitySegment w v vMin p S = facilitySegmentShare w v S := by
  rw [shiftedFacilitySegment_apply, facilitySegmentShare_def,
    shiftedFacilitySegment_denom_eq_of_card v vMin hS]

/-- Shifted non-homogeneous `p`-choice facility location objective across all customer segments:
`∑ k : M, d k * shiftedFacilitySegment w (v k) (vMin k) p S`. -/
@[expose] noncomputable def shiftedFacilityObj {M N : Type*} [Fintype M]
    (d : M → ℝ) (w : N → ℝ) (v : M → N → ℝ) (vMin : M → ℝ) (p : ℕ) (S : Finset N) : ℝ :=
  ∑ k : M, d k * shiftedFacilitySegment w (v k) (vMin k) p S

theorem shiftedFacilityObj_def {M N : Type*} [Fintype M] (d : M → ℝ) (w : N → ℝ) (v : M → N → ℝ)
    (vMin : M → ℝ) (p : ℕ) (S : Finset N) : shiftedFacilityObj d w v vMin p S =
      ∑ k : M, d k * shiftedFacilitySegment w (v k) (vMin k) p S := rfl

@[simp, grind =] theorem shiftedFacilityObj_empty {M N : Type*} [Fintype M] (d : M → ℝ) (w : N → ℝ)
    (v : M → N → ℝ) (vMin : M → ℝ) (p : ℕ) : shiftedFacilityObj d w v vMin p ∅ = 0 := by
  simp [shiftedFacilityObj_def]

/-- `shiftedFacilityObj` coincides with `multiRatioObj` with numerators `d k * (v k i * w i)`,
intercepts `(p : ℝ) * vMin k`, and denominator weights `v k i - vMin k`. -/
theorem shiftedFacilityObj_eq_multiRatioObj {M N : Type*} [Fintype M] (d : M → ℝ) (w : N → ℝ)
    (v : M → N → ℝ) (vMin : M → ℝ) (p : ℕ) (S : Finset N) : shiftedFacilityObj d w v vMin p S =
      multiRatioObj (fun k i ↦ d k * (v k i * w i)) (fun k ↦ (p : ℝ) * vMin k)
        (fun k i ↦ v k i - vMin k) S := by
  rw [shiftedFacilityObj_def, multiRatioObj_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [shiftedFacilitySegment_apply, singleRatio_def, mul_div_assoc', Finset.mul_sum]

/-- On `{S | S.card = p}`, `shiftedFacilityObj` coincides with `facilityMarketShare`. -/
theorem shiftedFacilityObj_eq_facilityMarketShare_of_card {M N : Type*} [Fintype M] (d : M → ℝ)
    (w : N → ℝ) (v : M → N → ℝ) (vMin : M → ℝ) {p : ℕ} {S : Finset N} (hS : S.card = p) :
    shiftedFacilityObj d w v vMin p S = facilityMarketShare d w v S := by
  simp only [shiftedFacilityObj_def, facilityMarketShare_def,
    shiftedFacilitySegment_eq_facilitySegmentShare_of_card _ _ _ hS]

end Objectives

/-! ### Cardinality relaxation and standalone-ratio monotonicity condition -/

section Relaxation

/-- If `1 ≤ p`, `0 < vMin`, `vMin < v i` for all `i`, and every `S ∈ cardFamily p` satisfies
`shiftedFacilitySegment w v vMin p S ≤ (v i * w i) / (v i - vMin)` for all `i : N`, then
`shiftedFacilitySegment w v vMin p` is both monotone and submodular over `cardFamily p`. -/
theorem shiftedFacilitySegment_monotone_submodular_of_pChoice {N : Type*} [DecidableEq N]
    {w v : N → ℝ} {vMin : ℝ} {p : ℕ} (hp : 1 ≤ p) (hvMin : 0 < vMin) (hv : ∀ i, vMin < v i)
    (hpChoice : ∀ S ∈ cardFamily p, ∀ i : N,
      shiftedFacilitySegment w v vMin p S ≤ (v i * w i) / (v i - vMin)) :
    IsMonotoneOver (shiftedFacilitySegment w v vMin p) (cardFamily p) ∧
      IsSubmodularOver (shiftedFacilitySegment w v vMin p) (cardFamily p) := by
  have hA1 : ∀ S ∈ cardFamily (N := N) p, 0 < (p : ℝ) * vMin + ∑ i ∈ S, (v i - vMin) :=
    fun S _ ↦ shiftedFacilitySegment_denom_pos hp hvMin fun i _ ↦ hv i
  have hb : ∀ i, 0 < v i - vMin := fun i ↦ sub_pos.mpr (hv i)
  have hℱ : IsLowerSet (cardFamily (N := N) p) := isLowerSet_cardFamily p
  rw [funext (shiftedFacilitySegment_def w v vMin p)]
  exact ⟨singleRatio_isMonotoneOver_of_max_le_min hA1 hb hℱ hpChoice,
    singleRatio_isSubmodularOver_of_max_le_min hA1 hb hℱ hpChoice⟩

/-- When `1 ≤ p`, `0 ≤ d k`, `0 < vMin k`, `vMin k < v k i`, and the standalone-ratio bound holds
for every segment `k : M`, `shiftedFacilityObj d w v vMin p` is monotone and submodular over
`cardFamily p`. -/
theorem shiftedFacilityObj_monotone_submodular_of_pChoice {M N : Type*} [Fintype M] [DecidableEq N]
    {d : M → ℝ} {w : N → ℝ} {v : M → N → ℝ} {vMin : M → ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hd : ∀ k, 0 ≤ d k) (hvMin : ∀ k, 0 < vMin k) (hv : ∀ k i, vMin k < v k i)
    (hpChoice : ∀ k : M, ∀ S ∈ cardFamily p, ∀ i : N,
      shiftedFacilitySegment w (v k) (vMin k) p S ≤ (v k i * w i) / (v k i - vMin k)) :
    IsMonotoneOver (shiftedFacilityObj d w v vMin p) (cardFamily p) ∧
      IsSubmodularOver (shiftedFacilityObj d w v vMin p) (cardFamily p) := by
  have hseg := fun k ↦
    shiftedFacilitySegment_monotone_submodular_of_pChoice hp (hvMin k) (hv k) (hpChoice k)
  exact ⟨IsMonotoneOver.sum fun k _ ↦ (hseg k).1.smul (hd k),
    IsSubmodularOver.sum fun k _ ↦ (hseg k).2.smul (hd k)⟩

/-- **Cardinality-Relaxation Extension**: on a finite ground type `N` with `p ≤ Fintype.card N`,
`0 ≤ d k`, and segmentwise monotonicity of `shiftedFacilitySegment w (v k) (vMin k) p` over
`cardFamily p`, every `S ∈ cardFamily p` extends to `T ⊇ S` with `T.card = p` satisfying
`shiftedFacilityObj d w v vMin p S ≤ shiftedFacilityObj d w v vMin p T` and
`shiftedFacilityObj d w v vMin p T = facilityMarketShare d w v T`. -/
theorem shiftedFacilityObj_relaxation_eq {M N : Type*} [Fintype M] [Fintype N]
    {d : M → ℝ} {w : N → ℝ} {v : M → N → ℝ} {vMin : M → ℝ} {p : ℕ}
    (hpN : p ≤ Fintype.card N) (hd : ∀ k, 0 ≤ d k)
    (hmono : ∀ k : M, IsMonotoneOver (shiftedFacilitySegment w (v k) (vMin k) p) (cardFamily p))
    {S : Finset N} (hS : S ∈ cardFamily p) :
    ∃ T : Finset N, S ⊆ T ∧ T.card = p ∧
      shiftedFacilityObj d w v vMin p S ≤ shiftedFacilityObj d w v vMin p T ∧
      shiftedFacilityObj d w v vMin p T = facilityMarketShare d w v T := by
  classical
  have hScard : S.card ≤ p := mem_cardFamily_iff.mp hS
  have hsdiff : p - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]; omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hsdiff
  let T : Finset N := S ∪ R
  have hdisj : Disjoint S R :=
    Finset.disjoint_left.mpr fun _ hxS hxR ↦ (Finset.mem_sdiff.mp (hRsub hxR)).2 hxS
  have hTcard : T.card = p := by rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
  refine ⟨T, Finset.subset_union_left, hTcard, Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (hmono k hS (mem_cardFamily_iff.mpr hTcard.le)
      Finset.subset_union_left) (hd k),
    shiftedFacilityObj_eq_facilityMarketShare_of_card d w v vMin hTcard⟩

/-- Under the hypotheses of `shiftedFacilityObj_relaxation_eq`, maximizing `shiftedFacilityObj`
over `cardFamily p` (`|S| ≤ p`) attains the exact same supremum as maximizing
`facilityMarketShare` over `{T | T.card = p}`. -/
theorem sSup_shiftedFacilityObj_cardFamily_eq {M N : Type*} [Fintype M] [Fintype N]
    {d : M → ℝ} {w : N → ℝ} {v : M → N → ℝ} {vMin : M → ℝ} {p : ℕ}
    (hpN : p ≤ Fintype.card N) (hd : ∀ k, 0 ≤ d k)
    (hmono : ∀ k : M, IsMonotoneOver (shiftedFacilitySegment w (v k) (vMin k) p) (cardFamily p)) :
    sSup (shiftedFacilityObj d w v vMin p '' cardFamily p) =
      sSup (facilityMarketShare d w v '' {T : Finset N | T.card = p}) := by
  obtain ⟨T₀, _, hT₀card, _, _⟩ :=
    shiftedFacilityObj_relaxation_eq hpN hd hmono (empty_mem_cardFamily p)
  have hne_rel : (shiftedFacilityObj d w v vMin p '' cardFamily p).Nonempty :=
    ⟨_, ∅, empty_mem_cardFamily p, rfl⟩
  have hne_eq : (facilityMarketShare d w v '' {T : Finset N | T.card = p}).Nonempty :=
    ⟨_, T₀, hT₀card, rfl⟩
  have hbdd_rel : BddAbove (shiftedFacilityObj d w v vMin p '' cardFamily p) :=
    (Set.toFinite _).bddAbove
  have hbdd_eq : BddAbove (facilityMarketShare d w v '' {T : Finset N | T.card = p}) :=
    (Set.toFinite _).bddAbove
  apply le_antisymm
  · refine csSup_le hne_rel fun _ ⟨S, hS, hval⟩ ↦ ?_
    obtain ⟨T, _, hTcard, hle, heq⟩ := shiftedFacilityObj_relaxation_eq hpN hd hmono hS
    exact (hval ▸ heq ▸ hle).trans (le_csSup hbdd_eq ⟨T, hTcard, rfl⟩)
  · refine csSup_le hne_eq fun _ ⟨T, hTcard, hval⟩ ↦ ?_
    rw [← hval, ← shiftedFacilityObj_eq_facilityMarketShare_of_card d w v vMin hTcard]
    exact le_csSup hbdd_rel ⟨T, mem_cardFamily_iff.mpr hTcard.le, rfl⟩

/-- Uniform-utility and uniform-weight benchmark: if `v i = vConst > 0` and `w i = wConst ≥ 0` for
all `i : N` and `vMin = δ * vConst` with `0 < δ < 1`, then
`shiftedFacilitySegment w v (δ * vConst) p S ≤ (v i * w i) / (v i - δ * vConst)` holds for every
`p ≥ 1`, `S ∈ cardFamily p`, and `i : N`. -/
theorem shiftedFacilitySegment_pChoice_of_const {N : Type*}
    {w v : N → ℝ} {wConst vConst δ : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hvConst : 0 < vConst) (hwConst : 0 ≤ wConst)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hv : ∀ i, v i = vConst) (hw : ∀ i, w i = wConst) :
    ∀ S ∈ cardFamily p, ∀ i : N,
      shiftedFacilitySegment w v (δ * vConst) p S ≤ (v i * w i) / (v i - δ * vConst) := by
  intro S _ i
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hvMin_pos : 0 < δ * vConst := mul_pos hδ₀ hvConst
  have hsub_pos : 0 < vConst - δ * vConst := by nlinarith
  have hden_pos : 0 < (p : ℝ) * (δ * vConst) + (S.card : ℝ) * (vConst - δ * vConst) :=
    add_pos_of_pos_of_nonneg (mul_pos hp_pos hvMin_pos)
      (mul_nonneg (Nat.cast_nonneg S.card) hsub_pos.le)
  have hnum_eq : ∑ j ∈ S, v j * w j = (S.card : ℝ) * (vConst * wConst) := by simp [hv, hw]
  have hden_eq : ∑ j ∈ S, (v j - δ * vConst) = (S.card : ℝ) * (vConst - δ * vConst) := by
    simp [hv]; ring
  rw [shiftedFacilitySegment_apply, hnum_eq, hden_eq, hv i, hw i,
    div_le_div_iff₀ hden_pos hsub_pos]
  nlinarith [mul_nonneg (mul_nonneg hvConst.le hwConst) (mul_nonneg hp_pos.le hvMin_pos.le)]

/-- Under uniform positive utilities `v i = vConst > 0`, uniform nonnegative weights
`w i = wConst ≥ 0`, and `0 < δ < 1`, `shiftedFacilitySegment w v (facilityVMin hN δ v) p` is both
monotone and submodular over `cardFamily p` for every `p ≥ 1`. -/
theorem shiftedFacilitySegment_monotone_submodular_of_const {N : Type*} [Fintype N] [DecidableEq N]
    (hN : (Finset.univ : Finset N).Nonempty) {w v : N → ℝ} {wConst vConst δ : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hvConst : 0 < vConst) (hwConst : 0 ≤ wConst)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hv : ∀ i, v i = vConst) (hw : ∀ i, w i = wConst) :
    IsMonotoneOver (shiftedFacilitySegment w v (facilityVMin hN δ v) p) (cardFamily p) ∧
      IsSubmodularOver (shiftedFacilitySegment w v (facilityVMin hN δ v) p) (cardFamily p) := by
  rw [facilityVMin_eq_of_const hN δ hv]
  exact shiftedFacilitySegment_monotone_submodular_of_pChoice hp (mul_pos hδ₀ hvConst)
    (fun i ↦ by rw [hv i]; nlinarith)
    (shiftedFacilitySegment_pChoice_of_const hp hvConst hwConst hδ₀ hδ₁ hv hw)

end Relaxation

/-! ### Sufficient utility–weight spread condition and greedy approximation -/

section SpreadAndGreedy

/-- **Utility–Weight Spread Sufficient Condition**: on a nonempty finite ground type `N` with
`1 ≤ p`, `0 < w i`, `0 < vMin`, and `vMin < v i` for all `i`, if
`Finset.univ.sup' hN v / vMin ≤ Finset.univ.inf' hN w / Finset.univ.sup' hN w + 1`, then:
1. `shiftedFacilitySegment w v vMin p S ≤ (v i * w i) / (v i - vMin)` for all `S ∈ cardFamily p`
   and `i : N`;
2. `shiftedFacilitySegment w v vMin p` is monotone over `cardFamily p`; and
3. `shiftedFacilitySegment w v vMin p` is submodular over `cardFamily p`. -/
theorem shiftedFacilitySegment_monotone_submodular_of_spread {N : Type*} [Fintype N]
    [DecidableEq N] (hN : (Finset.univ : Finset N).Nonempty) {w v : N → ℝ} {vMin : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hw_pos : ∀ i, 0 < w i) (hvMin_pos : 0 < vMin) (hvMin_lt : ∀ i, vMin < v i)
    (hspread : Finset.univ.sup' hN v / vMin ≤
      Finset.univ.inf' hN w / Finset.univ.sup' hN w + 1) :
    (∀ S ∈ cardFamily p, ∀ i : N,
        shiftedFacilitySegment w v vMin p S ≤ (v i * w i) / (v i - vMin)) ∧
      IsMonotoneOver (shiftedFacilitySegment w v vMin p) (cardFamily p) ∧
      IsSubmodularOver (shiftedFacilitySegment w v vMin p) (cardFamily p) := by
  let wMin : ℝ := Finset.univ.inf' hN w
  let wMax : ℝ := Finset.univ.sup' hN w
  let vMax : ℝ := Finset.univ.sup' hN v
  have ⟨i₀, hi₀⟩ := hN
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff hN).mpr fun i _ ↦ hw_pos i
  have hwMax_pos : 0 < wMax := (hw_pos i₀).trans_le (Finset.le_sup' w hi₀)
  have hvMax_gt : vMin < vMax := (hvMin_lt i₀).trans_le (Finset.le_sup' v hi₀)
  have hvMax_pos : 0 < vMax := hvMin_pos.trans hvMax_gt
  have hvMax_sub_pos : 0 < vMax - vMin := sub_pos.mpr hvMax_gt
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hmid : wMax * vMax / vMin ≤ vMax / (vMax - vMin) * wMin := by
    have h1 : vMax ≤ (wMin / wMax + 1) * vMin := (div_le_iff₀ hvMin_pos).mp hspread
    have h2 : wMax * (vMax - vMin) ≤ wMin * vMin := by
      have hmul := mul_le_mul_of_nonneg_left h1 hwMax_pos.le
      have hwcancel : wMax * ((wMin / wMax + 1) * vMin) = wMin * vMin + wMax * vMin := by
        have hwMax_ne : wMax ≠ 0 := hwMax_pos.ne'; field_simp
      linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hvMin_pos hvMax_sub_pos]
    linarith [mul_le_mul_of_nonneg_left h2 hvMax_pos.le]
  have hpChoice : ∀ S ∈ cardFamily p, ∀ i : N,
      shiftedFacilitySegment w v vMin p S ≤ (v i * w i) / (v i - vMin) := by
    intro S hS i
    have hScard : (S.card : ℝ) ≤ p := Nat.cast_le.mpr (mem_cardFamily_iff.mp hS)
    have hlhs : shiftedFacilitySegment w v vMin p S ≤ wMax * vMax / vMin := by
      have hnum_nonneg : 0 ≤ ∑ j ∈ S, v j * w j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hvMin_pos.trans (hvMin_lt j)).le (hw_pos j).le
      have hnum_le : ∑ j ∈ S, v j * w j ≤ (p : ℝ) * (wMax * vMax) := by
        calc
          ∑ j ∈ S, v j * w j ≤ ∑ _j ∈ S, vMax * wMax :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul (Finset.le_sup' v (Finset.mem_univ j))
              (Finset.le_sup' w (Finset.mem_univ j)) (hw_pos j).le hvMax_pos.le
          _ = (S.card : ℝ) * (wMax * vMax) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm vMax wMax]
          _ ≤ (p : ℝ) * (wMax * vMax) :=
            mul_le_mul_of_nonneg_right hScard (mul_nonneg hwMax_pos.le hvMax_pos.le)
      have hden_ge : (p : ℝ) * vMin ≤ (p : ℝ) * vMin + ∑ j ∈ S, (v j - vMin) :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ (sub_pos.mpr (hvMin_lt j)).le)
      have hpv_pos : 0 < (p : ℝ) * vMin := mul_pos hp_pos hvMin_pos
      calc
        shiftedFacilitySegment w v vMin p S ≤ (∑ j ∈ S, v j * w j) / ((p : ℝ) * vMin) := by
          rw [shiftedFacilitySegment_apply]
          exact div_le_div_of_nonneg_left hnum_nonneg hpv_pos hden_ge
        _ ≤ ((p : ℝ) * (wMax * vMax)) / ((p : ℝ) * vMin) :=
          div_le_div_of_nonneg_right hnum_le hpv_pos.le
        _ = wMax * vMax / vMin := mul_div_mul_left (wMax * vMax) vMin hp_pos.ne'
    have hrhs : vMax / (vMax - vMin) * wMin ≤ (v i * w i) / (v i - vMin) := by
      have hvi_sub_pos : 0 < v i - vMin := sub_pos.mpr (hvMin_lt i)
      have hvi_le : v i ≤ vMax := Finset.le_sup' v (Finset.mem_univ i)
      have hwMin_le : wMin ≤ w i := Finset.inf'_le w (Finset.mem_univ i)
      have hfrac_le : vMax / (vMax - vMin) ≤ v i / (v i - vMin) := by
        rw [div_le_div_iff₀ hvMax_sub_pos hvi_sub_pos]; nlinarith
      calc
        vMax / (vMax - vMin) * wMin ≤ v i / (v i - vMin) * w i :=
          mul_le_mul hfrac_le hwMin_le hwMin_pos.le
            (div_nonneg (hvMin_pos.trans (hvMin_lt i)).le hvi_sub_pos.le)
        _ = (v i * w i) / (v i - vMin) := div_mul_eq_mul_div (v i) (v i - vMin) (w i)
    exact (hlhs.trans hmid).trans hrhs
  exact ⟨hpChoice, shiftedFacilitySegment_monotone_submodular_of_pChoice hp hvMin_pos hvMin_lt
    hpChoice⟩

/-- **Greedy Approximation for `p`-Choice Facility Location under Standalone-Ratio Bounds**: if
`1 ≤ p ≤ Fintype.card N`, `0 ≤ d k`, `0 < vMin k`, `vMin k < v k i`, and every segment satisfies
`shiftedFacilitySegment w (v k) (vMin k) p S ≤ (v k i * w i) / (v k i - vMin k)` on
`cardFamily p`, then any greedy trajectory `(seq, out)` for `shiftedFacilityObj d w v vMin p` on
`cardFamily p` outputs `out` of cardinality `p` achieving both `(1 - (1 - 1 / p) ^ p)` and
`(1 - exp (-1))` against every `T` with `T.card = p`. -/
theorem facilityMarketShare_greedy_approx_of_pChoice
    {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    {d : M → ℝ} {w : N → ℝ} {v : M → N → ℝ} {vMin : M → ℝ} {p : ℕ}
    {seq : ℕ → Finset N} {out : Finset N}
    (hp : 1 ≤ p) (hpN : p ≤ Fintype.card N) (hd : ∀ k, 0 ≤ d k)
    (hvMin : ∀ k, 0 < vMin k) (hv : ∀ k i, vMin k < v k i)
    (hpChoice : ∀ k : M, ∀ S ∈ cardFamily p, ∀ i : N,
      shiftedFacilitySegment w (v k) (vMin k) p S ≤ (v k i * w i) / (v k i - vMin k))
    (hrun : IsGreedyFamilyRun (shiftedFacilityObj d w v vMin p) Finset.univ (cardFamily p)
      seq out) :
    out.card = p ∧ facilityMarketShare d w v out = shiftedFacilityObj d w v vMin p out ∧
      ∀ T : Finset N, T.card = p →
        (1 - (1 - 1 / (p : ℝ)) ^ p) * facilityMarketShare d w v T ≤
            facilityMarketShare d w v out ∧
          (1 - Real.exp (-1)) * facilityMarketShare d w v T ≤ facilityMarketShare d w v out := by
  have hout_card : out.card = p := by
    have hrun' := hrun; rw [cardFamily_eq_univ_subset] at hrun'
    rw [hrun'.card_eq_min, Finset.card_univ, min_eq_left hpN]
  have hout_eq : facilityMarketShare d w v out = shiftedFacilityObj d w v vMin p out :=
    (shiftedFacilityObj_eq_facilityMarketShare_of_card d w v vMin hout_card).symm
  refine ⟨hout_card, hout_eq, fun T hTcard ↦ ?_⟩
  let a : M → N → ℝ := fun k i ↦ d k * (v k i * w i)
  let b₀ : M → ℝ := fun k ↦ (p : ℝ) * vMin k
  let b : M → N → ℝ := fun k i ↦ v k i - vMin k
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hb₀ : ∀ k, 0 < b₀ k := fun k ↦ mul_pos hp_pos (hvMin k)
  have hb : ∀ k i, 0 < b k i := fun k i ↦ sub_pos.mpr (hv k i)
  have hobj : shiftedFacilityObj d w v vMin p = multiRatioObj a b₀ b :=
    funext (shiftedFacilityObj_eq_multiRatioObj d w v vMin p)
  have hratio : ∀ k, ∀ S ∈ cardFamily p, ∀ i,
      singleRatio (a k) (b₀ k) (b k) S ≤ a k i / b k i := fun k S hS i ↦ by
    rw [singleRatio_def, mul_div_assoc (d k) (v k i * w i) (v k i - vMin k), ← Finset.mul_sum,
      ← mul_div_assoc', ← shiftedFacilitySegment_apply]
    exact mul_le_mul_of_nonneg_left (hpChoice k S hS i) (hd k)
  have happrox := multiRatioObj_greedy_approx_of_le_ratio hp hb₀ hb hratio (hobj ▸ hrun)
    (mem_cardFamily_iff.mpr hTcard.le)
  rwa [← hobj, shiftedFacilityObj_eq_facilityMarketShare_of_card d w v vMin hTcard,
    ← hout_eq] at happrox

/-- **Greedy Approximation for `p`-Choice Facility Location under the Utility–Weight Spread
Condition**: when `1 ≤ p ≤ Fintype.card N`, `0 ≤ d k`, `0 < w i`, `0 < v k i`, `0 < δ < 1`, and
`sup (v k) / facilityVMin hN δ (v k) ≤ inf w / sup w + 1` for every segment `k : M`, any greedy
trajectory `(seq, out)` for `shiftedFacilityObj d w v (fun k ↦ facilityVMin hN δ (v k)) p` on
`cardFamily p` outputs `out` with `out.card = p`, exact objective agreement, and both
`(1 - (1 - 1 / p) ^ p)` and `(1 - exp (-1))` factors against every `T` with `T.card = p`. -/
theorem facilityMarketShare_greedy_approx_of_spread
    {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N] (hN : (Finset.univ : Finset N).Nonempty)
    {d : M → ℝ} {w : N → ℝ} {v : M → N → ℝ} {δ : ℝ} {p : ℕ} {seq : ℕ → Finset N} {out : Finset N}
    (hp : 1 ≤ p) (hpN : p ≤ Fintype.card N) (hd : ∀ k, 0 ≤ d k) (hw : ∀ i, 0 < w i)
    (hv : ∀ k i, 0 < v k i) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hspread : ∀ k : M, Finset.univ.sup' hN (v k) / facilityVMin hN δ (v k) ≤
      Finset.univ.inf' hN w / Finset.univ.sup' hN w + 1)
    (hrun : IsGreedyFamilyRun (shiftedFacilityObj d w v (fun k ↦ facilityVMin hN δ (v k)) p)
      Finset.univ (cardFamily p) seq out) :
    out.card = p ∧
      facilityMarketShare d w v out =
        shiftedFacilityObj d w v (fun k ↦ facilityVMin hN δ (v k)) p out ∧
      ∀ T : Finset N, T.card = p →
        (1 - (1 - 1 / (p : ℝ)) ^ p) * facilityMarketShare d w v T ≤ facilityMarketShare d w v out ∧
          (1 - Real.exp (-1)) * facilityMarketShare d w v T ≤ facilityMarketShare d w v out :=
  facilityMarketShare_greedy_approx_of_pChoice hp hpN hd
    (fun k ↦ facilityVMin_pos hN hδ₀ (hv k)) (fun k i ↦ facilityVMin_lt hN hδ₁ (hv k) i)
    (fun k ↦ (shiftedFacilitySegment_monotone_submodular_of_spread hN hp hw
      (facilityVMin_pos hN hδ₀ (hv k)) (facilityVMin_lt hN hδ₁ (hv k)) (hspread k)).1) hrun

/-- Specialization of `facilityMarketShare_greedy_approx_of_spread` to `greedyFamilyOut`. -/
theorem facilityMarketShare_greedyFamilyOut_approx_of_spread
    {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N] (hN : (Finset.univ : Finset N).Nonempty)
    {d : M → ℝ} {w : N → ℝ} {v : M → N → ℝ} {δ : ℝ} {p : ℕ} (hp : 1 ≤ p) (hpN : p ≤ Fintype.card N)
    (hd : ∀ k, 0 ≤ d k) (hw : ∀ i, 0 < w i) (hv : ∀ k i, 0 < v k i) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hspread : ∀ k : M, Finset.univ.sup' hN (v k) / facilityVMin hN δ (v k) ≤
      Finset.univ.inf' hN w / Finset.univ.sup' hN w + 1) :
    let out := greedyFamilyOut
      (shiftedFacilityObj d w v (fun k ↦ facilityVMin hN δ (v k)) p) Finset.univ (cardFamily p)
    out.card = p ∧
      facilityMarketShare d w v out =
        shiftedFacilityObj d w v (fun k ↦ facilityVMin hN δ (v k)) p out ∧
      ∀ T : Finset N, T.card = p →
        (1 - (1 - 1 / (p : ℝ)) ^ p) * facilityMarketShare d w v T ≤ facilityMarketShare d w v out ∧
          (1 - Real.exp (-1)) * facilityMarketShare d w v T ≤ facilityMarketShare d w v out :=
  facilityMarketShare_greedy_approx_of_spread hN hp hpN hd hw hv hδ₀ hδ₁ hspread
    (greedyFamilyOut_isGreedyFamilyRun _ _ _)

end SpreadAndGreedy

/-! ### Section 4.3: Lovász extension epigraph and submodular ratio decomposition -/

section MinimizationDecomp

/-- **Lovász Extension Cutting-Plane Epigraph Characterization**: for a normalized submodular set
function `f : Finset N → ℝ` (`f ∅ = 0`, `TauCeti.IsSubmodular f`), `lovaszExtension f w ≤ t` holds
if and only if `∑ i : N, w i * π i ≤ t` for every `π ∈ basePolyhedron f`. -/
theorem lovaszExtension_le_iff_forall_basePolyhedron {N : Type*} [Fintype N] [DecidableEq N]
    {f : Finset N → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) (w : N → ℝ) (t : ℝ) :
    lovaszExtension f w ≤ t ↔ ∀ π ∈ basePolyhedron f, ∑ i : N, w i * π i ≤ t := by
  refine ⟨fun hle π hπ ↦ (sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 w hπ).trans hle,
    fun hcut ↦ ?_⟩
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
  rw [lovaszExtension_eq_sum_greedyVec f hwσ]
  exact hcut (greedyVec f σ) (greedyVec_mem_basePolyhedron h0 hf σ)

/-- On `0`–`1` characteristic vectors `indicatorVec S`, the discrete epigraph inequality `f S ≤ t`
of a normalized submodular set function `f` is equivalent both to
`lovaszExtension f (indicatorVec S) ≤ t` and to `∀ π ∈ basePolyhedron f, ∑ i ∈ S, π i ≤ t`. -/
theorem submodular_epigraph_indicatorVec_iff {N : Type*} [Fintype N] [DecidableEq N]
    {f : Finset N → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) (S : Finset N) (t : ℝ) :
    (f S ≤ t ↔ lovaszExtension f (indicatorVec S) ≤ t) ∧
      (f S ≤ t ↔ ∀ π ∈ basePolyhedron f, ∑ i ∈ S, π i ≤ t) := by
  have hind : lovaszExtension f (indicatorVec S) = f S :=
    lovaszExtension_indicator_of_map_empty h0 S
  refine ⟨by rw [hind], ?_⟩
  rw [← hind, lovaszExtension_le_iff_forall_basePolyhedron h0 hf (indicatorVec S) t]
  refine forall₂_congr fun π _ ↦ ?_
  rw [show ∑ i : N, indicatorVec S i * π i = ∑ i : N, π i * indicatorVec S i from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, sum_mul_indicatorVec]

/-- `singleRatio` is additive in the numerator vector for a fixed denominator `(b₀, b)`. -/
theorem singleRatio_add_left {N : Type*} (a₁ a₂ : N → ℝ) (b₀ : ℝ) (b : N → ℝ) (S : Finset N) :
    singleRatio (fun i ↦ a₁ i + a₂ i) b₀ b S =
      singleRatio a₁ b₀ b S + singleRatio a₂ b₀ b S := by
  rw [singleRatio_def, singleRatio_def, singleRatio_def, Finset.sum_add_distrib, add_div]

/-- **General Submodular Ratio Decomposition**: on a nonempty finite ground type `N` with `0 < b₀`
and `0 < b i`, if `a₁ i ≤ a i` and
`singleRatio a₁ b₀ b Finset.univ ≤ Finset.univ.inf' hN (fun i ↦ a₁ i / b i)`, then
`singleRatio a b₀ b` decomposes pointwise as `singleRatio a₁ b₀ b + singleRatio (a - a₁) b₀ b`
where `singleRatio a₁ b₀ b` is `IsPolymatroidFn` with convex Lovász extension on `N → ℝ` and
`singleRatio (a - a₁) b₀ b` is pointwise nonnegative. -/
theorem singleRatio_decomp_of_univ_le_inf {N : Type*} [Fintype N] [DecidableEq N]
    (hN : (Finset.univ : Finset N).Nonempty) {a a₁ b : N → ℝ} {b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) (ha₁_le : ∀ i, a₁ i ≤ a i)
    (huniv : singleRatio a₁ b₀ b Finset.univ ≤ Finset.univ.inf' hN (fun i ↦ a₁ i / b i)) :
    (∀ S : Finset N,
        singleRatio a b₀ b S =
          singleRatio a₁ b₀ b S + singleRatio (fun i ↦ a i - a₁ i) b₀ b S) ∧
      (∀ S : Finset N, 0 ≤ singleRatio (fun i ↦ a i - a₁ i) b₀ b S) ∧
      IsPolymatroidFn (singleRatio a₁ b₀ b) ∧
      ConvexOn ℝ Set.univ (lovaszExtension (singleRatio a₁ b₀ b)) := by
  obtain ⟨hmono_over, hsub_over⟩ :=
    (singleRatio_isMonotoneOver_and_isSubmodularOver_univ_iff hN hb₀ hb).mpr huniv
  have hsub : TauCeti.IsSubmodular (singleRatio a₁ b₀ b) := isSubmodularOver_univ_iff.mp hsub_over
  have h0 : singleRatio a₁ b₀ b ∅ = 0 := singleRatio_empty a₁ b₀ b
  refine ⟨fun S ↦ ?_, fun S ↦ ?_, ⟨h0, isMonotoneOver_univ_iff.mp hmono_over, hsub⟩,
    hsub.convexOn_lovaszExtension h0⟩
  · rw [← singleRatio_add_left]; congr 1; ext i; ring
  · exact singleRatio_nonneg (fun i _ ↦ sub_nonneg.mpr (ha₁_le i)) hb₀.le (fun i _ ↦ (hb i).le)

/-- Submodular ratio component extracting `μ = Finset.univ.inf' hN (fun j ↦ a j / b j)`. -/
@[expose] noncomputable def singleRatioSubmodPart {N : Type*} [Fintype N]
    (hN : (Finset.univ : Finset N).Nonempty) (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ) (S : Finset N) : ℝ :=
  singleRatio (fun i ↦ Finset.univ.inf' hN (fun j ↦ a j / b j) * b i) b₀ b S

theorem singleRatioSubmodPart_def {N : Type*} [Fintype N] (hN : (Finset.univ : Finset N).Nonempty)
    (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ) (S : Finset N) : singleRatioSubmodPart hN a b₀ b S =
      singleRatio (fun i ↦ Finset.univ.inf' hN (fun j ↦ a j / b j) * b i) b₀ b S := rfl

@[simp, grind =] theorem singleRatioSubmodPart_empty {N : Type*} [Fintype N]
    (hN : (Finset.univ : Finset N).Nonempty) (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ) :
    singleRatioSubmodPart hN a b₀ b ∅ = 0 := singleRatio_empty _ _ _

/-- Canonical remainder ratio component with weights `a i - inf (a / b) * b i`. -/
@[expose] noncomputable def singleRatioRemPart {N : Type*} [Fintype N]
    (hN : (Finset.univ : Finset N).Nonempty) (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ) (S : Finset N) : ℝ :=
  singleRatio (fun i ↦ a i - Finset.univ.inf' hN (fun j ↦ a j / b j) * b i) b₀ b S

theorem singleRatioRemPart_def {N : Type*} [Fintype N] (hN : (Finset.univ : Finset N).Nonempty)
    (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ) (S : Finset N) : singleRatioRemPart hN a b₀ b S =
      singleRatio (fun i ↦ a i - Finset.univ.inf' hN (fun j ↦ a j / b j) * b i) b₀ b S := rfl

@[simp, grind =] theorem singleRatioRemPart_empty {N : Type*} [Fintype N]
    (hN : (Finset.univ : Finset N).Nonempty) (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ) :
    singleRatioRemPart hN a b₀ b ∅ = 0 := singleRatio_empty _ _ _

/-- Pointwise decomposition of `singleRatio a b₀ b` into `singleRatioSubmodPart` plus
`singleRatioRemPart`. -/
theorem singleRatio_eq_submodPart_add_remPart {N : Type*} [Fintype N]
    (hN : (Finset.univ : Finset N).Nonempty) (a : N → ℝ) (b₀ : ℝ) (b : N → ℝ) (S : Finset N) :
    singleRatio a b₀ b S = singleRatioSubmodPart hN a b₀ b S + singleRatioRemPart hN a b₀ b S := by
  rw [singleRatioSubmodPart_def, singleRatioRemPart_def, ← singleRatio_add_left]
  congr 1; ext i; ring

private lemma inf_ratio_mul_le {N : Type*} [Fintype N] (hN : (Finset.univ : Finset N).Nonempty)
    {a b : N → ℝ} (hb : ∀ i, 0 < b i) (i : N) :
    Finset.univ.inf' hN (fun j ↦ a j / b j) * b i ≤ a i :=
  (le_div_iff₀ (hb i)).mp (Finset.inf'_le (fun j ↦ a j / b j) (Finset.mem_univ i))

private lemma singleRatioSubmodPart_univ_le_inf {N : Type*} [Fintype N]
    (hN : (Finset.univ : Finset N).Nonempty) {a b : N → ℝ} {b₀ : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) :
    let a₁ : N → ℝ := fun i ↦ Finset.univ.inf' hN (fun j ↦ a j / b j) * b i
    singleRatio a₁ b₀ b Finset.univ ≤ Finset.univ.inf' hN (fun i ↦ a₁ i / b i) := by
  dsimp only
  let μ : ℝ := Finset.univ.inf' hN (fun j ↦ a j / b j)
  have hμ : 0 ≤ μ := Finset.le_inf' hN _ fun j _ ↦ div_nonneg (ha j) (hb j).le
  have hB : 0 < b₀ + ∑ i : N, b i := singleRatio_denom_pos (fun i _ ↦ hb i) (Or.inl hb₀)
  refine Finset.le_inf' hN _ fun i _ ↦ ?_
  rw [mul_div_cancel_right₀ μ (hb i).ne', singleRatio_def, ← Finset.mul_sum, div_le_iff₀ hB]
  linarith [mul_nonneg hμ hb₀.le]

/-- Under `0 < b i` and `0 ≤ b₀`, `singleRatioRemPart hN a b₀ b S` is nonnegative. -/
theorem singleRatioRemPart_nonneg {N : Type*} [Fintype N]
    (hN : (Finset.univ : Finset N).Nonempty) {a b : N → ℝ} {b₀ : ℝ}
    (hb₀ : 0 ≤ b₀) (hb : ∀ i, 0 < b i) (S : Finset N) :
    0 ≤ singleRatioRemPart hN a b₀ b S :=
  singleRatio_nonneg (fun i _ ↦ sub_nonneg.mpr (inf_ratio_mul_le hN hb i))
    hb₀ (fun i _ ↦ (hb i).le)

/-- When `0 < a i`, `0 < b₀`, `0 < b i`, and `S.Nonempty`, `singleRatioSubmodPart` is positive. -/
theorem singleRatioSubmodPart_pos {N : Type*} [Fintype N]
    (hN : (Finset.univ : Finset N).Nonempty) {a b : N → ℝ} {b₀ : ℝ} {S : Finset N}
    (ha : ∀ i, 0 < a i) (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) (hS : S.Nonempty) :
    0 < singleRatioSubmodPart hN a b₀ b S := by
  have hμ_pos : 0 < Finset.univ.inf' hN (fun j ↦ a j / b j) :=
    (Finset.lt_inf'_iff hN).mpr fun j _ ↦ div_pos (ha j) (hb j)
  rw [singleRatioSubmodPart_def, singleRatio_def]
  exact div_pos (Finset.sum_pos (fun i _ ↦ mul_pos hμ_pos (hb i)) hS)
    (singleRatio_denom_pos (fun i _ ↦ hb i) (Or.inl hb₀))

/-- For any single ratio with `0 ≤ a i`, `0 < b₀`, and `0 < b i`, `singleRatioSubmodPart hN a b₀ b`
is a polymatroid function (`f ∅ = 0`, `Monotone`, and `TauCeti.IsSubmodular` on `Finset N`). -/
theorem isPolymatroidFn_singleRatioSubmodPart {N : Type*} [Fintype N] [DecidableEq N]
    (hN : (Finset.univ : Finset N).Nonempty) {a b : N → ℝ} {b₀ : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) :
    IsPolymatroidFn (singleRatioSubmodPart hN a b₀ b) :=
  (singleRatio_decomp_of_univ_le_inf hN hb₀ hb (inf_ratio_mul_le hN hb)
    (singleRatioSubmodPart_univ_le_inf hN ha hb₀ hb)).2.2.1

/-- For any single ratio with `0 ≤ a i`, `0 < b₀`, and `0 < b i`, the Lovász extension of
`singleRatioSubmodPart hN a b₀ b` is convex on `N → ℝ`. -/
theorem convexOn_lovaszExtension_singleRatioSubmodPart {N : Type*} [Fintype N]
    (hN : (Finset.univ : Finset N).Nonempty) {a b : N → ℝ} {b₀ : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i) :
    ConvexOn ℝ Set.univ (lovaszExtension (singleRatioSubmodPart hN a b₀ b)) := by
  classical
  exact (singleRatio_decomp_of_univ_le_inf hN hb₀ hb (inf_ratio_mul_le hN hb)
    (singleRatioSubmodPart_univ_le_inf hN ha hb₀ hb)).2.2.2

/-- **Minimization Epigraph Strengthening via Submodular Decomposition**: for `0 ≤ a i`, `0 < b₀`,
and `0 < b i`, every `π ∈ basePolyhedron (singleRatioSubmodPart hN a b₀ b)` and `S : Finset N`
satisfy `∑ i ∈ S, π i + singleRatioRemPart hN a b₀ b S ≤ singleRatio a b₀ b S` and
`∑ i ∈ S, π i ≤ singleRatio a b₀ b S`. -/
theorem singleRatio_submodPart_epigraph_lower_bound {N : Type*} [Fintype N]
    (hN : (Finset.univ : Finset N).Nonempty) {a b : N → ℝ} {b₀ : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb₀ : 0 < b₀) (hb : ∀ i, 0 < b i)
    {π : N → ℝ} (hπ : π ∈ basePolyhedron (singleRatioSubmodPart hN a b₀ b)) (S : Finset N) :
    ∑ i ∈ S, π i + singleRatioRemPart hN a b₀ b S ≤ singleRatio a b₀ b S ∧
      ∑ i ∈ S, π i ≤ singleRatio a b₀ b S := by
  classical
  have hpoly := isPolymatroidFn_singleRatioSubmodPart hN ha hb₀ hb
  have hcut := ((submodular_epigraph_indicatorVec_iff hpoly.1 hpoly.2.2 S
    (singleRatioSubmodPart hN a b₀ b S)).2.mp le_rfl) π hπ
  have hrem : 0 ≤ singleRatioRemPart hN a b₀ b S := singleRatioRemPart_nonneg hN hb₀.le hb S
  have hdecomp := singleRatio_eq_submodPart_add_remPart hN a b₀ b S
  exact ⟨by linarith, by linarith⟩

end MinimizationDecomp

/-! ### Concrete intended-domain witnesses -/

section Witnesses

private lemma fin_three_inf_eq {f : Fin 3 → ℝ} {m : ℝ} (hm : m = f 0 ∨ m = f 1 ∨ m = f 2)
    (h0 : m ≤ f 0) (h1 : m ≤ f 1) (h2 : m ≤ f 2) :
    Finset.univ.inf' Finset.univ_nonempty f = m := by
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty f fun i _ ↦ ?_)
  · rcases hm with rfl | rfl | rfl <;> exact Finset.inf'_le f (Finset.mem_univ _)
  · fin_cases i; exacts [h0, h1, h2]

private lemma fin_three_sup_eq {f : Fin 3 → ℝ} {M : ℝ} (hM : M = f 0 ∨ M = f 1 ∨ M = f 2)
    (h0 : f 0 ≤ M) (h1 : f 1 ≤ M) (h2 : f 2 ≤ M) :
    Finset.univ.sup' Finset.univ_nonempty f = M := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty f fun i _ ↦ ?_) ?_
  · fin_cases i; exacts [h0, h1, h2]
  · rcases hM with rfl | rfl | rfl <;> exact Finset.le_sup' f (Finset.mem_univ _)

private def witnessD : Fin 2 → ℝ := ![2, 3]
private def witnessW : Fin 3 → ℝ := ![10, 11, 12]
private def witnessV (k : Fin 2) : Fin 3 → ℝ := if k = 0 then ![10, 11, 12] else ![9, 10, 8]

/-- Concrete heterogeneous `p = 2` facility location instance on `Fin 2` demand points and `Fin 3`
candidate locations whose unshifted homogeneous segment objective fails to be submodular over
`Set.univ`, while all positivity and utility–weight spread assumptions hold and `greedyFamilyOut`
produces `out` of exact cardinality `2` achieving `(1 - exp (-1))` against every size-`2` set. -/
theorem exists_facilityLocation_greedy_witness :
    ∃ (d : Fin 2 → ℝ) (w : Fin 3 → ℝ) (v : Fin 2 → Fin 3 → ℝ) (δ : ℝ),
      (∀ k, 0 < d k) ∧ (∀ i, 0 < w i) ∧ (∀ k i, 0 < v k i) ∧ 0 < δ ∧ δ < 1 ∧
      ¬ IsSubmodularOver (facilitySegmentShare w (v 0)) Set.univ ∧
      (∀ k : Fin 2, Finset.univ.sup' Finset.univ_nonempty (v k) /
          facilityVMin Finset.univ_nonempty δ (v k) ≤
        Finset.univ.inf' Finset.univ_nonempty w / Finset.univ.sup' Finset.univ_nonempty w + 1) ∧
      let out := greedyFamilyOut
        (shiftedFacilityObj d w v (fun k ↦ facilityVMin Finset.univ_nonempty δ (v k)) 2)
        Finset.univ (cardFamily 2)
      out.card = 2 ∧ 0 < facilityMarketShare d w v out ∧
        facilityMarketShare d w v out =
          shiftedFacilityObj d w v (fun k ↦ facilityVMin Finset.univ_nonempty δ (v k)) 2 out ∧
        ∀ T : Finset (Fin 3), T.card = 2 →
          (1 - Real.exp (-1)) * facilityMarketShare d w v T ≤ facilityMarketShare d w v out := by
  have hd_pos : ∀ k, 0 < witnessD k := by intro k; fin_cases k <;> norm_num [witnessD]
  have hw_pos : ∀ i, 0 < witnessW i := by intro i; fin_cases i <;> norm_num [witnessW]
  have hv_pos : ∀ k i, 0 < witnessV k i := by
    intro k i; fin_cases k <;> fin_cases i <;> norm_num [witnessV]
  have hδ₀ : (0 : ℝ) < 4 / 5 := by norm_num
  have hδ₁ : (4 / 5 : ℝ) < 1 := by norm_num
  have hw_inf : Finset.univ.inf' Finset.univ_nonempty witnessW = 10 := fin_three_inf_eq (Or.inl rfl)
    (by norm_num [witnessW]) (by norm_num [witnessW]) (by norm_num [witnessW])
  have hw_sup : Finset.univ.sup' Finset.univ_nonempty witnessW = 12 := fin_three_sup_eq
    (Or.inr (Or.inr rfl)) (by norm_num [witnessW]) (by norm_num [witnessW]) (by norm_num [witnessW])
  have hnot_sub : ¬ IsSubmodularOver (facilitySegmentShare witnessW (witnessV 0)) Set.univ := by
    refine facilitySegmentShare_not_isSubmodularOver_of_three_distinct (hv_pos 0)
      (fun _ _ _ _ ↦ Set.mem_univ _) (Set.mem_univ Finset.univ) ?_
    rw [Finset.card_image_of_injective Finset.univ fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [witnessW] at hij ⊢]; decide
  have hspread : ∀ k : Fin 2, Finset.univ.sup' Finset.univ_nonempty (witnessV k) /
      facilityVMin Finset.univ_nonempty (4 / 5) (witnessV k) ≤
      Finset.univ.inf' Finset.univ_nonempty witnessW /
        Finset.univ.sup' Finset.univ_nonempty witnessW + 1 := by
    intro k; rw [hw_inf, hw_sup, facilityVMin_def]
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
    · rw [fin_three_inf_eq (f := witnessV 0) (Or.inl rfl) (by norm_num [witnessV])
        (by norm_num [witnessV]) (by norm_num [witnessV]), fin_three_sup_eq (f := witnessV 0)
        (Or.inr (Or.inr rfl)) (by norm_num [witnessV]) (by norm_num [witnessV])
        (by norm_num [witnessV])]; norm_num [witnessV]
    · rw [fin_three_inf_eq (f := witnessV 1) (Or.inr (Or.inr rfl)) (by norm_num [witnessV])
        (by norm_num [witnessV]) (by norm_num [witnessV]), fin_three_sup_eq (f := witnessV 1)
        (Or.inr (Or.inl rfl)) (by norm_num [witnessV]) (by norm_num [witnessV])
        (by norm_num [witnessV])]; norm_num [witnessV]
  have hgreedy := facilityMarketShare_greedy_approx_of_spread Finset.univ_nonempty
    (d := witnessD) (w := witnessW) (v := witnessV) (δ := 4 / 5) (p := 2) (by norm_num) (by decide)
    (fun k ↦ (hd_pos k).le) hw_pos hv_pos hδ₀ hδ₁ hspread (greedyFamilyOut_isGreedyFamilyRun _ _ _)
  have h01_pos : 0 < facilityMarketShare witnessD witnessW witnessV {0, 1} := by
    rw [facilityMarketShare_def, Fin.sum_univ_two]
    have hs : ∀ k : Fin 2, 0 < facilitySegmentShare witnessW (witnessV k) {0, 1} := fun k ↦
      div_pos (Finset.sum_pos (fun i _ ↦ mul_pos (hv_pos k i) (hw_pos i)) ⟨0, by simp⟩)
        (Finset.sum_pos (fun i _ ↦ hv_pos k i) ⟨0, by simp⟩)
    exact add_pos (mul_pos (hd_pos 0) (hs 0)) (mul_pos (hd_pos 1) (hs 1))
  have hout_pos := (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) h01_pos).trans_le
    ((hgreedy.2.2 {0, 1} (by decide)).2)
  exact ⟨witnessD, witnessW, witnessV, 4 / 5, hd_pos, hw_pos, hv_pos, hδ₀, hδ₁, hnot_sub, hspread,
    hgreedy.1, hout_pos, hgreedy.2.1, fun T hT ↦ (hgreedy.2.2 T hT).2⟩

private def decompA : Fin 3 → ℝ := ![10, 1, 1]
private def decompB : Fin 3 → ℝ := ![1, 1, 1]

/-- Concrete non-submodular single-ratio witness on `Fin 3` (`a = ![10, 1, 1]`, `b₀ = 1`,
`b = ![1, 1, 1]`): `singleRatio a 1 b` is not submodular on `Finset (Fin 3)`, yet decomposes into
`singleRatioSubmodPart` (a nontrivial polymatroid function with convex Lovász extension) plus a
strictly positive `singleRatioRemPart`. -/
theorem exists_not_submodular_singleRatio_decomposition_fin_three :
    ∃ (a : Fin 3 → ℝ) (b₀ : ℝ) (b : Fin 3 → ℝ),
      (∀ i, 0 < a i) ∧ 0 < b₀ ∧ (∀ i, 0 < b i) ∧
      ¬ TauCeti.IsSubmodular (singleRatio a b₀ b) ∧
      (∀ S : Finset (Fin 3), singleRatio a b₀ b S =
        singleRatioSubmodPart Finset.univ_nonempty a b₀ b S +
          singleRatioRemPart Finset.univ_nonempty a b₀ b S) ∧
      IsPolymatroidFn (singleRatioSubmodPart Finset.univ_nonempty a b₀ b) ∧
      ConvexOn ℝ Set.univ
        (lovaszExtension (singleRatioSubmodPart Finset.univ_nonempty a b₀ b)) ∧
      0 < singleRatioSubmodPart Finset.univ_nonempty a b₀ b Finset.univ ∧
      0 < singleRatioRemPart Finset.univ_nonempty a b₀ b Finset.univ := by
  have ha : ∀ i, 0 < decompA i := by intro i; fin_cases i <;> norm_num [decompA]
  have hb : ∀ i, 0 < decompB i := by intro i; fin_cases i <;> norm_num [decompB]
  have hnot_sub : ¬ TauCeti.IsSubmodular (singleRatio decompA 1 decompB) := by
    rw [← isSubmodularOver_univ_iff,
      singleRatio_isSubmodularOver_iff zero_lt_one hb (fun _ _ _ _ ↦ Set.mem_univ _)]
    intro hcert
    have hbad := hcert (S := ({0} : Finset (Fin 3))) (i := 1) (j := 2)
      (by decide) (by decide) (by decide) (Set.mem_univ _)
    have heval : ∀ j : Fin 3, j ≠ 0 → singleRatio decompA 1 decompB (insert j {0}) = 11 / 3 := by
      intro j hj; fin_cases j <;> first | exact False.elim (hj rfl) |
        (rw [singleRatio_def, Finset.sum_insert (by decide), Finset.sum_singleton,
          Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num [decompA, decompB])
    rw [heval 1 (by decide), heval 2 (by decide)] at hbad; norm_num [decompA, decompB] at hbad
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ decompA j / decompB j) = 1 :=
    fin_three_inf_eq (Or.inr (Or.inl (by norm_num [decompA, decompB])))
      (by norm_num [decompA, decompB]) (by norm_num [decompA, decompB])
      (by norm_num [decompA, decompB])
  have hrem_pos : 0 < singleRatioRemPart Finset.univ_nonempty decompA 1 decompB Finset.univ := by
    rw [singleRatioRemPart_def, hinf, singleRatio_def, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [decompA, decompB]
  exact ⟨decompA, 1, decompB, ha, zero_lt_one, hb, hnot_sub,
    singleRatio_eq_submodPart_add_remPart Finset.univ_nonempty decompA 1 decompB,
    isPolymatroidFn_singleRatioSubmodPart Finset.univ_nonempty (fun i ↦ (ha i).le) zero_lt_one hb,
    convexOn_lovaszExtension_singleRatioSubmodPart Finset.univ_nonempty (fun i ↦ (ha i).le)
      zero_lt_one hb,
    singleRatioSubmodPart_pos Finset.univ_nonempty ha zero_lt_one hb Finset.univ_nonempty, hrem_pos⟩

end Witnesses

end Papers.arxiv_2012_07235
