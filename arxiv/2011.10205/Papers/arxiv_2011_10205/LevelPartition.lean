module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Gaitonde, Eva Tardos, "Virtues of
   Patience in Strategic Queuing Systems", arXiv:2011.10205 (v1),
   https://arxiv.org/abs/2011.10205. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2011_10205.Equilibria

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Level Partition of Tight Bottleneck Subsets and Incentive Sparsification

This module formalizes the pairwise server mass-shift calculus, the recursive minimal-tight-subset
level partition of the maximal tight bottleneck set `S₁`, the incentive-sparsification reduction
from arbitrary tight subsets to level-prefix supersets, and the four-queue, three-server Nash
equilibrium witness with multiple competing tight subsets under standard Lean axioms.

## Main declarations

* `shiftSimplex`, `serverMarginal`, `expectedCleared_shiftSimplex_sub`, `clearRatio_shift_le_iff`,
  `clearRatio_shift_lt_iff`, `clearRatio_shift_lt_self_iff`: pairwise server probability mass shift
  on `Convexity.StdSimplex` and exact marginal clearance criteria.
* `minimalMinimizers`, `levelBlocks`, `levelSets`, `levelPrefixUnion`,
  `levelBlocks_pairwise_disjoint`, `levelBlocks_disjoint_server_support`,
  `isRatioMinimizer_levelPrefixUnion_union_biUnion`: recursive minimal-block level decomposition
  of `S₁`, disjointness and disjoint server support, and tightness of level-prefix unions.
* `exists_tight_superset_nonincreasing_of_marginal_le`,
  `exists_tight_superset_nonincreasing_of_deviation`,
  `forall_tight_strict_increase_of_level_supersets`: level-partition incentive sparsification.
* `fig1Service`, `fig1Arrival`, `fig1Profile`, `isCentrallyFeasible_fig1`,
  `minimizerFamily_fig1`, `levelBlocks_fig1`, `isPatientRateNash_fig1`,
  `fig1_shift_outer_to_inner`, `fig1_shift_inner_to_outer`: concrete 4-queue, 3-server Nash
  equilibrium with multiple tight subsets constraining distinct deviations.

## Source correspondence

* Multi-constraint Nash example (`arXiv:2011.10205v1`, Figure 1): `fig1Service`,
  `fig1Arrival`, `fig1Profile`, `isValidSystemParams_fig1`, `isCentrallyFeasible_fig1`,
  `minClearRatio_fig1`, `minClearRatio_fig1_lt_one`, `minimizerFamily_fig1`,
  `nextBottleneckSet_fig1`, `levelBlocks_fig1`, `patientRate_fig1`, `patientRate_fig1_pos`,
  `isPatientRateNash_fig1`, `fig1_shift_outer_to_inner`, `fig1_shift_inner_to_outer`.
* Marginal clearance criterion (Eq. (9)): `shiftSimplex`, `serverMarginal`,
  `expectedCleared_shiftSimplex_sub`, `clearRatio_shiftSimplex_sub`, `clearRatio_shift_le_iff`,
  `clearRatio_shift_lt_iff`, `clearRatio_shift_lt_self_iff`.
* Level partition of `S₁` (Proposition 5.3): `minimalMinimizers`, `levelBlocks`, `levelSets`,
  `levelPrefixUnion`, `levelBlocks_length_pos`, `levelBlocks_pairwise_disjoint`,
  `levelBlocks_disjoint_server_support`, `levelPrefixUnion_length`,
  `exists_mem_levelBlocks_of_mem_nextBottleneckSet`, `isRatioMinimizer_levelPrefixUnion_succ`,
  `isRatioMinimizer_levelPrefixUnion_union_biUnion`,
  `exists_tight_superset_nonincreasing_of_marginal_le`,
  `exists_tight_superset_nonincreasing_of_deviation`,
  `forall_tight_strict_increase_of_level_supersets`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2011_10205

/-! ### Pairwise server mass-shift deviation and marginal clearance criterion -/

private lemma shiftCoord_mem_simplexCoordSet {m : ℕ} (q : Convexity.StdSimplex ℝ (Fin m))
    {j j' : Fin m} (hjj' : j ≠ j') {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ q.weights j) :
    Function.update (Function.update (fun u ↦ q.weights u) j (q.weights j - δ))
      j' (q.weights j' + δ) ∈ simplexCoordSet m := by
  classical
  refine mem_simplexCoordSet_iff.mpr ⟨fun u ↦ ?_, ?_⟩
  · by_cases huj' : u = j'
    · subst huj'; simp [add_nonneg (q.weights_nonneg u) hδ0]
    · rw [Function.update_of_ne huj']
      by_cases huj : u = j
      · subst huj; simp [sub_nonneg.mpr hδ]
      · rw [Function.update_of_ne huj]; exact q.weights_nonneg u
  · have hj : j ∈ (Finset.univ : Finset (Fin m)).erase j' :=
      Finset.mem_erase.mpr ⟨hjj', Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j'), Function.update_self,
      ← Finset.add_sum_erase _ _ hj, Function.update_of_ne hjj', Function.update_self,
      Finset.sum_congr rfl fun u hu ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1,
          Function.update_of_ne (Finset.mem_erase.mp hu).1]]
    have hsum := q.total_of_fintype
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j'), ← Finset.add_sum_erase _ _ hj] at hsum
    linarith

/-- Shift probability mass `δ ∈ [0, q_j]` in `q : Convexity.StdSimplex ℝ (Fin m)` from server `j`
to server `j'`. When `j = j'`, this returns `q` unchanged. -/
noncomputable def shiftSimplex {m : ℕ} (q : Convexity.StdSimplex ℝ (Fin m)) (j j' : Fin m)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ q.weights j) : Convexity.StdSimplex ℝ (Fin m) := by
  classical
  exact if hjj' : j = j' then q else simplexOfCoord
    (Function.update (Function.update (fun u ↦ q.weights u) j (q.weights j - δ))
      j' (q.weights j' + δ)) (shiftCoord_mem_simplexCoordSet q hjj' hδ0 hδ)

/-- Coordinate weights of `shiftSimplex`. -/
theorem shiftSimplex_weights {m : ℕ} (q : Convexity.StdSimplex ℝ (Fin m)) (j j' : Fin m) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ q.weights j) (u : Fin m) :
    (shiftSimplex q j j' δ hδ0 hδ).weights u =
      if j = j' then q.weights u else if u = j' then q.weights j' + δ
      else if u = j then q.weights j - δ else q.weights u := by
  classical
  dsimp only [shiftSimplex]; split_ifs with hjj' huj' huj
  · rfl
  · subst huj'; simp
  · subst huj; rw [simplexOfCoord_weights, Function.update_of_ne huj', Function.update_self]
  · rw [simplexOfCoord_weights, Function.update_of_ne huj', Function.update_of_ne huj]

@[simp] theorem shiftSimplex_self {m : ℕ} (q : Convexity.StdSimplex ℝ (Fin m)) (j : Fin m)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ q.weights j) : shiftSimplex q j j δ hδ0 hδ = q := by
  ext u; simp [shiftSimplex_weights]

@[simp] theorem shiftSimplex_zero {m : ℕ} (q : Convexity.StdSimplex ℝ (Fin m)) (j j' : Fin m)
    (h0 : (0 : ℝ) ≤ 0 := le_rfl) (hq : 0 ≤ q.weights j := q.weights_nonneg j) :
    shiftSimplex q j j' 0 h0 hq = q := by ext u; rw [shiftSimplex_weights]; split_ifs <;> simp_all

@[simp] theorem shiftSimplex_weights_source {m : ℕ} (q : Convexity.StdSimplex ℝ (Fin m))
    {j j' : Fin m} (hjj' : j ≠ j') (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ q.weights j) :
    (shiftSimplex q j j' δ hδ0 hδ).weights j = q.weights j - δ := by
  simp [shiftSimplex_weights, hjj']

@[simp] theorem shiftSimplex_weights_target {m : ℕ} (q : Convexity.StdSimplex ℝ (Fin m))
    {j j' : Fin m} (hjj' : j ≠ j') (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ q.weights j) :
    (shiftSimplex q j j' δ hδ0 hδ).weights j' = q.weights j' + δ := by
  simp [shiftSimplex_weights, hjj']

@[simp] theorem shiftSimplex_weights_other {m : ℕ} (q : Convexity.StdSimplex ℝ (Fin m))
    (j j' : Fin m) {u : Fin m} (huj : u ≠ j) (huj' : u ≠ j') (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ q.weights j) : (shiftSimplex q j j' δ hδ0 hδ).weights u = q.weights u := by
  simp [shiftSimplex_weights, huj, huj']

section GeneralSystem

variable {n m : ℕ}

/-- Marginal clearance factor `μ_j ∏_{r ∈ V} (1 - p_{r,j})` at server `j` on `V`. -/
def serverMarginal (p : StrategyProfile n m) (μ : Fin m → ℝ) (V : Finset (Fin n)) (j : Fin m) :
    ℝ := μ j * ∏ r ∈ V, (1 - (p r).weights j)

theorem serverMarginal_def :
    @serverMarginal n m = fun p μ V j ↦ μ j * ∏ r ∈ V, (1 - (p r).weights j) := by rfl

@[simp] theorem serverMarginal_apply (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (V : Finset (Fin n)) (j : Fin m) :
    serverMarginal p μ V j = μ j * ∏ r ∈ V, (1 - (p r).weights j) := by rfl

theorem serverMarginal_eq_discountedService (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (V : Finset (Fin n)) (j : Fin m) : serverMarginal p μ V j = discountedService p μ V j := by
  rw [serverMarginal_apply, discountedService_apply]

theorem serverMarginal_nonneg (p : StrategyProfile n m) {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    (V : Finset (Fin n)) (j : Fin m) : 0 ≤ serverMarginal p μ V j := by
  rw [serverMarginal_eq_discountedService]; exact discountedService_nonneg p hμ V j

theorem serverMarginal_anti (p : StrategyProfile n m) {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j)
    {V₁ V₂ : Finset (Fin n)} (hsub : V₁ ⊆ V₂) (j : Fin m) :
    serverMarginal p μ V₂ j ≤ serverMarginal p μ V₁ j := by
  rw [serverMarginal_apply, serverMarginal_apply]
  refine mul_le_mul_of_nonneg_left ?_ (hμ j)
  rw [← Finset.sdiff_union_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun r _ ↦ one_sub_strategy_nonneg p r j)
    (Finset.prod_le_one₀ (fun r _ ↦ one_sub_strategy_nonneg p r j)
      (fun r _ ↦ one_sub_strategy_le_one p r j))

/-- Exact affine change in `expectedCleared` when queue `i ∈ S` shifts probability mass `δ` from
server `j` to server `j' ≠ j`, given higher-priority set `S'` disjoint from `S`. -/
theorem expectedCleared_shiftSimplex_sub (p : StrategyProfile n m) (μ : Fin m → ℝ)
    {S' S : Finset (Fin n)} (hdisj : Disjoint S' S) {i : Fin n} (hi : i ∈ S)
    {j j' : Fin m} (hjj' : j ≠ j') (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ (p i).weights j) :
    expectedCleared (Function.update p i (shiftSimplex (p i) j j' δ hδ0 hδ)) μ S' S -
        expectedCleared p μ S' S =
      δ * (serverMarginal p μ (S' ∪ S.erase i) j' - serverMarginal p μ (S' ∪ S.erase i) j) := by
  classical
  set q := shiftSimplex (p i) j j' δ hδ0 hδ
  set p' := Function.update p i q
  have hiS' : i ∉ S' := Finset.disjoint_right.mp hdisj hi
  have hp'_ne : ∀ r ≠ i, p' r = p r := fun r hr ↦ Function.update_of_ne hr _ _
  have hdiff : expectedCleared p' μ S' S - expectedCleared p μ S' S = ∑ u : Fin m,
      serverMarginal p μ (S' ∪ S.erase i) u * ((p' i).weights u - (p i).weights u) := by
    rw [expectedCleared_apply, expectedCleared_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hpS' : ∏ r ∈ S', (1 - (p' r).weights u) = ∏ r ∈ S', (1 - (p r).weights u) :=
      Finset.prod_congr rfl fun r hr ↦ by rw [hp'_ne r fun h ↦ hiS' (h ▸ hr)]
    have hpEr : ∏ r ∈ S.erase i, (1 - (p' r).weights u) = ∏ r ∈ S.erase i, (1 - (p r).weights u) :=
      Finset.prod_congr rfl fun r hr ↦ by rw [hp'_ne r (Finset.ne_of_mem_erase hr)]
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, hpS', hpEr,
      serverMarginal_apply, Finset.prod_union (Disjoint.mono_right (Finset.erase_subset i S) hdisj)]
    ring
  have hj : j ∈ (Finset.univ : Finset (Fin m)).erase j' :=
    Finset.mem_erase.mpr ⟨hjj', Finset.mem_univ j⟩
  rw [hdiff, ← Finset.add_sum_erase _ _ (Finset.mem_univ j'), ← Finset.add_sum_erase _ _ hj,
    Finset.sum_eq_zero fun u hu ↦ by
      simp [p', q, shiftSimplex_weights_other (p i) j j' (Finset.mem_erase.mp hu).1
        (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 δ hδ0 hδ], add_zero]
  simp only [p', Function.update_self, q, shiftSimplex_weights_target (p i) hjj' δ hδ0 hδ,
    shiftSimplex_weights_source (p i) hjj' δ hδ0 hδ]; ring

/-- Exact affine change in `clearRatio` under `shiftSimplex`. -/
theorem clearRatio_shiftSimplex_sub (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    {S' S : Finset (Fin n)} (hdisj : Disjoint S' S) {i : Fin n} (hi : i ∈ S)
    {j j' : Fin m} (hjj' : j ≠ j') (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ (p i).weights j) :
    clearRatio (Function.update p i (shiftSimplex (p i) j j' δ hδ0 hδ)) μ lam S' S -
        clearRatio p μ lam S' S =
      δ * (serverMarginal p μ (S' ∪ S.erase i) j' - serverMarginal p μ (S' ∪ S.erase i) j) /
        arrivalSum lam S := by
  rw [clearRatio_apply, clearRatio_apply, ← sub_div,
    expectedCleared_shiftSimplex_sub p μ hdisj hi hjj' δ hδ0 hδ]

/-- Marginal clearance criterion: shifting probability mass `δ > 0` of queue `i ∈ S` from server
`j` to `j' ≠ j` does not increase `clearRatio · μ lam ∅ S` iff
`serverMarginal p μ (S.erase i) j' ≤ serverMarginal p μ (S.erase i) j`. -/
theorem clearRatio_shift_le_iff (p : StrategyProfile n m) (μ : Fin m → ℝ) {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 < lam k) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    {j j' : Fin m} (hjj' : j ≠ j') {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ (p i).weights j) :
    clearRatio (Function.update p i (shiftSimplex (p i) j j' δ hδ_pos.le hδ)) μ lam ∅ S ≤
        clearRatio p μ lam ∅ S ↔
      serverMarginal p μ (S.erase i) j' ≤ serverMarginal p μ (S.erase i) j := by
  have hsub := clearRatio_shiftSimplex_sub p μ lam (Finset.disjoint_empty_left S) hi hjj'
    δ hδ_pos.le hδ
  rw [Finset.empty_union] at hsub
  rw [← sub_nonpos, hsub, div_le_iff₀ (arrivalSum_pos hlam ⟨i, hi⟩), zero_mul]
  exact ⟨fun h ↦ by linarith [nonpos_of_mul_nonpos_right h hδ_pos],
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (by linarith)⟩

/-- Strict counterpart of `clearRatio_shift_le_iff`: shifting mass `δ > 0` of queue `i ∈ S` from
`j` to `j' ≠ j` strictly increases `clearRatio · μ lam ∅ S` iff
`serverMarginal p μ (S.erase i) j < serverMarginal p μ (S.erase i) j'`. -/
theorem clearRatio_shift_lt_iff (p : StrategyProfile n m) (μ : Fin m → ℝ) {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 < lam k) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    {j j' : Fin m} (hjj' : j ≠ j') {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ (p i).weights j) :
    clearRatio p μ lam ∅ S <
        clearRatio (Function.update p i (shiftSimplex (p i) j j' δ hδ_pos.le hδ)) μ lam ∅ S ↔
      serverMarginal p μ (S.erase i) j < serverMarginal p μ (S.erase i) j' := by
  rw [← not_le, clearRatio_shift_le_iff p μ hlam hi hjj' hδ_pos hδ, not_le]

/-- Shifting probability mass `δ > 0` of queue `i ∈ S` from `j` to `j' ≠ j` strictly decreases
`clearRatio · μ lam ∅ S` iff
`serverMarginal p μ (S.erase i) j' < serverMarginal p μ (S.erase i) j`. -/
theorem clearRatio_shift_lt_self_iff (p : StrategyProfile n m) (μ : Fin m → ℝ) {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 < lam k) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    {j j' : Fin m} (hjj' : j ≠ j') {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ (p i).weights j) :
    clearRatio (Function.update p i (shiftSimplex (p i) j j' δ hδ_pos.le hδ)) μ lam ∅ S <
        clearRatio p μ lam ∅ S ↔
      serverMarginal p μ (S.erase i) j' < serverMarginal p μ (S.erase i) j := by
  have hsub := clearRatio_shiftSimplex_sub p μ lam (Finset.disjoint_empty_left S) hi hjj'
    δ hδ_pos.le hδ
  rw [Finset.empty_union] at hsub
  rw [← sub_neg, hsub, div_lt_iff₀ (arrivalSum_pos hlam ⟨i, hi⟩), zero_mul]
  exact ⟨fun h ↦ by linarith [neg_of_mul_neg_right h hδ_pos.le],
    fun h ↦ mul_neg_of_pos_of_neg hδ_pos (by linarith)⟩

/-! ### Recursive level partition of the maximal tight bottleneck set `S₁` -/

/-- Inclusion-minimal ratio-minimizing subsets of `I` given priority set `S'`. -/
noncomputable def minimalMinimizers (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (S' I : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (minimizerFamily p μ lam S' I).filter fun C ↦
    ∀ T ∈ minimizerFamily p μ lam S' I, T ⊆ C → C ⊆ T

theorem minimalMinimizers_def (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (S' I : Finset (Fin n)) : minimalMinimizers p μ lam S' I =
      (minimizerFamily p μ lam S' I).filter fun C ↦
        ∀ T ∈ minimizerFamily p μ lam S' I, T ⊆ C → C ⊆ T := by rfl

@[simp] theorem mem_minimalMinimizers {p : StrategyProfile n m} {μ : Fin m → ℝ} {lam : Fin n → ℝ}
    {S' I C : Finset (Fin n)} : C ∈ minimalMinimizers p μ lam S' I ↔
      IsRatioMinimizer p μ lam S' I C ∧ ∀ T, IsRatioMinimizer p μ lam S' I T → T ⊆ C → T = C := by
  rw [minimalMinimizers_def, Finset.mem_filter, mem_minimizerFamily]
  exact and_congr_right fun _ ↦ ⟨fun h T hT hTC ↦
    Finset.Subset.antisymm hTC (h T (mem_minimizerFamily.mpr hT) hTC),
    fun h T hT hTC ↦ (h T (mem_minimizerFamily.mp hT) hTC).symm.subset⟩

theorem minimalMinimizers_nonempty (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (S' : Finset (Fin n)) {I : Finset (Fin n)} (hI : I.Nonempty) :
    (minimalMinimizers p μ lam S' I).Nonempty := by
  obtain ⟨C, hC_mem, hC_min⟩ := Finset.exists_min_image (minimizerFamily p μ lam S' I) Finset.card
    (minimizerFamily_nonempty p μ lam S' hI)
  exact ⟨C, mem_minimalMinimizers.mpr ⟨mem_minimizerFamily.mp hC_mem, fun T hT hTC ↦
    Finset.eq_of_subset_of_card_le hTC (hC_min T (mem_minimizerFamily.mpr hT))⟩⟩

theorem minimalMinimizers_disjoint_of_ne {p : StrategyProfile n m} {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k) {S' I C₁ C₂ : Finset (Fin n)}
    (hC₁ : C₁ ∈ minimalMinimizers p μ lam S' I) (hC₂ : C₂ ∈ minimalMinimizers p μ lam S' I)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hinter_ne
  rcases mem_minimalMinimizers.mp hC₁ with ⟨hm₁, hmin₁⟩
  rcases mem_minimalMinimizers.mp hC₂ with ⟨hm₂, hmin₂⟩
  have hm_i := hm₁.inter hμ hlam hm₂ (Finset.nonempty_iff_ne_empty.mpr hinter_ne)
  exact hne ((hmin₁ _ hm_i Finset.inter_subset_left).symm.trans
    (hmin₂ _ hm_i Finset.inter_subset_right))

private lemma card_sdiff_minimalMinimizers_lt (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S₁ U : Finset (Fin n)) (hrem : (S₁ \ U).Nonempty) :
    (S₁ \ (U ∪ (minimalMinimizers p μ lam U (S₁ \ U)).biUnion id)).card < (S₁ \ U).card := by
  obtain ⟨C, hC⟩ := minimalMinimizers_nonempty p μ lam U hrem
  rcases isRatioMinimizer_iff.mp (mem_minimalMinimizers.mp hC).1 with ⟨⟨x, hxC⟩, hC_sub, _⟩
  refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_sdiff, Finset.mem_union] at hy
    exact Finset.mem_sdiff.mpr ⟨hy.1, fun hyU ↦ hy.2 (Or.inl hyU)⟩
  · have hx_in := hsub (hC_sub hxC)
    rw [Finset.mem_sdiff, Finset.mem_union] at hx_in
    exact hx_in.2 (Or.inr (Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩))

private noncomputable def levelBlocksAux (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S₁ U : Finset (Fin n)) : List (Finset (Finset (Fin n))) :=
  if _hrem : (S₁ \ U).Nonempty then
    let B := minimalMinimizers p μ lam U (S₁ \ U)
    B :: levelBlocksAux p μ lam S₁ (U ∪ B.biUnion id)
  else []
termination_by (S₁ \ U).card
decreasing_by exact card_sdiff_minimalMinimizers_lt p μ lam S₁ U _hrem

private lemma levelBlocksAux_empty (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (S₁ U : Finset (Fin n)) (h : ¬ (S₁ \ U).Nonempty) : levelBlocksAux p μ lam S₁ U = [] := by
  rw [levelBlocksAux, dite_eq_right_iff.mpr fun hrem ↦ absurd hrem h]

private lemma levelBlocksAux_of_nonempty (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (S₁ U : Finset (Fin n)) (hrem : (S₁ \ U).Nonempty) :
    levelBlocksAux p μ lam S₁ U = minimalMinimizers p μ lam U (S₁ \ U) ::
      levelBlocksAux p μ lam S₁ (U ∪ (minimalMinimizers p μ lam U (S₁ \ U)).biUnion id) := by
  rw [levelBlocksAux, dite_eq_left_iff.mpr fun h ↦ absurd hrem h]

/-- Recursive level-block decomposition of `S₁ = nextBottleneckSet p μ lam ∅ Finset.univ`. -/
noncomputable def levelBlocks (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    List (Finset (Finset (Fin n))) :=
  levelBlocksAux p μ lam (nextBottleneckSet p μ lam ∅ Finset.univ) ∅

/-- Queue subsets at each level of `S₁`, obtained as the union of minimal blocks at each level. -/
noncomputable def levelSets (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    List (Finset (Fin n)) := (levelBlocks p μ lam).map fun B ↦ B.biUnion id

theorem levelSets_def (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    levelSets p μ lam = (levelBlocks p μ lam).map fun B ↦ B.biUnion id := by rfl

@[simp] theorem levelSets_length (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    (levelSets p μ lam).length = (levelBlocks p μ lam).length := by simp [levelSets_def]

@[simp] theorem levelSets_getElem (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    {ℓ : ℕ} (hℓ : ℓ < (levelSets p μ lam).length) :
    (levelSets p μ lam)[ℓ] = ((levelBlocks p μ lam)[ℓ]'(by simpa using hℓ)).biUnion id := by
  simp [levelSets_def]

/-- Cumulative union `U_k = ⋃_{ℓ < k} L_ℓ` of all queues at levels strictly below `k`. -/
noncomputable def levelPrefixUnion (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (k : ℕ) : Finset (Fin n) := prefixUnion (levelSets p μ lam) k

theorem levelPrefixUnion_def (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) (k : ℕ) :
    levelPrefixUnion p μ lam k = prefixUnion (levelSets p μ lam) k := by rfl

@[simp] theorem levelPrefixUnion_zero (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    levelPrefixUnion p μ lam 0 = ∅ := by simp [levelPrefixUnion_def]

theorem levelPrefixUnion_succ (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    {ℓ : ℕ} (hℓ : ℓ < (levelBlocks p μ lam).length) :
    levelPrefixUnion p μ lam (ℓ + 1) =
      levelPrefixUnion p μ lam ℓ ∪ ((levelBlocks p μ lam)[ℓ]).biUnion id := by
  have hℓ' : ℓ < (levelSets p μ lam).length := by simpa using hℓ
  rw [levelPrefixUnion_def, levelPrefixUnion_def, prefixUnion_succ _ hℓ', levelSets_getElem]

theorem levelPrefixUnion_mono (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    levelPrefixUnion p μ lam k₁ ⊆ levelPrefixUnion p μ lam k₂ := by
  induction k₂ with
  | zero => rcases Nat.eq_zero_of_le_zero hle with rfl; exact le_rfl
  | succ k₂ ih =>
    rcases Nat.of_le_succ hle with hlt | rfl
    · refine (ih hlt).trans ?_
      rw [levelPrefixUnion_def, levelPrefixUnion_def, prefixUnion_apply, prefixUnion_apply,
        List.take_add_one]
      cases (levelSets p μ lam)[k₂]? <;> simp
    · exact le_rfl

private lemma foldl_union_cons_aux :
    ∀ (L : List (Finset (Fin n))) (A : Finset (Fin n)), L.foldl (· ∪ ·) A = A ∪ L.foldl (· ∪ ·) ∅
  | [], A => by simp
  | S :: rest, A => by
      rw [List.foldl_cons, List.foldl_cons, Finset.empty_union,
        foldl_union_cons_aux rest (A ∪ S), foldl_union_cons_aux rest S, Finset.union_assoc]

private lemma prefixUnion_cons_succ_aux (S : Finset (Fin n)) (rest : List (Finset (Fin n)))
    (k : ℕ) : prefixUnion (S :: rest) (k + 1) = S ∪ prefixUnion rest k := by
  rw [prefixUnion_apply, prefixUnion_apply, List.take_succ_cons, List.foldl_cons,
    Finset.empty_union, foldl_union_cons_aux]

private lemma levelBlocksAux_props (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (S₁ U : Finset (Fin n)) :
    (∀ B ∈ levelBlocksAux p μ lam S₁ U, B.Nonempty ∧ ∀ C ∈ B, C.Nonempty ∧ C ⊆ S₁ \ U) ∧
    ((levelBlocksAux p μ lam S₁ U).map fun B ↦ B.biUnion id).Pairwise Disjoint ∧
    ((levelBlocksAux p μ lam S₁ U).map fun B ↦ B.biUnion id).foldr (· ∪ ·) ∅ = S₁ \ U := by
  induction hk : (S₁ \ U).card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    by_cases hrem : (S₁ \ U).Nonempty
    · rw [levelBlocksAux_of_nonempty p μ lam S₁ U hrem]
      set B₀ := minimalMinimizers p μ lam U (S₁ \ U)
      have hB₀_sub : B₀.biUnion id ⊆ S₁ \ U := Finset.biUnion_subset.mpr fun C hC ↦
        (isRatioMinimizer_iff.mp (mem_minimalMinimizers.mp hC).1).2.1
      rcases ih _ (hk ▸ card_sdiff_minimalMinimizers_lt p μ lam S₁ U hrem)
        (U ∪ B₀.biUnion id) rfl with ⟨hmem_ih, hpair_ih, hfold_ih⟩
      have hsdiff_eq : S₁ \ (U ∪ B₀.biUnion id) = (S₁ \ U) \ B₀.biUnion id := by
        ext x; simp [and_assoc]
      refine ⟨fun B hB ↦ ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hB with rfl | hB_rest
        · refine ⟨minimalMinimizers_nonempty p μ lam U hrem, fun C hC ↦ ?_⟩
          rcases isRatioMinimizer_iff.mp (mem_minimalMinimizers.mp hC).1 with ⟨hCne, hCsub, _⟩
          exact ⟨hCne, hCsub⟩
        · rcases hmem_ih B hB_rest with ⟨hBne, hC_all⟩
          exact ⟨hBne, fun C hC ↦ ⟨(hC_all C hC).1,
            (hC_all C hC).2.trans (hsdiff_eq ▸ Finset.sdiff_subset)⟩⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun L hL ↦ ?_, hpair_ih⟩
        rcases List.mem_map.mp hL with ⟨B, hB, rfl⟩
        exact Disjoint.mono_right (Finset.biUnion_subset.mpr fun C hC ↦
          hsdiff_eq ▸ (hmem_ih B hB).2 C hC |>.2) disjoint_sdiff_self_right
      · rw [List.map_cons, List.foldr_cons, hfold_ih, hsdiff_eq]
        exact Finset.union_sdiff_of_subset hB₀_sub
    · rw [levelBlocksAux_empty p μ lam S₁ U hrem, Finset.not_nonempty_iff_eq_empty.mp hrem]; simp

private lemma levelBlocksAux_getElem (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    ∀ (ℓ : ℕ) (S₁ U : Finset (Fin n)) (hℓ : ℓ < (levelBlocksAux p μ lam S₁ U).length),
      let pref := prefixUnion ((levelBlocksAux p μ lam S₁ U).map fun B ↦ B.biUnion id) ℓ
      (S₁ \ (U ∪ pref)).Nonempty ∧
        (levelBlocksAux p μ lam S₁ U)[ℓ] = minimalMinimizers p μ lam (U ∪ pref) (S₁ \ (U ∪ pref))
  | 0, S₁, U, hℓ => by
      have hrem : (S₁ \ U).Nonempty := by
        by_contra h; rw [levelBlocksAux_empty p μ lam S₁ U h] at hℓ; exact Nat.not_lt_zero _ hℓ
      simp [levelBlocksAux_of_nonempty p μ lam S₁ U hrem, hrem]
  | ℓ + 1, S₁, U, hℓ => by
      have hrem : (S₁ \ U).Nonempty := by
        by_contra h; rw [levelBlocksAux_empty p μ lam S₁ U h] at hℓ; exact Nat.not_lt_zero _ hℓ
      set B₀ := minimalMinimizers p μ lam U (S₁ \ U)
      have hℓ' : ℓ < (levelBlocksAux p μ lam S₁ (U ∪ B₀.biUnion id)).length := by
        rw [levelBlocksAux_of_nonempty p μ lam S₁ U hrem, List.length_cons] at hℓ
        exact Nat.lt_of_succ_lt_succ hℓ
      rcases levelBlocksAux_getElem p μ lam ℓ S₁ (U ∪ B₀.biUnion id) hℓ' with ⟨hne, hget⟩
      have hpref : prefixUnion ((levelBlocksAux p μ lam S₁ U).map fun B ↦ B.biUnion id) (ℓ + 1) =
          B₀.biUnion id ∪ prefixUnion
            ((levelBlocksAux p μ lam S₁ (U ∪ B₀.biUnion id)).map fun B ↦ B.biUnion id) ℓ := by
        rw [levelBlocksAux_of_nonempty p μ lam S₁ U hrem, List.map_cons]
        exact prefixUnion_cons_succ_aux _ _ ℓ
      have hcons : (levelBlocksAux p μ lam S₁ U)[ℓ + 1] =
          (levelBlocksAux p μ lam S₁ (U ∪ B₀.biUnion id))[ℓ] := by
        simp [levelBlocksAux_of_nonempty p μ lam S₁ U hrem, B₀]
      dsimp only; rw [hcons, hpref, ← Finset.union_assoc]; exact ⟨hne, hget⟩

/-- When `0 < n`, the level decomposition of `S₁` has at least one level (`0 < s`). -/
theorem levelBlocks_length_pos (hn : 0 < n) (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) : 0 < (levelBlocks p μ lam).length := by
  have hS₁ : (nextBottleneckSet p μ lam ∅ Finset.univ \ ∅).Nonempty := by
    simpa using nextBottleneckSet_nonempty p μ lam ∅ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [levelBlocks, levelBlocksAux_of_nonempty p μ lam _ ∅ hS₁]; exact Nat.zero_lt_succ _

/-- Characterization of the `ℓ`-th level block family of `S₁`. -/
theorem levelBlocks_getElem_eq (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    {ℓ : ℕ} (hℓ : ℓ < (levelBlocks p μ lam).length) :
    (nextBottleneckSet p μ lam ∅ Finset.univ \ levelPrefixUnion p μ lam ℓ).Nonempty ∧
      (levelBlocks p μ lam)[ℓ] = minimalMinimizers p μ lam (levelPrefixUnion p μ lam ℓ)
        (nextBottleneckSet p μ lam ∅ Finset.univ \ levelPrefixUnion p μ lam ℓ) := by
  rcases levelBlocksAux_getElem p μ lam ℓ (nextBottleneckSet p μ lam ∅ Finset.univ) ∅ hℓ with
    ⟨hne, hget⟩
  simp only [Finset.empty_union] at hne hget; exact ⟨hne, hget⟩

/-- Every level block family is nonempty, and every block `C` at level `ℓ` is nonempty and
contained in `S₁ \ levelPrefixUnion p μ lam ℓ`. -/
theorem mem_levelBlocks_nonempty_subset (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) {ℓ : ℕ} (hℓ : ℓ < (levelBlocks p μ lam).length) :
    ((levelBlocks p μ lam)[ℓ]).Nonempty ∧ ∀ C ∈ (levelBlocks p μ lam)[ℓ],
      C.Nonempty ∧ C ⊆ nextBottleneckSet p μ lam ∅ Finset.univ \ levelPrefixUnion p μ lam ℓ := by
  rcases levelBlocks_getElem_eq p μ lam hℓ with ⟨hrem, hget⟩
  rw [hget]; refine ⟨minimalMinimizers_nonempty p μ lam _ hrem, fun C hC ↦ ?_⟩
  rcases isRatioMinimizer_iff.mp (mem_minimalMinimizers.mp hC).1 with ⟨hCne, hCsub, _⟩
  exact ⟨hCne, hCsub⟩

/-- The level sets of `S₁` are pairwise disjoint and their union equals
`nextBottleneckSet p μ lam ∅ Finset.univ`. -/
theorem levelSets_pairwise_disjoint_and_sup (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) : (levelSets p μ lam).Pairwise Disjoint ∧
      (levelSets p μ lam).foldr (· ∪ ·) ∅ = nextBottleneckSet p μ lam ∅ Finset.univ := by
  rcases levelBlocksAux_props p μ lam (nextBottleneckSet p μ lam ∅ Finset.univ) ∅ with ⟨_, hp, hf⟩
  simpa [levelSets_def, levelBlocks] using And.intro hp hf

/-- Distinct blocks across all levels of `levelBlocks p μ lam` are pairwise disjoint. -/
theorem levelBlocks_pairwise_disjoint (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k)
    {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁ < (levelBlocks p μ lam).length)
    (hℓ₂ : ℓ₂ < (levelBlocks p μ lam).length) {C₁ C₂ : Finset (Fin n)}
    (hC₁ : C₁ ∈ (levelBlocks p μ lam)[ℓ₁]) (hC₂ : C₂ ∈ (levelBlocks p μ lam)[ℓ₂])
    (hne : ℓ₁ ≠ ℓ₂ ∨ C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  by_cases hℓ_eq : ℓ₁ = ℓ₂
  · subst hℓ_eq; rcases levelBlocks_getElem_eq p μ lam hℓ₁ with ⟨_, hget⟩; rw [hget] at hC₁ hC₂
    exact minimalMinimizers_disjoint_of_ne hμ hlam hC₁ hC₂ (hne.resolve_left (not_not.mpr rfl))
  · have hpair := (levelSets_pairwise_disjoint_and_sup p μ lam).1
    have hℓ₁' : ℓ₁ < (levelSets p μ lam).length := by simpa using hℓ₁
    have hℓ₂' : ℓ₂ < (levelSets p μ lam).length := by simpa using hℓ₂
    have hdisj_L : Disjoint (levelSets p μ lam)[ℓ₁] (levelSets p μ lam)[ℓ₂] :=
      (lt_or_gt_of_ne hℓ_eq).elim
        (fun hlt ↦ List.pairwise_iff_getElem.mp hpair ℓ₁ ℓ₂ hℓ₁' hℓ₂' hlt)
        (fun hgt ↦ (List.pairwise_iff_getElem.mp hpair ℓ₂ ℓ₁ hℓ₂' hℓ₁' hgt).symm)
    rw [levelSets_getElem, levelSets_getElem] at hdisj_L
    exact Disjoint.mono (Finset.subset_biUnion_of_mem id hC₁)
      (Finset.subset_biUnion_of_mem id hC₂) hdisj_L

/-- Distinct minimal blocks `C₁ ≠ C₂` at the same level `ℓ` disjointly mix on every server `j`
with positive residual capacity after `levelPrefixUnion p μ lam ℓ`. -/
theorem levelBlocks_disjoint_server_support (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k)
    {ℓ : ℕ} (hℓ : ℓ < (levelBlocks p μ lam).length) {C₁ C₂ : Finset (Fin n)}
    (hC₁ : C₁ ∈ (levelBlocks p μ lam)[ℓ]) (hC₂ : C₂ ∈ (levelBlocks p μ lam)[ℓ]) (hne : C₁ ≠ C₂) :
    ∀ j : Fin m, 0 < discountedService p μ (levelPrefixUnion p μ lam ℓ) j →
      ∀ i₁ ∈ C₁, ∀ i₂ ∈ C₂, (p i₁).weights j = 0 ∨ (p i₂).weights j = 0 := by
  have hdisj := levelBlocks_pairwise_disjoint p hμ hlam hℓ hℓ hC₁ hC₂ (Or.inr hne)
  rcases levelBlocks_getElem_eq p μ lam hℓ with ⟨_, hget⟩; rw [hget] at hC₁ hC₂
  exact ((mem_minimalMinimizers.mp hC₁).1.disjoint_server_support hμ hlam
    disjoint_sdiff_self_right hdisj (mem_minimalMinimizers.mp hC₂).1).2

private lemma foldl_union_eq_foldr_aux :
    ∀ (L : List (Finset (Fin n))), L.foldl (· ∪ ·) ∅ = L.foldr (· ∪ ·) ∅
  | [] => rfl
  | S :: rest => by
      rw [List.foldl_cons, List.foldr_cons, Finset.empty_union,
        foldl_union_cons_aux rest S, foldl_union_eq_foldr_aux rest]

/-- The full prefix union across all `s = (levelBlocks p μ lam).length` levels equals `S₁`. -/
theorem levelPrefixUnion_length (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    levelPrefixUnion p μ lam (levelBlocks p μ lam).length =
      nextBottleneckSet p μ lam ∅ Finset.univ := by
  rw [levelPrefixUnion_def, prefixUnion_apply, ← levelSets_length p μ lam, List.take_length,
    foldl_union_eq_foldr_aux, (levelSets_pairwise_disjoint_and_sup p μ lam).2]

private lemma exists_getElem_of_mem_foldr_aux :
    ∀ (L : List (Finset (Fin n))) {i : Fin n},
      i ∈ L.foldr (· ∪ ·) ∅ → ∃ (ℓ : ℕ) (hℓ : ℓ < L.length), i ∈ L[ℓ]
  | [], _, h => absurd h (Finset.notMem_empty _)
  | _ :: rest, _, h => (Finset.mem_union.mp (by simpa using h)).elim
      (fun hiS ↦ ⟨0, Nat.zero_lt_succ _, hiS⟩)
      (fun hr ↦ let ⟨ℓ, hℓ, hiℓ⟩ := exists_getElem_of_mem_foldr_aux rest hr
        ⟨ℓ + 1, Nat.succ_lt_succ hℓ, hiℓ⟩)

/-- Every queue `i ∈ nextBottleneckSet p μ lam ∅ Finset.univ` belongs to some minimal block `C`
at some level `ℓ < (levelBlocks p μ lam).length`. -/
theorem exists_mem_levelBlocks_of_mem_nextBottleneckSet (p : StrategyProfile n m)
    (μ : Fin m → ℝ) (lam : Fin n → ℝ) {i : Fin n}
    (hi : i ∈ nextBottleneckSet p μ lam ∅ Finset.univ) :
    ∃ (ℓ : ℕ) (hℓ : ℓ < (levelBlocks p μ lam).length) (C : Finset (Fin n)),
      C ∈ (levelBlocks p μ lam)[ℓ] ∧ i ∈ C := by
  rw [← (levelSets_pairwise_disjoint_and_sup p μ lam).2] at hi
  rcases exists_getElem_of_mem_foldr_aux (levelSets p μ lam) hi with ⟨ℓ, hℓs, hiL⟩
  have hℓ : ℓ < (levelBlocks p μ lam).length := by simpa using hℓs
  rw [levelSets_getElem] at hiL
  rcases Finset.mem_biUnion.mp hiL with ⟨C, hC, hiC⟩; exact ⟨ℓ, hℓ, C, hC, hiC⟩

private lemma clearRatio_eq_minClearRatio_iff_union_tight (p : StrategyProfile n m) {μ : Fin m → ℝ}
    {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k) (huniv : (Finset.univ : Finset (Fin n)).Nonempty)
    {W T : Finset (Fin n)} (hW : W = ∅ ∨ IsRatioMinimizer p μ lam ∅ Finset.univ W)
    (hT : T.Nonempty) (hdisj : Disjoint W T) :
    minClearRatio p μ lam ∅ Finset.univ huniv ≤ clearRatio p μ lam W T ∧
      (clearRatio p μ lam W T = minClearRatio p μ lam ∅ Finset.univ huniv ↔
        IsRatioMinimizer p μ lam ∅ Finset.univ (W ∪ T)) := by
  set f_star := minClearRatio p μ lam ∅ Finset.univ huniv
  rcases hW with rfl | hW_min
  · simp only [Finset.empty_union, isRatioMinimizer_iff_eq_minClearRatio huniv, hT,
      Finset.subset_univ, true_and]
    exact ⟨minClearRatio_le p μ lam ∅ Finset.univ huniv hT (Finset.subset_univ T), Iff.rfl⟩
  · rcases (isRatioMinimizer_iff_eq_minClearRatio huniv).mp hW_min with ⟨hW_ne, _, hW_eq⟩
    change clearRatio p μ lam ∅ W = f_star at hW_eq
    have hWT_ne : (W ∪ T).Nonempty := hT.mono Finset.subset_union_right
    have hbW := arrivalSum_pos hlam hW_ne; have hbT := arrivalSum_pos hlam hT
    have hmed := clearRatio_union_disjoint p μ lam hdisj (Finset.disjoint_empty_left W)
    rw [Finset.empty_union, fracSum_mk] at hmed
    have hge_WT : f_star ≤ clearRatio p μ lam ∅ (W ∪ T) :=
      minClearRatio_le p μ lam ∅ Finset.univ huniv hWT_ne (Finset.subset_univ _)
    have hge_T : f_star ≤ clearRatio p μ lam W T := by
      rw [hmed, ← hW_eq, clearRatio_apply p μ lam ∅ W] at hge_WT
      have h := (le_mediant_iff hbW hbT).mp hge_WT
      rwa [← clearRatio_apply, ← clearRatio_apply, hW_eq] at h
    refine ⟨hge_T, ?_⟩; rw [isRatioMinimizer_iff_eq_minClearRatio huniv]
    change clearRatio p μ lam W T = f_star ↔ _ ∧ _ ∧ clearRatio p μ lam ∅ (W ∪ T) = f_star
    simp only [hWT_ne, Finset.subset_univ, true_and, hmed]
    rw [← hW_eq, clearRatio_apply p μ lam ∅ W, mediant_eq_left_iff hbW hbT,
      ← clearRatio_apply, ← clearRatio_apply]

private lemma residual_minimizer_iff (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k)
    (huniv : (Finset.univ : Finset (Fin n)).Nonempty) {U : Finset (Fin n)}
    (hU_sub : U ⊆ nextBottleneckSet p μ lam ∅ Finset.univ)
    (hU_tight : U = ∅ ∨ IsRatioMinimizer p μ lam ∅ Finset.univ U)
    (hrem : (nextBottleneckSet p μ lam ∅ Finset.univ \ U).Nonempty) :
    let S₁ := nextBottleneckSet p μ lam ∅ Finset.univ
    let f_star := minClearRatio p μ lam ∅ Finset.univ huniv
    (∀ T, T.Nonempty → T ⊆ S₁ \ U → f_star ≤ clearRatio p μ lam U T) ∧
      minClearRatio p μ lam U (S₁ \ U) hrem = f_star ∧
      ∀ T, IsRatioMinimizer p μ lam U (S₁ \ U) T ↔
        T.Nonempty ∧ T ⊆ S₁ \ U ∧ IsRatioMinimizer p μ lam ∅ Finset.univ (U ∪ T) := by
  set S₁ := nextBottleneckSet p μ lam ∅ Finset.univ
  set f_star := minClearRatio p μ lam ∅ Finset.univ huniv
  have hpart : ∀ T, T.Nonempty → T ⊆ S₁ \ U → f_star ≤ clearRatio p μ lam U T ∧
      (clearRatio p μ lam U T = f_star ↔ IsRatioMinimizer p μ lam ∅ Finset.univ (U ∪ T)) :=
    fun T hT hTU ↦ clearRatio_eq_minClearRatio_iff_union_tight p hlam huniv hU_tight hT
      (Disjoint.mono_right hTU disjoint_sdiff_self_right)
  have hrem_eq : clearRatio p μ lam U (S₁ \ U) = f_star :=
    (hpart (S₁ \ U) hrem le_rfl).2.mpr ((Finset.union_sdiff_of_subset hU_sub).symm ▸
      isRatioMinimizer_nextBottleneckSet p hμ hlam ∅ huniv)
  have hmin_eq : minClearRatio p μ lam U (S₁ \ U) hrem = f_star :=
    le_antisymm (hrem_eq ▸ minClearRatio_le p μ lam U (S₁ \ U) hrem hrem le_rfl)
      ((le_minClearRatio_iff p μ lam U (S₁ \ U) hrem).mpr fun T hT hTU ↦ (hpart T hT hTU).1)
  refine ⟨fun T hT hTU ↦ (hpart T hT hTU).1, hmin_eq, fun T ↦ ?_⟩
  rw [isRatioMinimizer_iff_eq_minClearRatio hrem, hmin_eq]
  exact and_congr_right fun hT ↦ and_congr_right fun hTU ↦ (hpart T hT hTU).2

private lemma biUnion_isRatioMinimizer (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k) {S' I : Finset (Fin n)}
    {ℬ : Finset (Finset (Fin n))} (hℬ_ne : ℬ.Nonempty)
    (hℬ : ∀ C ∈ ℬ, IsRatioMinimizer p μ lam S' I C) :
    IsRatioMinimizer p μ lam S' I (ℬ.biUnion id) := by
  classical
  induction ℬ using Finset.cons_induction with
  | empty => exact absurd hℬ_ne Finset.not_nonempty_empty
  | cons C rest _ ih =>
    rw [Finset.cons_eq_insert, Finset.biUnion_insert]
    have hC := hℬ C (Finset.mem_cons_self C rest)
    by_cases hrest : rest.Nonempty
    · exact hC.union hμ hlam (ih hrest fun D hD ↦ hℬ D (Finset.mem_cons_of_mem hD))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hrest, Finset.biUnion_empty, id_eq,
        Finset.union_empty]; exact hC

private lemma levelPrefixUnion_subset_and_tight (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k)
    (huniv : (Finset.univ : Finset (Fin n)).Nonempty) :
    ∀ k ≤ (levelBlocks p μ lam).length,
      levelPrefixUnion p μ lam k ⊆ nextBottleneckSet p μ lam ∅ Finset.univ ∧
        (levelPrefixUnion p μ lam k = ∅ ∨
          IsRatioMinimizer p μ lam ∅ Finset.univ (levelPrefixUnion p μ lam k))
  | 0, _ => ⟨by simp, Or.inl (levelPrefixUnion_zero p μ lam)⟩
  | ℓ + 1, hℓ1 => by
      have hℓ : ℓ < (levelBlocks p μ lam).length := hℓ1
      rcases levelPrefixUnion_subset_and_tight p hμ hlam huniv ℓ hℓ.le with ⟨hU_sub, hU_tight⟩
      rcases levelBlocks_getElem_eq p μ lam hℓ with ⟨hrem, hget⟩
      rcases mem_levelBlocks_nonempty_subset p μ lam hℓ with ⟨hB_ne, hB_mem⟩
      have hres := residual_minimizer_iff p hμ hlam huniv hU_sub hU_tight hrem
      have hbi_min := biUnion_isRatioMinimizer p hμ hlam hB_ne fun C hC ↦
        (mem_minimalMinimizers.mp (hget ▸ hC)).1
      rw [levelPrefixUnion_succ p μ lam hℓ]
      exact ⟨Finset.union_subset hU_sub (Finset.biUnion_subset.mpr fun C hC ↦
        (hB_mem C hC).2.trans Finset.sdiff_subset), Or.inr ((hres.2.2 _ |>.mp hbi_min).2.2)⟩

/-- Every cumulative level prefix `levelPrefixUnion p μ lam (ℓ + 1)` (`ℓ < s`) is tight. -/
theorem isRatioMinimizer_levelPrefixUnion_succ (hn : 0 < n) (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k)
    {ℓ : ℕ} (hℓ : ℓ < (levelBlocks p μ lam).length) :
    IsRatioMinimizer p μ lam ∅ Finset.univ (levelPrefixUnion p μ lam (ℓ + 1)) := by
  rcases (levelPrefixUnion_subset_and_tight p hμ hlam ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (ℓ + 1) hℓ).2
    with hemp | hmin
  · rcases mem_levelBlocks_nonempty_subset p μ lam hℓ with ⟨⟨C, hC⟩, hC_all⟩
    rcases (hC_all C hC).1 with ⟨x, hx⟩
    have hx_in : x ∈ levelPrefixUnion p μ lam (ℓ + 1) := by
      rw [levelPrefixUnion_succ p μ lam hℓ]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, hx⟩)
    exact absurd (hemp ▸ hx_in) (Finset.notMem_empty x)
  · exact hmin

/-- Union of all levels `< ℓ` with any subset `ℬ` of level-`ℓ` minimal blocks is tight whenever
it is nonempty. -/
theorem isRatioMinimizer_levelPrefixUnion_union_biUnion (hn : 0 < n) (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k)
    {ℓ : ℕ} (hℓ : ℓ < (levelBlocks p μ lam).length)
    {ℬ : Finset (Finset (Fin n))} (hℬ : ℬ ⊆ (levelBlocks p μ lam)[ℓ])
    (hne : (levelPrefixUnion p μ lam ℓ ∪ ℬ.biUnion id).Nonempty) :
    IsRatioMinimizer p μ lam ∅ Finset.univ (levelPrefixUnion p μ lam ℓ ∪ ℬ.biUnion id) := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rcases levelPrefixUnion_subset_and_tight p hμ hlam huniv ℓ hℓ.le with ⟨hU_sub, hU_tight⟩
  rcases levelBlocks_getElem_eq p μ lam hℓ with ⟨hrem, hget⟩
  by_cases hℬ_ne : ℬ.Nonempty
  · have hbi_min := biUnion_isRatioMinimizer p hμ hlam hℬ_ne fun C hC ↦
      (mem_minimalMinimizers.mp (hget ▸ hℬ hC)).1
    exact ((residual_minimizer_iff p hμ hlam huniv hU_sub hU_tight hrem).2.2 _ |>.mp hbi_min).2.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hℬ_ne, Finset.biUnion_empty, Finset.union_empty]
      at hne ⊢
    exact hU_tight.elim (fun hemp ↦ absurd (hemp ▸ hne) Finset.not_nonempty_empty) id

/-! ### Level-partition incentive sparsification -/

/-- Level-partition incentive sparsification (marginal form): if queue `i` belongs to a level-`ℓ`
minimal block `C ∈ (levelBlocks p μ lam)[ℓ]`, places positive probability on server `j`, and
belongs to some tight subset `S` with
`serverMarginal p μ (S.erase i) j' ≤ serverMarginal p μ (S.erase i) j`, then there exists a tight
superset `S' ⊇ S` containing `levelPrefixUnion p μ lam (ℓ + 1)` with exact marginal equality at `j`
and `serverMarginal p μ (S'.erase i) j' ≤ serverMarginal p μ (S'.erase i) j`. -/
theorem exists_tight_superset_nonincreasing_of_marginal_le (hn : 0 < n) (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ u, 0 ≤ μ u) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k)
    {ℓ : ℕ} (hℓ : ℓ < (levelBlocks p μ lam).length) {C : Finset (Fin n)}
    (hC : C ∈ (levelBlocks p μ lam)[ℓ]) {i : Fin n} (hiC : i ∈ C) {S : Finset (Fin n)}
    (hS : IsRatioMinimizer p μ lam ∅ Finset.univ S) (hiS : i ∈ S) {j j' : Fin m}
    (hpij : 0 < (p i).weights j)
    (hmarg : serverMarginal p μ (S.erase i) j' ≤ serverMarginal p μ (S.erase i) j) :
    ∃ S' : Finset (Fin n), IsRatioMinimizer p μ lam ∅ Finset.univ S' ∧ S ⊆ S' ∧
      levelPrefixUnion p μ lam (ℓ + 1) ⊆ S' ∧
      serverMarginal p μ (S'.erase i) j = serverMarginal p μ (S.erase i) j ∧
      serverMarginal p μ (S'.erase i) j' ≤ serverMarginal p μ (S'.erase i) j := by
  classical
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let S₁ := nextBottleneckSet p μ lam ∅ Finset.univ
  let U := levelPrefixUnion p μ lam ℓ
  let V := levelPrefixUnion p μ lam (ℓ + 1) \ C
  have hC_sub_rem : C ⊆ S₁ \ U := (mem_levelBlocks_nonempty_subset p μ lam hℓ).2 C hC |>.2
  rcases levelBlocks_getElem_eq p μ lam hℓ with ⟨hrem, hget⟩
  rcases mem_minimalMinimizers.mp (show C ∈ minimalMinimizers p μ lam U (S₁ \ U) from hget ▸ hC)
    with ⟨hC_min, hC_minimal⟩
  rcases levelPrefixUnion_subset_and_tight p hμ hlam huniv ℓ hℓ.le with ⟨hU_sub, hU_tight⟩
  have hUS_tight : IsRatioMinimizer p μ lam ∅ Finset.univ (U ∪ (S \ U)) := by
    rw [Finset.union_sdiff_self_eq_union]
    exact hU_tight.elim (fun h0 ↦ by change U = ∅ at h0; simpa [h0] using hS)
      (fun hUm ↦ hUm.union hμ hlam hS)
  have hi_su : i ∈ S \ U := Finset.mem_sdiff.mpr ⟨hiS, (Finset.mem_sdiff.mp (hC_sub_rem hiC)).2⟩
  have hsu_min : IsRatioMinimizer p μ lam U (S₁ \ U) (S \ U) :=
    ((residual_minimizer_iff p hμ hlam huniv hU_sub hU_tight hrem).2.2 (S \ U)).mpr
      ⟨⟨i, hi_su⟩, Finset.sdiff_subset_sdiff (subset_nextBottleneckSet_of_isRatioMinimizer hS)
        le_rfl, hUS_tight⟩
  have hC_eq_su : (S \ U) ∩ C = C := hC_minimal ((S \ U) ∩ C)
    (hsu_min.inter hμ hlam hC_min ⟨i, Finset.mem_inter.mpr ⟨hi_su, hiC⟩⟩) Finset.inter_subset_right
  have hpref_sub_SV : levelPrefixUnion p μ lam (ℓ + 1) ⊆ S ∪ V := fun x hx ↦
    if hxC : x ∈ C then Finset.mem_union_left _
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hC_eq_su ▸ hxC)).1).1
    else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxC⟩)
  by_cases hV_ne : V.Nonempty
  · have hV_eq_bi : V = U ∪ (((levelBlocks p μ lam)[ℓ]).erase C).biUnion id := by
      ext x; simp only [V, U, levelPrefixUnion_succ p μ lam hℓ, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_erase, id_eq]
      exact ⟨fun ⟨h, hxC⟩ ↦ h.elim Or.inl fun ⟨D, hD, hxD⟩ ↦
          Or.inr ⟨D, ⟨fun heq ↦ hxC (heq ▸ hxD), hD⟩, hxD⟩,
        fun h ↦ h.elim
          (fun hxU ↦ ⟨Or.inl hxU, fun hxC ↦ (Finset.mem_sdiff.mp (hC_sub_rem hxC)).2 hxU⟩)
          fun ⟨D, ⟨hDC, hD⟩, hxD⟩ ↦ ⟨Or.inr ⟨D, hD, hxD⟩, Finset.disjoint_left.mp
            (levelBlocks_pairwise_disjoint p hμ hlam hℓ hℓ hD hC (Or.inr hDC)) hxD⟩⟩
    have hV_tight : IsRatioMinimizer p μ lam ∅ Finset.univ V := by
      rw [hV_eq_bi] at hV_ne ⊢
      exact isRatioMinimizer_levelPrefixUnion_union_biUnion hn p hμ hlam hℓ
        (Finset.erase_subset C _) hV_ne
    have hi_sv : i ∈ S \ V := Finset.mem_sdiff.mpr ⟨hiS, fun hiV ↦ (Finset.mem_sdiff.mp hiV).2 hiC⟩
    have hsv_ne : (S \ V).Nonempty := ⟨i, hi_sv⟩
    have hf_V_SV := (clearRatio_eq_minClearRatio_iff_union_tight p hlam huniv (Or.inr hV_tight)
      hsv_ne disjoint_sdiff_self_right).2.mpr (by
        simpa [Finset.union_comm S V, Finset.union_sdiff_self_eq_union] using
          hS.union hμ hlam hV_tight)
    have hSV_inter : S ∩ V = ∅ ∨ IsRatioMinimizer p μ lam ∅ Finset.univ (S ∩ V) :=
      if h : (S ∩ V).Nonempty then Or.inr (hS.inter hμ hlam hV_tight h)
      else Or.inl (Finset.not_nonempty_iff_eq_empty.mp h)
    have hf_inter_SV := (clearRatio_eq_minClearRatio_iff_union_tight p hlam huniv hSV_inter hsv_ne
      (Disjoint.mono_left Finset.inter_subset_right disjoint_sdiff_self_right)).2.mpr
      (by simpa [show (S ∩ V) ∪ (S \ V) = S by ext x; simp] using hS)
    have hmul_zero := (clearRatio_union_priority_eq_iff_mul_eq_zero p hμ hlam
      (Disjoint.mono_left Finset.inter_subset_left disjoint_sdiff_self_right :
        Disjoint (S ∩ V) (V \ S)) hsv_ne).mp
      (by rw [show (S ∩ V) ∪ (V \ S) = V by ext x; simp; tauto, hf_V_SV, hf_inter_SV]) j
    have herase_u : (S ∪ V).erase i = (V \ S) ∪ S.erase i := by
      ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun ⟨hxi, h⟩ ↦ h.elim (fun hxS ↦ Or.inr ⟨hxi, hxS⟩)
          (fun hxV ↦ if hxS : x ∈ S then Or.inr ⟨hxi, hxS⟩ else Or.inl ⟨hxV, hxS⟩),
        fun h ↦ h.elim (fun ⟨hxV, hxS⟩ ↦ ⟨fun hxi ↦ hxS (hxi ▸ hiS), Or.inr hxV⟩)
          (fun ⟨hxi, hxS⟩ ↦ ⟨hxi, Or.inl hxS⟩)⟩
    have hmarg_eq : serverMarginal p μ ((S ∪ V).erase i) j = serverMarginal p μ (S.erase i) j := by
      by_cases hd0 : discountedService p μ (S ∩ V) j = 0
      · have hd0' : μ j * ∏ r ∈ S ∩ V, (1 - (p r).weights j) = 0 := by
          rwa [discountedService_apply] at hd0
        have hzero_sub : ∀ W : Finset (Fin n), S ∩ V ⊆ W → serverMarginal p μ W j = 0 := fun W hW ↦
          by rw [serverMarginal_apply, ← Finset.sdiff_union_of_subset hW,
              Finset.prod_union Finset.sdiff_disjoint, mul_left_comm, hd0', mul_zero]
        have hinter_er : S ∩ V ⊆ S.erase i := fun x hx ↦ Finset.mem_erase.mpr
          ⟨fun hxi ↦ (Finset.mem_sdiff.mp hi_sv).2 (hxi ▸ (Finset.mem_inter.mp hx).2),
            (Finset.mem_inter.mp hx).1⟩
        rw [hzero_sub _ (hinter_er.trans (Finset.erase_subset_erase i Finset.subset_union_left)),
          hzero_sub _ hinter_er]
      · rw [herase_u, serverMarginal_apply, Finset.prod_union
          (Disjoint.mono_right (Finset.erase_subset i S) disjoint_sdiff_self_left)]
        have hp0 : ∀ r ∈ V \ S, (p r).weights j = 0 := fun r hr ↦
          (mul_eq_zero.mp ((mul_eq_zero.mp (hmul_zero r hr i hi_sv)).resolve_right
            hpij.ne')).resolve_left hd0
        rw [Finset.prod_eq_one fun r hr ↦ by simp [hp0 r hr], one_mul, ← serverMarginal_apply]
    exact ⟨S ∪ V, hS.union hμ hlam hV_tight, Finset.subset_union_left, hpref_sub_SV, hmarg_eq,
      (serverMarginal_anti p hμ (Finset.erase_subset_erase i Finset.subset_union_left) j').trans
        (hmarg.trans hmarg_eq.symm.le)⟩
  · exact ⟨S, hS, le_rfl, by simpa [Finset.not_nonempty_iff_eq_empty.mp hV_ne] using hpref_sub_SV,
      rfl, hmarg⟩

/-- Level-partition incentive sparsification (deviation form): if queue `i` belongs to a level-`ℓ`
subset `C ∈ (levelBlocks p μ lam)[ℓ]` and shifting mass `δ > 0` from server `j` to `j' ≠ j` does
not increase `clearRatio · μ lam ∅ S` for some tight subset `S ∋ i`, then there exists a tight
subset `S'` containing `levelPrefixUnion p μ lam (ℓ + 1)` whose `clearRatio` does not increase. -/
theorem exists_tight_superset_nonincreasing_of_deviation (hn : 0 < n) (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ u, 0 ≤ μ u) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k)
    {ℓ : ℕ} (hℓ : ℓ < (levelBlocks p μ lam).length) {C : Finset (Fin n)}
    (hC : C ∈ (levelBlocks p μ lam)[ℓ]) {i : Fin n} (hiC : i ∈ C) {S : Finset (Fin n)}
    (hS : IsRatioMinimizer p μ lam ∅ Finset.univ S) (hiS : i ∈ S)
    {j j' : Fin m} (hjj' : j ≠ j') {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ (p i).weights j)
    (hdev : clearRatio (Function.update p i (shiftSimplex (p i) j j' δ hδ_pos.le hδ)) μ lam ∅ S ≤
      clearRatio p μ lam ∅ S) :
    ∃ S' : Finset (Fin n), IsRatioMinimizer p μ lam ∅ Finset.univ S' ∧ S ⊆ S' ∧
      levelPrefixUnion p μ lam (ℓ + 1) ⊆ S' ∧
      clearRatio (Function.update p i (shiftSimplex (p i) j j' δ hδ_pos.le hδ)) μ lam ∅ S' ≤
        clearRatio p μ lam ∅ S' := by
  obtain ⟨S', hS', hsub, hpref, _, hmarg'⟩ :=
    exists_tight_superset_nonincreasing_of_marginal_le hn p hμ hlam hℓ hC hiC hS hiS
      (hδ_pos.trans_le hδ) ((clearRatio_shift_le_iff p μ hlam hiS hjj' hδ_pos hδ).mp hdev)
  exact ⟨S', hS', hsub, hpref,
    (clearRatio_shift_le_iff p μ hlam (hsub hiS) hjj' hδ_pos hδ).mpr hmarg'⟩

/-- Contrapositive of `exists_tight_superset_nonincreasing_of_deviation`: if shifting mass `δ > 0`
of a level-`ℓ` queue `i` from server `j` to `j' ≠ j` strictly increases `clearRatio · μ lam ∅ S'`
for every tight subset `S'` containing `levelPrefixUnion p μ lam (ℓ + 1)`, then it strictly
increases `clearRatio · μ lam ∅ S` for every tight subset `S` containing `i`. -/
theorem forall_tight_strict_increase_of_level_supersets (hn : 0 < n) (p : StrategyProfile n m)
    {μ : Fin m → ℝ} (hμ : ∀ u, 0 ≤ μ u) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k)
    {ℓ : ℕ} (hℓ : ℓ < (levelBlocks p μ lam).length) {C : Finset (Fin n)}
    (hC : C ∈ (levelBlocks p μ lam)[ℓ]) {i : Fin n} (hiC : i ∈ C)
    {j j' : Fin m} (hjj' : j ≠ j') {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ (p i).weights j)
    (hinc : ∀ S' : Finset (Fin n), IsRatioMinimizer p μ lam ∅ Finset.univ S' →
      levelPrefixUnion p μ lam (ℓ + 1) ⊆ S' → clearRatio p μ lam ∅ S' <
        clearRatio (Function.update p i (shiftSimplex (p i) j j' δ hδ_pos.le hδ)) μ lam ∅ S') :
    ∀ S : Finset (Fin n), IsRatioMinimizer p μ lam ∅ Finset.univ S → i ∈ S →
      clearRatio p μ lam ∅ S <
        clearRatio (Function.update p i (shiftSimplex (p i) j j' δ hδ_pos.le hδ)) μ lam ∅ S := by
  intro S hS hiS; by_contra hnot
  obtain ⟨S', hS', _, hpref, hle⟩ :=
    exists_tight_superset_nonincreasing_of_deviation hn p hμ hlam hℓ hC hiC hS hiS
      hjj' hδ_pos hδ (not_lt.mp hnot)
  linarith [hinc S' hS' hpref]

end GeneralSystem

/-! ### Four-queue, three-server Nash equilibrium (Figure 1) -/

/-- Server success rates `(1, 1, 1)` for the four-queue, three-server instance of Figure 1
(`0` = left outer server, `1` = inner server, `2` = right outer server). -/
noncomputable def fig1Service : Fin 3 → ℝ := ![1, 1, 1]

theorem fig1Service_def : fig1Service = ![1, 1, 1] := by rfl
@[simp] theorem fig1Service_zero : fig1Service 0 = 1 := by rfl
@[simp] theorem fig1Service_one : fig1Service 1 = 1 := by rfl
@[simp] theorem fig1Service_two : fig1Service 2 = 1 := by rfl

/-- Queue arrival rates `(37 / 50, 37 / 50, 37 / 50, 37 / 50)` (`0.74` for each queue;
`0, 3` = outer queues, `1, 2` = inner queues). -/
noncomputable def fig1Arrival : Fin 4 → ℝ := ![37 / 50, 37 / 50, 37 / 50, 37 / 50]

theorem fig1Arrival_def : fig1Arrival = ![37 / 50, 37 / 50, 37 / 50, 37 / 50] := by rfl
@[simp] theorem fig1Arrival_zero : fig1Arrival 0 = 37 / 50 := by rfl
@[simp] theorem fig1Arrival_one : fig1Arrival 1 = 37 / 50 := by rfl
@[simp] theorem fig1Arrival_two : fig1Arrival 2 = 37 / 50 := by rfl
@[simp] theorem fig1Arrival_three : fig1Arrival 3 = 37 / 50 := by rfl

private lemma fig1_sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma fig1_sqrt3_gt : (173 / 100 : ℝ) < Real.sqrt 3 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

private lemma fig1_sqrt3_lt : Real.sqrt 3 < 174 / 100 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma fig1_mix_nonneg : 0 ≤ 2 - Real.sqrt 3 := by linarith [fig1_sqrt3_lt]

private lemma fig1_one_sub_mix_nonneg : 0 ≤ Real.sqrt 3 - 1 := by linarith [fig1_sqrt3_gt]

private noncomputable def fig1MkSimplex (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : Convexity.StdSimplex ℝ (Fin 3) :=
  simplexOfCoord ![a, b, c] (mem_simplexCoordSet_iff.mpr
    ⟨fun j ↦ by fin_cases j <;> simp [ha, hb, hc],
      by rw [Fin.sum_univ_three]; simpa [add_assoc] using hsum⟩)

/-- Exact equilibrium strategy profile for Figure 1: outer queues `0, 3` send exclusively to outer
servers `0, 2`, while inner queues `1, 2` mix with weight `2 - √3` (`≈ 0.27`) on their adjacent
outer server and `√3 - 1` (`≈ 0.73`) on the shared inner server `1`. -/
noncomputable def fig1Profile : StrategyProfile 4 3
  | ⟨0, _⟩ => fig1MkSimplex 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | ⟨1, _⟩ => fig1MkSimplex (2 - Real.sqrt 3) (Real.sqrt 3 - 1) 0
      fig1_mix_nonneg fig1_one_sub_mix_nonneg (by norm_num) (by ring)
  | ⟨2, _⟩ => fig1MkSimplex 0 (Real.sqrt 3 - 1) (2 - Real.sqrt 3)
      (by norm_num) fig1_one_sub_mix_nonneg fig1_mix_nonneg (by ring)
  | ⟨3, _⟩ => fig1MkSimplex 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

@[simp] theorem fig1Profile_weights_zero (j : Fin 3) :
    (fig1Profile 0).weights j = ![1, 0, 0] j := by simp [fig1Profile, fig1MkSimplex]
@[simp] theorem fig1Profile_weights_one (j : Fin 3) :
    (fig1Profile 1).weights j = ![2 - Real.sqrt 3, Real.sqrt 3 - 1, 0] j := by
  simp [fig1Profile, fig1MkSimplex]
@[simp] theorem fig1Profile_weights_two (j : Fin 3) :
    (fig1Profile 2).weights j = ![0, Real.sqrt 3 - 1, 2 - Real.sqrt 3] j := by
  simp [fig1Profile, fig1MkSimplex]
@[simp] theorem fig1Profile_weights_three (j : Fin 3) :
    (fig1Profile 3).weights j = ![0, 0, 1] j := by simp [fig1Profile, fig1MkSimplex]

/-- `(fig1Service, fig1Arrival)` satisfies `IsValidSystemParams`. -/
theorem isValidSystemParams_fig1 : IsValidSystemParams fig1Service fig1Arrival := by
  rw [isValidSystemParams_iff]
  refine ⟨fun i ↦ by fin_cases i <;> simp <;> norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [fig1Arrival_def] at hij ⊢,
    fun j ↦ by fin_cases j <;> simp,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [fig1Service_def] at hij ⊢⟩

/-- `(fig1Service, fig1Arrival)` is strictly centrally feasible (`0.74 k < k` for `k = 1, 2, 3`
and `2.96 < 3` for `k = 4`). -/
theorem isCentrallyFeasible_fig1 : IsCentrallyFeasible fig1Service fig1Arrival := by
  rw [isCentrallyFeasible_iff]; intro k hk1 hk4
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl <;>
    · rw [arrivalPrefixSum_apply, serverPrefixSum_apply, Finset.sum_filter, Finset.sum_filter,
        Fin.sum_univ_four, Fin.sum_univ_three]
      simp [fig1Arrival_def, fig1Service_def]; norm_num

private lemma sum_fin4_ite (f : Fin 4 → ℝ) (S : Finset (Fin 4)) :
    ∑ i ∈ S, f i = (if (0 : Fin 4) ∈ S then f 0 else 0) + (if (1 : Fin 4) ∈ S then f 1 else 0) +
      (if (2 : Fin 4) ∈ S then f 2 else 0) + (if (3 : Fin 4) ∈ S then f 3 else 0) := by
  rw [show ∑ i ∈ S, f i = ∑ i : Fin 4, if i ∈ S then f i else 0 by simp [Finset.sum_ite_mem],
    Fin.sum_univ_four, add_assoc, add_assoc]

private lemma prod_fin4_ite (f : Fin 4 → ℝ) (S : Finset (Fin 4)) :
    ∏ i ∈ S, f i = (if (0 : Fin 4) ∈ S then f 0 else 1) * (if (1 : Fin 4) ∈ S then f 1 else 1) *
      (if (2 : Fin 4) ∈ S then f 2 else 1) * (if (3 : Fin 4) ∈ S then f 3 else 1) := by
  rw [show ∏ i ∈ S, f i = ∏ i : Fin 4, if i ∈ S then f i else 1 by simp [Finset.prod_ite_mem],
    Fin.prod_univ_four, mul_assoc, mul_assoc]

private lemma mem_fig1_tight_iff :
    ∀ S : Finset (Fin 4), S ∈ ({({1, 2} : Finset (Fin 4)), {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}} :
        Finset (Finset (Fin 4))) ↔ (1 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S := by decide

private lemma clearRatio_fig1_cases (S : Finset (Fin 4)) (hS : S.Nonempty) :
    (Real.sqrt 3 - 1) / (37 / 50) ≤ clearRatio fig1Profile fig1Service fig1Arrival ∅ S ∧
      (clearRatio fig1Profile fig1Service fig1Arrival ∅ S = (Real.sqrt 3 - 1) / (37 / 50) ↔
        S ∈ ({({1, 2} : Finset (Fin 4)), {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}} :
          Finset (Finset (Fin 4)))) := by
  rw [mem_fig1_tight_iff]
  have hsq := fig1_sqrt3_sq; have hgt := fig1_sqrt3_gt; have hlt := fig1_sqrt3_lt
  by_cases h12 : (1 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S
  · rcases h12 with ⟨h1, h2⟩
    have heq : clearRatio fig1Profile fig1Service fig1Arrival ∅ S =
        (Real.sqrt 3 - 1) / (37 / 50) := by
      rw [clearRatio_apply, expectedCleared_apply, arrivalSum_apply, sum_fin4_ite]
      simp only [Finset.prod_empty, mul_one, prod_fin4_ite, Fin.sum_univ_three]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
        · simp only [h0, h1, h2, h3, ↓reduceIte, fig1Service_zero, fig1Service_one,
            fig1Service_two, fig1Arrival_zero, fig1Arrival_one, fig1Arrival_two,
            fig1Arrival_three, fig1Profile_weights_zero, fig1Profile_weights_one,
            fig1Profile_weights_two, fig1Profile_weights_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
          rw [div_eq_div_iff (by norm_num) (by norm_num)]
          ring_nf; rw [hsq]; ring
    exact ⟨heq.ge, ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ heq⟩⟩
  · have hlt_cr : (Real.sqrt 3 - 1) / (37 / 50) <
        clearRatio fig1Profile fig1Service fig1Arrival ∅ S := by
      rw [clearRatio_apply, expectedCleared_apply, arrivalSum_apply, sum_fin4_ite]
      simp only [Finset.prod_empty, mul_one, prod_fin4_ite, Fin.sum_univ_three]
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
        by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S
      all_goals first
        | (exfalso; exact h12 ⟨h1, h2⟩)
        | (exfalso; rcases hS with ⟨x, hx⟩; fin_cases x <;> simp [h0, h1, h2, h3] at hx; done)
        | (simp only [h0, h1, h2, h3, ↓reduceIte, fig1Service_zero, fig1Service_one,
            fig1Service_two, fig1Arrival_zero, fig1Arrival_one, fig1Arrival_two,
            fig1Arrival_three, fig1Profile_weights_zero, fig1Profile_weights_one,
            fig1Profile_weights_two, fig1Profile_weights_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val];
           rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith)
    exact ⟨hlt_cr.le, ⟨fun heq ↦ absurd heq hlt_cr.ne', fun h ↦ absurd h h12⟩⟩

/-- The minimum clearance ratio of `fig1Profile` over `Finset.univ` is `(√3 - 1) / (37 / 50)`
(`< 1`). -/
theorem minClearRatio_fig1 :
    minClearRatio fig1Profile fig1Service fig1Arrival ∅ Finset.univ Finset.univ_nonempty =
      (Real.sqrt 3 - 1) / (37 / 50) := by
  refine le_antisymm ?_ ((le_minClearRatio_iff _ _ _ ∅ Finset.univ Finset.univ_nonempty).mpr
    fun S hS _ ↦ (clearRatio_fig1_cases S hS).1)
  have h12 : ({1, 2} : Finset (Fin 4)).Nonempty := ⟨1, by decide⟩
  exact ((clearRatio_fig1_cases {1, 2} h12).2.mpr (by decide)) ▸
    minClearRatio_le _ _ _ ∅ Finset.univ Finset.univ_nonempty h12 (Finset.subset_univ _)

/-- The minimum clearance ratio of `fig1Profile` is strictly less than `1`. -/
theorem minClearRatio_fig1_lt_one :
    minClearRatio fig1Profile fig1Service fig1Arrival ∅ Finset.univ Finset.univ_nonempty < 1 := by
  rw [minClearRatio_fig1]
  linarith [fig1_sqrt3_lt]

/-- Exact characterization of the tight subsets of `fig1Profile`: `{1, 2}`, `{0, 1, 2}`,
`{1, 2, 3}`, and `{0, 1, 2, 3}`. -/
theorem minimizerFamily_fig1 (S : Finset (Fin 4)) :
    S ∈ minimizerFamily fig1Profile fig1Service fig1Arrival ∅ Finset.univ ↔
      S ∈ ({({1, 2} : Finset (Fin 4)), {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}} :
        Finset (Finset (Fin 4))) := by
  rw [mem_minimizerFamily, isRatioMinimizer_iff_eq_minClearRatio Finset.univ_nonempty,
    minClearRatio_fig1]
  by_cases hS : S.Nonempty
  · simp only [hS, Finset.subset_univ, true_and]; exact (clearRatio_fig1_cases S hS).2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, mem_fig1_tight_iff]; simp

/-- The maximal tight bottleneck set of `fig1Profile` is all four queues `Finset.univ`. -/
theorem nextBottleneckSet_fig1 :
    nextBottleneckSet fig1Profile fig1Service fig1Arrival ∅ Finset.univ = Finset.univ :=
  Finset.Subset.antisymm (Finset.subset_univ _) (subset_nextBottleneckSet_of_isRatioMinimizer
    (mem_minimizerFamily.mp ((minimizerFamily_fig1 Finset.univ).mpr (by decide))))

/-- Level-block decomposition of `fig1Profile` (matching Footnote 4 of the source): level `0`
contains the inner pair `{{1, 2}}`, and level `1` contains the two outer singletons `{{0}, {3}}`. -/
theorem levelBlocks_fig1 :
    levelBlocks fig1Profile fig1Service fig1Arrival = [{{1, 2}}, {{0}, {3}}] := by
  have hrem0 : ((Finset.univ : Finset (Fin 4)) \ ∅).Nonempty := by decide
  rw [levelBlocks, nextBottleneckSet_fig1, levelBlocksAux_of_nonempty _ _ _ _ _ hrem0]
  have hB0 : minimalMinimizers fig1Profile fig1Service fig1Arrival ∅ (Finset.univ \ ∅) =
      {{1, 2}} := by
    ext C; simp only [Finset.sdiff_empty, mem_minimalMinimizers, ← mem_minimizerFamily,
      minimizerFamily_fig1]; revert C; decide
  rw [hB0, show (∅ : Finset (Fin 4)) ∪ ({{1, 2}} : Finset (Finset (Fin 4))).biUnion id = {1, 2}
    by decide]
  have hrem1 : ((Finset.univ : Finset (Fin 4)) \ {1, 2}).Nonempty := by decide
  rw [levelBlocksAux_of_nonempty _ _ _ _ _ hrem1]
  have hres := residual_minimizer_iff fig1Profile isValidSystemParams_fig1.μ_nonneg
    isValidSystemParams_fig1.lam_pos Finset.univ_nonempty
    (by simp [nextBottleneckSet_fig1] : ({1, 2} : Finset (Fin 4)) ⊆ _)
    (Or.inr (mem_minimizerFamily.mp ((minimizerFamily_fig1 {1, 2}).mpr (by decide))))
    (by simpa [nextBottleneckSet_fig1] using hrem1)
  have hiff : ∀ T : Finset (Fin 4),
      IsRatioMinimizer fig1Profile fig1Service fig1Arrival {1, 2} (Finset.univ \ {1, 2}) T ↔
        T.Nonempty ∧ T ⊆ Finset.univ \ {1, 2} ∧ ({1, 2} ∪ T) ∈
          ({({1, 2} : Finset (Fin 4)), {0, 1, 2}, {1, 2, 3}, {0, 1, 2, 3}} :
            Finset (Finset (Fin 4))) := fun T ↦ by
    simpa only [nextBottleneckSet_fig1, ← mem_minimizerFamily, minimizerFamily_fig1] using
      hres.2.2 T
  have hB1 : minimalMinimizers fig1Profile fig1Service fig1Arrival {1, 2}
      (Finset.univ \ {1, 2}) = {{0}, {3}} := by
    ext C; simp only [mem_minimalMinimizers, hiff]; revert C; decide
  rw [hB1, show ({1, 2} : Finset (Fin 4)) ∪ ({{0}, {3}} : Finset (Finset (Fin 4))).biUnion id =
    Finset.univ by decide, levelBlocksAux_empty _ _ _ _ _ (by simp)]

/-- Under `fig1Profile`, every queue ages at rate `1 - (√3 - 1) / (37 / 50)`. -/
theorem patientRate_fig1 (i : Fin 4) :
    patientRate fig1Profile fig1Service fig1Arrival i = 1 - (Real.sqrt 3 - 1) / (37 / 50) := by
  have hlt1 : (Real.sqrt 3 - 1) / (37 / 50) < 1 := by linarith [fig1_sqrt3_lt]
  have hf_univ : clearRatio fig1Profile fig1Service fig1Arrival ∅ Finset.univ =
      (Real.sqrt 3 - 1) / (37 / 50) := by
    have h := clearRatio_nextBottleneckSet_eq_minClearRatio fig1Profile
      isValidSystemParams_fig1.μ_nonneg isValidSystemParams_fig1.lam_pos ∅ Finset.univ_nonempty
    rwa [nextBottleneckSet_fig1, minClearRatio_fig1] at h
  have hnot_ge : ¬ ∀ T : Finset (Fin 4), T.Nonempty → T ⊆ Finset.univ →
      1 ≤ clearRatio fig1Profile fig1Service fig1Arrival ∅ T :=
    fun hge ↦ by linarith [hge Finset.univ Finset.univ_nonempty le_rfl]
  rw [patientRate_apply, algRate_of_not_forall_one_le _ _ _ ∅ Finset.univ_nonempty hnot_ge,
    nextBottleneckSet_fig1, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i) h), hf_univ,
    max_eq_right (sub_nonneg.mpr hlt1.le)]

/-- Under `fig1Profile`, every queue has strictly positive aging rate `1 - (√3 - 1) / (37 / 50)`. -/
theorem patientRate_fig1_pos (i : Fin 4) :
    0 < patientRate fig1Profile fig1Service fig1Arrival i := by
  rw [patientRate_fig1 i]
  have hlt := fig1_sqrt3_lt
  linarith

private lemma fig1_nash_aux {i : Fin 4} {q : Convexity.StdSimplex ℝ (Fin 3)}
    {W : Finset (Fin 4)} (hiW : i ∈ W)
    (hW_le : clearRatio (Function.update fig1Profile i q) fig1Service fig1Arrival ∅ W ≤
      (Real.sqrt 3 - 1) / (37 / 50)) :
    1 - (Real.sqrt 3 - 1) / (37 / 50) ≤
      patientRate (Function.update fig1Profile i q) fig1Service fig1Arrival i := by
  set p' := Function.update fig1Profile i q
  have hW_ne : W.Nonempty := ⟨i, hiW⟩
  have hm_le := (minClearRatio_le p' _ _ ∅ Finset.univ Finset.univ_nonempty hW_ne
    (Finset.subset_univ W)).trans hW_le
  have hi_nb : i ∈ nextBottleneckSet p' fig1Service fig1Arrival ∅ Finset.univ := by
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
    · exact subset_nextBottleneckSet_of_isRatioMinimizer
        ((isRatioMinimizer_iff_eq_minClearRatio Finset.univ_nonempty).mpr
          ⟨hW_ne, Finset.subset_univ W, le_antisymm (hm_eq.symm ▸ hW_le)
            (minClearRatio_le p' _ _ ∅ Finset.univ Finset.univ_nonempty hW_ne
              (Finset.subset_univ W))⟩) hiW
    · obtain ⟨S, hS_mem⟩ :=
        minimizerFamily_nonempty p' fig1Service fig1Arrival ∅ Finset.univ_nonempty
      have hS_min := mem_minimizerFamily.mp hS_mem
      refine subset_nextBottleneckSet_of_isRatioMinimizer hS_min (by
        by_contra hiS
        rcases (isRatioMinimizer_iff_eq_minClearRatio Finset.univ_nonempty).mp hS_min with
          ⟨hSne, _, hSeq⟩
        have hcr_eq : clearRatio p' fig1Service fig1Arrival ∅ S =
            clearRatio fig1Profile fig1Service fig1Arrival ∅ S := by
          rw [clearRatio_apply, clearRatio_apply, expectedCleared_apply, expectedCleared_apply]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Finset.prod_empty, mul_one]; congr 2
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hri : r ≠ i := fun h ↦ hiS (h ▸ hr)
          dsimp only [p']; rw [Function.update_of_ne hri]
        linarith [(clearRatio_fig1_cases S hSne).1, hSeq.symm.trans hcr_eq])
  have hf_nb : clearRatio p' fig1Service fig1Arrival ∅
      (nextBottleneckSet p' fig1Service fig1Arrival ∅ Finset.univ) ≤
      (Real.sqrt 3 - 1) / (37 / 50) := by
    rwa [clearRatio_nextBottleneckSet_eq_minClearRatio p' isValidSystemParams_fig1.μ_nonneg
      isValidSystemParams_fig1.lam_pos ∅ Finset.univ_nonempty]
  have hlt1 : (Real.sqrt 3 - 1) / (37 / 50) < 1 := by linarith [fig1_sqrt3_lt]
  have hnot_ge : ¬ ∀ T : Finset (Fin 4), T.Nonempty → T ⊆ Finset.univ →
      1 ≤ clearRatio p' fig1Service fig1Arrival ∅ T :=
    fun hge ↦ by linarith [hge W hW_ne (Finset.subset_univ W)]
  rw [patientRate_apply, algRate_of_not_forall_one_le _ _ _ ∅ Finset.univ_nonempty hnot_ge,
    ite_eq_left_iff.mpr (fun h ↦ absurd hi_nb h)]
  exact (by linarith : 1 - (Real.sqrt 3 - 1) / (37 / 50) ≤
    1 - clearRatio p' fig1Service fig1Arrival ∅ _).trans (le_max_right 0 _)

/-- `fig1Profile` is a pure Nash equilibrium of the patient queuing game. -/
theorem isPatientRateNash_fig1 : IsPatientRateNash fig1Service fig1Arrival fig1Profile := by
  rw [isPatientRateNash_iff]; intro i q; rw [patientRate_fig1 i]
  have hsum : q.weights 0 + q.weights 1 + q.weights 2 = 1 := by
    have h := q.total_of_fintype; rwa [Fin.sum_univ_three] at h
  have hq0_nn := q.weights_nonneg 0
  have hq1_nn := q.weights_nonneg 1
  have hq2_nn := q.weights_nonneg 2
  have hsq := fig1_sqrt3_sq; have hgt := fig1_sqrt3_gt; have hlt := fig1_sqrt3_lt
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl | rfl
  · have h0 : Function.update fig1Profile 0 q 0 = q := by simp
    have h1 : Function.update fig1Profile 0 q 1 = fig1Profile 1 := by
      rw [Function.update_of_ne (by decide)]
    have h2 : Function.update fig1Profile 0 q 2 = fig1Profile 2 := by
      rw [Function.update_of_ne (by decide)]
    have h3 : Function.update fig1Profile 0 q 3 = fig1Profile 3 := by
      rw [Function.update_of_ne (by decide)]
    refine fig1_nash_aux (W := Finset.univ) (Finset.mem_univ 0) ?_
    rw [clearRatio_apply, expectedCleared_apply, arrivalSum_apply, sum_fin4_ite]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_empty, mul_one, prod_fin4_ite,
      Fin.sum_univ_three, h0, h1, h2, h3, fig1Service_zero, fig1Service_one, fig1Service_two,
      fig1Arrival_zero, fig1Arrival_one, fig1Arrival_two, fig1Arrival_three,
      fig1Profile_weights_one, fig1Profile_weights_two, fig1Profile_weights_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have hq0 : q.weights 0 = 1 - q.weights 1 - q.weights 2 := by linarith
    have hpos1 : 0 ≤ q.weights 2 * (Real.sqrt 3 - 1) := mul_nonneg hq2_nn (by linarith)
    have hpos2 : 0 ≤ q.weights 1 * (5 * Real.sqrt 3 - 8) := mul_nonneg hq1_nn (by linarith)
    rw [hq0]; ring_nf at hpos1 hpos2 ⊢; rw [hsq]; linarith
  · have h0 : Function.update fig1Profile 1 q 0 = fig1Profile 0 := by
      rw [Function.update_of_ne (by decide)]
    have h1 : Function.update fig1Profile 1 q 1 = q := by simp
    have h2 : Function.update fig1Profile 1 q 2 = fig1Profile 2 := by
      rw [Function.update_of_ne (by decide)]
    have h3 : Function.update fig1Profile 1 q 3 = fig1Profile 3 := by
      rw [Function.update_of_ne (by decide)]
    rcases le_total (q.weights 1) (Real.sqrt 3 - 1) with hq1 | hq1
    · refine fig1_nash_aux (W := Finset.univ) (Finset.mem_univ 1) ?_
      rw [clearRatio_apply, expectedCleared_apply, arrivalSum_apply, sum_fin4_ite]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_empty, mul_one, prod_fin4_ite,
        Fin.sum_univ_three, h0, h1, h2, h3, fig1Service_zero, fig1Service_one, fig1Service_two,
        fig1Arrival_zero, fig1Arrival_one, fig1Arrival_two, fig1Arrival_three,
        fig1Profile_weights_zero, fig1Profile_weights_two, fig1Profile_weights_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      have hpos : 0 ≤ (Real.sqrt 3 - 1 - q.weights 1) * (2 - Real.sqrt 3) :=
        mul_nonneg (by linarith) (by linarith)
      ring_nf at hpos ⊢; linarith
    · refine fig1_nash_aux (W := {1, 2}) (by decide) ?_
      rw [clearRatio_apply, expectedCleared_apply, arrivalSum_apply, sum_fin4_ite]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.prod_empty, mul_one, prod_fin4_ite,
        Fin.sum_univ_three, h1, h2, fig1Service_zero, fig1Service_one, fig1Service_two,
        fig1Arrival_one, fig1Arrival_two, fig1Profile_weights_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      have hq0 : q.weights 0 = 1 - q.weights 1 - q.weights 2 := by linarith
      have hpos1 : 0 ≤ (q.weights 1 - (Real.sqrt 3 - 1)) * (Real.sqrt 3 - 1) :=
        mul_nonneg (by linarith) (by linarith)
      have hpos2 : 0 ≤ q.weights 2 * (2 - Real.sqrt 3) := mul_nonneg hq2_nn (by linarith)
      rw [hq0]; ring_nf at hpos1 hpos2 ⊢; rw [hsq] at hpos1; linarith
  · have h0 : Function.update fig1Profile 2 q 0 = fig1Profile 0 := by
      rw [Function.update_of_ne (by decide)]
    have h1 : Function.update fig1Profile 2 q 1 = fig1Profile 1 := by
      rw [Function.update_of_ne (by decide)]
    have h2 : Function.update fig1Profile 2 q 2 = q := by simp
    have h3 : Function.update fig1Profile 2 q 3 = fig1Profile 3 := by
      rw [Function.update_of_ne (by decide)]
    rcases le_total (q.weights 1) (Real.sqrt 3 - 1) with hq1 | hq1
    · refine fig1_nash_aux (W := Finset.univ) (Finset.mem_univ 2) ?_
      rw [clearRatio_apply, expectedCleared_apply, arrivalSum_apply, sum_fin4_ite]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_empty, mul_one, prod_fin4_ite,
        Fin.sum_univ_three, h0, h1, h2, h3, fig1Service_zero, fig1Service_one, fig1Service_two,
        fig1Arrival_zero, fig1Arrival_one, fig1Arrival_two, fig1Arrival_three,
        fig1Profile_weights_zero, fig1Profile_weights_one, fig1Profile_weights_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      have hpos : 0 ≤ (Real.sqrt 3 - 1 - q.weights 1) * (2 - Real.sqrt 3) :=
        mul_nonneg (by linarith) (by linarith)
      ring_nf at hpos ⊢; linarith
    · refine fig1_nash_aux (W := {1, 2}) (by decide) ?_
      rw [clearRatio_apply, expectedCleared_apply, arrivalSum_apply, sum_fin4_ite]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.prod_empty, mul_one, prod_fin4_ite,
        Fin.sum_univ_three, h1, h2, fig1Service_zero, fig1Service_one, fig1Service_two,
        fig1Arrival_one, fig1Arrival_two, fig1Profile_weights_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      have hq2 : q.weights 2 = 1 - q.weights 0 - q.weights 1 := by linarith
      have hpos1 : 0 ≤ (q.weights 1 - (Real.sqrt 3 - 1)) * (Real.sqrt 3 - 1) :=
        mul_nonneg (by linarith) (by linarith)
      have hpos2 : 0 ≤ q.weights 0 * (2 - Real.sqrt 3) := mul_nonneg hq0_nn (by linarith)
      rw [hq2]; ring_nf at hpos1 hpos2 ⊢; rw [hsq] at hpos1; linarith
  · have h0 : Function.update fig1Profile 3 q 0 = fig1Profile 0 := by
      rw [Function.update_of_ne (by decide)]
    have h1 : Function.update fig1Profile 3 q 1 = fig1Profile 1 := by
      rw [Function.update_of_ne (by decide)]
    have h2 : Function.update fig1Profile 3 q 2 = fig1Profile 2 := by
      rw [Function.update_of_ne (by decide)]
    have h3 : Function.update fig1Profile 3 q 3 = q := by simp
    refine fig1_nash_aux (W := Finset.univ) (Finset.mem_univ 3) ?_
    rw [clearRatio_apply, expectedCleared_apply, arrivalSum_apply, sum_fin4_ite]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_empty, mul_one, prod_fin4_ite,
      Fin.sum_univ_three, h0, h1, h2, h3, fig1Service_zero, fig1Service_one, fig1Service_two,
      fig1Arrival_zero, fig1Arrival_one, fig1Arrival_two, fig1Arrival_three,
      fig1Profile_weights_zero, fig1Profile_weights_one, fig1Profile_weights_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have hq2 : q.weights 2 = 1 - q.weights 0 - q.weights 1 := by linarith
    have hpos1 : 0 ≤ q.weights 0 * (Real.sqrt 3 - 1) := mul_nonneg hq0_nn (by linarith)
    have hpos2 : 0 ≤ q.weights 1 * (5 * Real.sqrt 3 - 8) := mul_nonneg hq1_nn (by linarith)
    rw [hq2]; ring_nf at hpos1 hpos2 ⊢; rw [hsq]; linarith

/-- Divergent tight-set constraints on inner queue `1` (outer-to-inner shift, Figure 1 caption):
shifting mass `δ ∈ (0, 2 - √3]` from outer server `0` to inner server `1` strictly decreases
`clearRatio` on `{1, 2}` (raising the aging rate of the smallest tight set) while strictly
increasing `clearRatio` on `{0, 1, 2, 3}`. -/
theorem fig1_shift_outer_to_inner {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ : δ ≤ (fig1Profile 1).weights 0) :
    clearRatio (Function.update fig1Profile 1
        (shiftSimplex (fig1Profile 1) 0 1 δ hδ_pos.le hδ)) fig1Service fig1Arrival ∅ {1, 2} <
      clearRatio fig1Profile fig1Service fig1Arrival ∅ {1, 2} ∧
    clearRatio fig1Profile fig1Service fig1Arrival ∅ {0, 1, 2, 3} <
      clearRatio (Function.update fig1Profile 1
        (shiftSimplex (fig1Profile 1) 0 1 δ hδ_pos.le hδ))
        fig1Service fig1Arrival ∅ {0, 1, 2, 3} := by
  have hgt := fig1_sqrt3_gt; have hlt := fig1_sqrt3_lt
  rw [clearRatio_shift_lt_self_iff _ _ isValidSystemParams_fig1.lam_pos
      (by decide : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4))) (by decide : (0 : Fin 3) ≠ 1)
      hδ_pos hδ,
    clearRatio_shift_lt_iff _ _ isValidSystemParams_fig1.lam_pos
      (by decide : (1 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4))) (by decide : (0 : Fin 3) ≠ 1)
      hδ_pos hδ,
    show ({1, 2} : Finset (Fin 4)).erase 1 = {2} by decide,
    show ({0, 1, 2, 3} : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide]
  simp; constructor <;> linarith

/-- Divergent tight-set constraints on inner queue `1` (inner-to-outer shift, Figure 1 caption):
shifting mass `δ ∈ (0, √3 - 1]` from inner server `1` to either outer server `j' ∈ {0, 2}`
strictly decreases `clearRatio` on `{0, 1, 2, 3}` (raising the aging rate of all four queues) while
strictly increasing `clearRatio` on `{1, 2}`. -/
theorem fig1_shift_inner_to_outer {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ : δ ≤ (fig1Profile 1).weights 1) :
    (∀ j' : Fin 3, (j' = 0 ∨ j' = 2) →
      clearRatio (Function.update fig1Profile 1
          (shiftSimplex (fig1Profile 1) 1 j' δ hδ_pos.le hδ))
          fig1Service fig1Arrival ∅ {0, 1, 2, 3} <
        clearRatio fig1Profile fig1Service fig1Arrival ∅ {0, 1, 2, 3}) ∧
    (∀ j' : Fin 3, (j' = 0 ∨ j' = 2) →
      clearRatio fig1Profile fig1Service fig1Arrival ∅ {1, 2} <
        clearRatio (Function.update fig1Profile 1
          (shiftSimplex (fig1Profile 1) 1 j' δ hδ_pos.le hδ))
          fig1Service fig1Arrival ∅ {1, 2}) := by
  have hgt := fig1_sqrt3_gt; have hlt := fig1_sqrt3_lt
  refine ⟨fun j' hj' ↦ ?_, fun j' hj' ↦ ?_⟩
  · rcases hj' with rfl | rfl <;>
      · rw [clearRatio_shift_lt_self_iff _ _ isValidSystemParams_fig1.lam_pos
            (by decide : (1 : Fin 4) ∈ ({0, 1, 2, 3} : Finset (Fin 4))) (by decide) hδ_pos hδ,
          show ({0, 1, 2, 3} : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide]
        simp; linarith
  · rcases hj' with rfl | rfl <;>
      · rw [clearRatio_shift_lt_iff _ _ isValidSystemParams_fig1.lam_pos
            (by decide : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4))) (by decide) hδ_pos hδ,
          show ({1, 2} : Finset (Fin 4)).erase 1 = {2} by decide]
        simp; linarith

end Papers.arxiv_2011_10205
