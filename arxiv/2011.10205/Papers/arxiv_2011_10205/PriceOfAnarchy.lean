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

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2011_10205.LevelPartition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Price of Anarchy Bounds and Tightness for Patient Queuing Systems

Formalizes the equilibrium deformation lower bound (Theorem 5.1), sharp bicriteria stability
(Corollary 5.2), and exact global Price of Anarchy `e / (e - 1)` via symmetric uniform
mixed-strategy Nash witnesses under standard Lean axioms.

## Main declarations

* `exists_tight_nonincreasing_of_isPatientRateNash`,
  `exists_tight_level_superset_marginal_le_of_isPatientRateNash`: tight-set Nash implication and
  level-partition sparsified marginal criterion.
* `kSymmetricRatio`, `kSymmetricSet`, `kSymmetricMax`, `ebound1RHS`: symmetric target ratio,
  feasible load simplex, and lower-bound objective.
* `exists_deformed_profile_of_isPatientRateNash`, `clearRatio_nextBottleneckSet_ge_ebound1RHS`:
  backward-level deformation theorem and Theorem 5.1.
* `one_le_clearRatio_of_isPatientRateNash_of_e_majorizes_le`,
  `patientRate_eq_zero_of_isPatientRateNash_of_e_majorizes`, `instancePoA_le_exp_div`:
  Corollary 5.2.
* `uniformSimplex`, `uniformProfile`, `isPatientRateNash_uniformProfile`, `patientQueuingPoA_eq`:
  symmetric uniform Nash witness and exact global PoA `Real.exp 1 / (Real.exp 1 - 1)`.

## Source correspondence (`arXiv:2011.10205v1`)

* Section 5: `uniformSimplex`, `uniformProfile`, `clearRatio_update_uniformProfile_eq`,
  `isPatientRateNash_uniformProfile`, `patientQueuingPoA_eq`.
* Theorem 5.1: `kSymmetricRatio`, `kSymmetricSet`, `kSymmetricMax`, `ebound1RHS`,
  `exists_tight_nonincreasing_of_isPatientRateNash`, `exists_deformed_profile_of_isPatientRateNash`,
  `clearRatio_nextBottleneckSet_ge_ebound1RHS`.
* Corollary 5.2: `one_le_clearRatio_of_isPatientRateNash_of_e_majorizes_le`,
  `patientRate_eq_zero_of_isPatientRateNash_of_e_majorizes`, `instancePoA_le_exp_div`,
  `patientQueuingPoA_eq`.

## Source notes: None.
-/

public section

namespace Papers.arxiv_2011_10205

open Filter
open scoped Topology

/-! ### Nash implication on tight subsets and level-partition sparsification -/

private lemma prod_one_sub_update_notMem {n m : ℕ} (p : StrategyProfile n m) (i : Fin n)
    (q : Convexity.StdSimplex ℝ (Fin m)) {A : Finset (Fin n)} (hiA : i ∉ A) (j : Fin m) :
    ∏ k ∈ A, (1 - (Function.update p i q k).weights j) = ∏ k ∈ A, (1 - (p k).weights j) :=
  Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (by rintro rfl; exact hiA hk)]

private lemma prod_one_sub_update_mem {n m : ℕ} (p : StrategyProfile n m) (i : Fin n)
    (q : Convexity.StdSimplex ℝ (Fin m)) {A : Finset (Fin n)} (hiA : i ∈ A) (j : Fin m) :
    ∏ k ∈ A, (1 - (Function.update p i q k).weights j) =
      (1 - q.weights j) * ∏ k ∈ A.erase i, (1 - (p k).weights j) := by
  conv_lhs => rw [← Finset.insert_erase hiA]
  rw [Finset.prod_insert (Finset.notMem_erase i A), Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun k hk ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])

private lemma clearRatio_update_notMem {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) (q : Convexity.StdSimplex ℝ (Fin m)) {S' S : Finset (Fin n)}
    (hiS' : i ∉ S') (hiS : i ∉ S) :
    clearRatio (Function.update p i q) μ lam S' S = clearRatio p μ lam S' S := by
  simp only [clearRatio_apply, expectedCleared_apply]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prod_one_sub_update_notMem p i q hiS' j, prod_one_sub_update_notMem p i q hiS j]

private lemma clearRatio_update_mixSimplex {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ)
    (lam : Fin n → ℝ) (i : Fin n) (q : Convexity.StdSimplex ℝ (Fin m))
    {S' S : Finset (Fin n)} (hdisj : Disjoint S' S) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    clearRatio (Function.update p i (mixSimplex q (p i) t ht)) μ lam S' S =
      t * clearRatio (Function.update p i q) μ lam S' S +
        (1 - t) * clearRatio p μ lam S' S := by
  set qt := mixSimplex q (p i) t ht
  have hexp : expectedCleared (Function.update p i qt) μ S' S =
      t * expectedCleared (Function.update p i q) μ S' S +
        (1 - t) * expectedCleared p μ S' S := by
    simp only [expectedCleared_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hwt := mixSimplex_weights q (p i) t ht j
    by_cases hiS' : i ∈ S'
    · have hiS := Finset.disjoint_left.mp hdisj hiS'
      rw [prod_one_sub_update_notMem p i qt hiS j, prod_one_sub_update_notMem p i q hiS j,
        prod_one_sub_update_mem p i qt hiS' j, prod_one_sub_update_mem p i q hiS' j]
      conv_rhs =>
        rw [← Function.update_eq_self i p, prod_one_sub_update_notMem p i (p i) hiS j,
          prod_one_sub_update_mem p i (p i) hiS' j, Function.update_eq_self]
      rw [hwt]; ring
    · rw [prod_one_sub_update_notMem p i qt hiS' j, prod_one_sub_update_notMem p i q hiS' j]
      by_cases hiS : i ∈ S
      · rw [prod_one_sub_update_mem p i qt hiS j, prod_one_sub_update_mem p i q hiS j]
        conv_rhs =>
          rw [← Function.update_eq_self i p, prod_one_sub_update_notMem p i (p i) hiS' j,
            prod_one_sub_update_mem p i (p i) hiS j, Function.update_eq_self]
        rw [hwt]; ring
      · rw [prod_one_sub_update_notMem p i qt hiS j, prod_one_sub_update_notMem p i q hiS j]; ring
  simp only [clearRatio_apply, hexp, div_eq_mul_inv]; ring

private lemma algRate_mix_lt_of_forall_gt {n m : ℕ} (p : StrategyProfile n m) {μ : Fin m → ℝ}
    (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l) (i : Fin n)
    (q : Convexity.StdSimplex ℝ (Fin m)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let p_t := Function.update p i (mixSimplex q (p i) t ht)
    let f₁ := clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ)
    f₁ < 1 → (∀ T : Finset (Fin n), T.Nonempty → i ∈ T → f₁ < clearRatio p_t μ lam ∅ T) →
      ∀ U : Finset (Fin n), i ∉ U → (U = ∅ ∨ IsRatioMinimizer p μ lam ∅ Finset.univ U) →
        algRate p_t μ lam U (Finset.univ \ U) i < 1 - f₁ := by
  intro p_t f₁ hf₁_lt hgt U
  induction hk : (Finset.univ \ U).card using Nat.strong_induction_on generalizing U with
  | _ c ih =>
    intro hiU hU; set I : Finset (Fin n) := Finset.univ \ U
    have hI : I.Nonempty := ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiU⟩⟩
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hf₁_min : f₁ = minClearRatio p μ lam ∅ Finset.univ huniv :=
      clearRatio_nextBottleneckSet_eq_minClearRatio p hμ hlam ∅ huniv
    have hge_any : ∀ A : Finset (Fin n), A.Nonempty → f₁ ≤ clearRatio p_t μ lam ∅ A := fun A hA ↦ by
      by_cases hiA : i ∈ A
      · exact (hgt A hA hiA).le
      · rw [clearRatio_update_notMem p μ lam i _ (Finset.notMem_empty i) hiA, hf₁_min]
        exact minClearRatio_le p μ lam ∅ Finset.univ huniv hA (Finset.subset_univ A)
    by_cases hge : ∀ T : Finset (Fin n), T.Nonempty → T ⊆ I → 1 ≤ clearRatio p_t μ lam U T
    · rw [algRate_of_forall_one_le p_t μ lam U I hge]; linarith
    · rw [algRate_of_not_forall_one_le p_t μ lam U hI hge]
      set W := nextBottleneckSet p_t μ lam U I
      have hW_ne := nextBottleneckSet_nonempty p_t μ lam U hI
      have hW_sub := nextBottleneckSet_subset p_t μ lam U I
      have hdisj_UW : Disjoint U W := Disjoint.mono_right hW_sub disjoint_sdiff_self_right
      have hclaim : ∀ T : Finset (Fin n), T.Nonempty → Disjoint U T →
          f₁ ≤ clearRatio p_t μ lam U T ∧ (i ∈ T → f₁ < clearRatio p_t μ lam U T) ∧
            (i ∉ T → clearRatio p_t μ lam U T ≤ f₁ →
              IsRatioMinimizer p μ lam ∅ Finset.univ (U ∪ T)) := by
        intro T hT hdisj_UT; rcases hU with rfl | hU_min
        · simp only [Finset.empty_union]
          refine ⟨hge_any T hT, fun hiT ↦ hgt T hT hiT, fun hiT hle ↦ ?_⟩
          rw [clearRatio_update_notMem p μ lam i _ (Finset.notMem_empty i) hiT] at hle
          exact (isRatioMinimizer_iff_eq_minClearRatio huniv).mpr ⟨hT, Finset.subset_univ T,
            (le_antisymm hle (hf₁_min ▸ minClearRatio_le p μ lam ∅ Finset.univ huniv hT
              (Finset.subset_univ T))).trans hf₁_min⟩
        · rcases (isRatioMinimizer_iff_eq_minClearRatio huniv).mp hU_min with ⟨hU_ne, _, hU_eq⟩
          have hU_eq_pt : clearRatio p_t μ lam ∅ U = f₁ := by
            rw [clearRatio_update_notMem p μ lam i _ (Finset.notMem_empty i) hiU]
            exact hU_eq.trans hf₁_min.symm
          have hmed := clearRatio_union_disjoint p_t μ lam hdisj_UT (Finset.disjoint_empty_left U)
          rw [Finset.empty_union, fracSum_mk] at hmed
          have hbU := arrivalSum_pos hlam hU_ne; have hbT := arrivalSum_pos hlam hT
          have hge_UT := hge_any (U ∪ T) (hU_ne.mono Finset.subset_union_left)
          have hge_T : f₁ ≤ clearRatio p_t μ lam U T := by
            rw [hmed, ← hU_eq_pt, clearRatio_apply p_t μ lam ∅ U] at hge_UT
            have hle_m := (le_mediant_iff hbU hbT).mp hge_UT
            rwa [← clearRatio_apply, ← clearRatio_apply, hU_eq_pt] at hle_m
          refine ⟨hge_T, fun hiT ↦ ?_, fun hiT hle ↦ ?_⟩
          · have hlt_UT := hgt (U ∪ T) (hU_ne.mono Finset.subset_union_left)
              (Finset.mem_union_right U hiT)
            rw [hmed, ← hU_eq_pt, clearRatio_apply p_t μ lam ∅ U] at hlt_UT
            have hlt_m := (lt_mediant_iff hbU hbT).mp hlt_UT
            rwa [← clearRatio_apply, ← clearRatio_apply, hU_eq_pt] at hlt_m
          · have hiUT : i ∉ U ∪ T := Finset.notMem_union.mpr ⟨hiU, hiT⟩
            have heq_T : clearRatio p_t μ lam U T = f₁ := le_antisymm hle hge_T
            rw [clearRatio_apply] at hU_eq_pt heq_T
            have hmed_eq : clearRatio p_t μ lam ∅ (U ∪ T) = f₁ := by
              rw [hmed, (div_eq_iff hbU.ne').mp hU_eq_pt, (div_eq_iff hbT.ne').mp heq_T]
              field_simp [(add_pos hbU hbT).ne']
            rw [clearRatio_update_notMem p μ lam i _ (Finset.notMem_empty i) hiUT] at hmed_eq
            exact (isRatioMinimizer_iff_eq_minClearRatio huniv).mpr
              ⟨hU_ne.mono Finset.subset_union_left, Finset.subset_univ _, hmed_eq.trans hf₁_min⟩
      rcases hclaim W hW_ne hdisj_UW with ⟨_, hW_mem, hW_nmem⟩
      split_ifs with hiW
      · exact max_lt (by linarith) (by linarith [hW_mem hiW])
      · by_cases hf₁_W : f₁ < clearRatio p_t μ lam U W
        · have hW_min := clearRatio_nextBottleneckSet_eq_minClearRatio p_t hμ hlam U hI
          have hmin_gt : f₁ < minClearRatio p_t μ lam U I hI := hW_min ▸ hf₁_W
          have hI' : (I \ W).Nonempty :=
            ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiU⟩, hiW⟩⟩
          have hdisj' : Disjoint (U ∪ W) (I \ W) := Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono_right Finset.sdiff_subset disjoint_sdiff_self_right,
              disjoint_sdiff_self_right⟩
          have hmin_le : minClearRatio p_t μ lam U I hI ≤
              minClearRatio p_t μ lam (U ∪ W) (I \ W) hI' := by
            rw [le_minClearRatio_iff]; intro T hT hTI
            have hmin_UW : clearRatio p_t μ lam U W ≤ clearRatio p_t μ lam U (W ∪ T) :=
              hW_min.symm ▸ minClearRatio_le p_t μ lam U I hI (hW_ne.mono Finset.subset_union_left)
                (Finset.union_subset hW_sub (hTI.trans Finset.sdiff_subset))
            rw [clearRatio_union_disjoint p_t μ lam
                (Disjoint.mono_right hTI disjoint_sdiff_self_right) hdisj_UW, fracSum_mk,
              clearRatio_apply p_t μ lam U W] at hmin_UW
            have hle_m := (le_mediant_iff (arrivalSum_pos hlam hW_ne)
              (arrivalSum_pos hlam hT)).mp hmin_UW
            rwa [← clearRatio_apply, ← clearRatio_apply, hW_min] at hle_m
          exact (algRate_le_max_sub_minClearRatio p_t hμ hlam hI' hdisj' i).trans_lt
            (max_lt (by linarith) (by linarith))
        · have hsdiff_eq : I \ W = Finset.univ \ (U ∪ W) := by dsimp [I]; ext x; simp
          have hcard_lt : (Finset.univ \ (U ∪ W)).card < c := by
            rw [← hk, ← hsdiff_eq]; rcases hW_ne with ⟨w, hw⟩
            exact Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub ↦
              (Finset.mem_sdiff.mp (hsub (hW_sub hw))).2 hw⟩
          rw [hsdiff_eq]; exact ih _ hcard_lt (U ∪ W) rfl
            (Finset.notMem_union.mpr ⟨hiU, hiW⟩) (Or.inr (hW_nmem hiW (not_lt.mp hf₁_W)))

/-- At a pure Nash equilibrium `p`, if the top bottleneck ratio `f₁ < 1`, then for any queue
`i ∈ S₁` and any alternative mixed strategy `q`, there exists a tight subset `S ∋ i` whose
clearance ratio does not increase when `i` deviates to `q`. -/
theorem exists_tight_nonincreasing_of_isPatientRateNash {n m : ℕ} {p : StrategyProfile n m}
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l)
    (hnash : IsPatientRateNash μ lam p)
    (hf₁ : clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) < 1)
    {i : Fin n} (hi : i ∈ nextBottleneckSet p μ lam ∅ Finset.univ)
    (q : Convexity.StdSimplex ℝ (Fin m)) :
    ∃ S : Finset (Fin n), IsRatioMinimizer p μ lam ∅ Finset.univ S ∧ i ∈ S ∧
      clearRatio (Function.update p i q) μ lam ∅ S ≤ clearRatio p μ lam ∅ S := by
  classical
  by_contra hcontra; push Not at hcontra
  set S₁ := nextBottleneckSet p μ lam ∅ Finset.univ; set f₁ := clearRatio p μ lam ∅ S₁
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hf₁_min : f₁ = minClearRatio p μ lam ∅ Finset.univ huniv :=
    clearRatio_nextBottleneckSet_eq_minClearRatio p hμ hlam ∅ huniv
  have hf₁_nn := clearRatio_nonneg p hμ (fun l ↦ (hlam l).le) ∅ S₁
  let nonTight := Finset.univ.filter fun T : Finset (Fin n) ↦ i ∈ T ∧ f₁ < clearRatio p μ lam ∅ T
  let t : ℝ := if hnt : nonTight.Nonempty then
    min 1 (nonTight.inf' hnt fun T ↦ (clearRatio p μ lam ∅ T - f₁) / (2 * clearRatio p μ lam ∅ T))
    else 1
  have ht_pos : 0 < t := by
    dsimp only [t]; split_ifs with hnt
    · exact lt_min zero_lt_one ((Finset.lt_inf'_iff hnt).mpr fun T hT ↦ div_pos
        (sub_pos.mpr (Finset.mem_filter.mp hT).2.2) (by linarith [(Finset.mem_filter.mp hT).2.2]))
    · exact zero_lt_one
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht_pos.le, by dsimp only [t]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]⟩
  set qt := mixSimplex q (p i) t ht_Icc
  have hgt_all : ∀ T : Finset (Fin n), T.Nonempty → i ∈ T →
      f₁ < clearRatio (Function.update p i qt) μ lam ∅ T := fun T hT hiT ↦ by
    rw [clearRatio_update_mixSimplex p μ lam i q (Finset.disjoint_empty_left T) ht_Icc]
    have hge_T : f₁ ≤ clearRatio p μ lam ∅ T :=
      hf₁_min.trans_le (minClearRatio_le p μ lam ∅ Finset.univ huniv hT (Finset.subset_univ T))
    rcases eq_or_lt_of_le hge_T with heq_T | hlt_T
    · have hq_gt := hcontra T ((isRatioMinimizer_iff_eq_minClearRatio huniv).mpr
        ⟨hT, Finset.subset_univ T, heq_T.symm.trans hf₁_min⟩) hiT
      rw [← heq_T] at hq_gt ⊢; nlinarith
    · have hmem_nt : T ∈ nonTight := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hiT, hlt_T⟩
      have ht_le : t ≤ (clearRatio p μ lam ∅ T - f₁) / (2 * clearRatio p μ lam ∅ T) := by
        dsimp only [t]; split_ifs with hnt
        · exact (min_le_right _ _).trans (Finset.inf'_le _ hmem_nt)
        · exact absurd ⟨T, hmem_nt⟩ hnt
      have hmul_le := (le_div_iff₀ (by linarith)).mp ht_le
      have hq_nn := clearRatio_nonneg (Function.update p i q) hμ (fun l ↦ (hlam l).le) ∅ T
      exact (by linarith : f₁ < (1 - t) * clearRatio p μ lam ∅ T).trans_le
        (le_add_of_nonneg_left (mul_nonneg ht_pos.le hq_nn))
  have hrate_lt := algRate_mix_lt_of_forall_gt p hμ hlam i q ht_Icc hf₁ hgt_all ∅
    (Finset.notMem_empty i) (Or.inl rfl)
  simp only [Finset.sdiff_empty, ← patientRate_apply] at hrate_lt
  have hrate_p : patientRate p μ lam i = 1 - f₁ := by
    rw [patientRate_apply, algRate_of_not_forall_one_le p μ lam ∅ huniv (fun hge ↦ by
      linarith [hge S₁ (nextBottleneckSet_nonempty p μ lam ∅ huniv) (Finset.subset_univ S₁)]),
      ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    exact max_eq_right (sub_nonneg.mpr hf₁.le)
  linarith [isPatientRateNash_iff.mp hnash i qt]

/-- Nash + level-partition sparsification: for `i` in a level-`ℓ` minimal block and any server
`j` with `0 < (p i).weights j` and target server `j'`, there is a tight superset `S'` of
`levelPrefixUnion p μ lam (ℓ + 1)` on which `serverMarginal p μ (S'.erase i) j' ≤
serverMarginal p μ (S'.erase i) j`. -/
theorem exists_tight_level_superset_marginal_le_of_isPatientRateNash {n m : ℕ} (hn : 0 < n)
    {p : StrategyProfile n m} {μ : Fin m → ℝ} (hμ : ∀ u, 0 ≤ μ u) {lam : Fin n → ℝ}
    (hlam : ∀ l, 0 < lam l) (hnash : IsPatientRateNash μ lam p)
    (hf₁ : clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) < 1)
    {ℓ : ℕ} (hℓ : ℓ < (levelBlocks p μ lam).length) {C : Finset (Fin n)}
    (hC : C ∈ (levelBlocks p μ lam)[ℓ]) {i : Fin n} (hiC : i ∈ C) (j j' : Fin m)
    (hpij : 0 < (p i).weights j) :
    ∃ S' : Finset (Fin n), IsRatioMinimizer p μ lam ∅ Finset.univ S' ∧
      levelPrefixUnion p μ lam (ℓ + 1) ⊆ S' ∧
      serverMarginal p μ (S'.erase i) j' ≤ serverMarginal p μ (S'.erase i) j := by
  by_cases hjj' : j = j'
  · subst hjj'; exact ⟨levelPrefixUnion p μ lam (ℓ + 1),
      isRatioMinimizer_levelPrefixUnion_succ hn p hμ hlam hℓ, le_rfl, le_rfl⟩
  · have hiS₁ : i ∈ nextBottleneckSet p μ lam ∅ Finset.univ :=
      (Finset.mem_sdiff.mp ((mem_levelBlocks_nonempty_subset p μ lam hℓ).2 C hC |>.2 hiC)).1
    obtain ⟨S, hS_min, hiS, hcr_le⟩ := exists_tight_nonincreasing_of_isPatientRateNash hμ hlam
      hnash hf₁ hiS₁ (shiftSimplex (p i) j j' ((p i).weights j) hpij.le le_rfl)
    have hmarg := (clearRatio_shift_le_iff p μ hlam hiS hjj' hpij le_rfl).mp hcr_le
    obtain ⟨S', hS'_min, _, hpref, _, hmarg'⟩ := exists_tight_superset_nonincreasing_of_marginal_le
      hn p hμ hlam hℓ hC hiC hS_min hiS hpij hmarg
    exact ⟨S', hS'_min, hpref, hmarg'⟩

/-! ### Symmetric objective, feasible polytope, compactness, and attainment -/

/-- Symmetric reference clearance ratio for `k` queues and server load vector `x`. -/
noncomputable def kSymmetricRatio {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) (k : ℕ)
    (x : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, μ j * (1 - (1 - x j / (k : ℝ)) ^ k)) / arrivalPrefixSum lam k

theorem kSymmetricRatio_def {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) (k : ℕ) :
    kSymmetricRatio μ lam k = fun x ↦
      (∑ j : Fin m, μ j * (1 - (1 - x j / (k : ℝ)) ^ k)) / arrivalPrefixSum lam k := by rfl

@[simp] theorem kSymmetricRatio_apply {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) (k : ℕ)
    (x : Fin m → ℝ) : kSymmetricRatio μ lam k x =
      (∑ j : Fin m, μ j * (1 - (1 - x j / (k : ℝ)) ^ k)) / arrivalPrefixSum lam k := by rfl

/-- Nonnegative load vectors over `m` servers summing to `k`. -/
def kSymmetricSet (m k : ℕ) : Set (Fin m → ℝ) :=
  {x : Fin m → ℝ | (∀ j : Fin m, 0 ≤ x j) ∧ ∑ j : Fin m, x j = (k : ℝ)}

theorem kSymmetricSet_def (m k : ℕ) : kSymmetricSet m k =
    {x : Fin m → ℝ | (∀ j : Fin m, 0 ≤ x j) ∧ ∑ j : Fin m, x j = (k : ℝ)} := by rfl

@[simp] theorem mem_kSymmetricSet_iff {m k : ℕ} {x : Fin m → ℝ} :
    x ∈ kSymmetricSet m k ↔ (∀ j : Fin m, 0 ≤ x j) ∧ ∑ j : Fin m, x j = (k : ℝ) := by rfl

/-- Maximum symmetric clearance ratio over `kSymmetricSet m k`. -/
noncomputable def kSymmetricMax {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) (k : ℕ) : ℝ :=
  sSup ((kSymmetricRatio μ lam k) '' kSymmetricSet m k)

theorem kSymmetricMax_def {n m : ℕ} :
    @kSymmetricMax n m = fun μ lam k ↦
      sSup ((kSymmetricRatio μ lam k) '' kSymmetricSet m k) := by rfl

@[simp] theorem kSymmetricMax_apply {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) (k : ℕ) :
    kSymmetricMax μ lam k = sSup ((kSymmetricRatio μ lam k) '' kSymmetricSet m k) := by rfl

/-- Instance-dependent lower bound on the worst-case Nash clearance ratio (Theorem 5.1). -/
noncomputable def ebound1RHS {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then
    min 1 ((Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (kSymmetricMax μ lam))
  else 1

theorem ebound1RHS_def {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) :
    ebound1RHS μ lam = if hn : 0 < n then
      min 1 ((Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (kSymmetricMax μ lam))
    else 1 := by rfl

theorem ebound1RHS_le_one {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) : ebound1RHS μ lam ≤ 1 := by
  rw [ebound1RHS_def]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

theorem ebound1RHS_le_kSymmetricMax {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : ebound1RHS μ lam ≤ kSymmetricMax μ lam k := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hk1.trans hkn)
  rw [ebound1RHS_def]; split_ifs
  exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hk1, hkn⟩))

theorem isCompact_kSymmetricSet (m k : ℕ) : IsCompact (kSymmetricSet m k) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) k) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed (kSymmetricSet m k) := by
    rw [show kSymmetricSet m k = (⋂ j : Fin m, {x : Fin m → ℝ | 0 ≤ x j}) ∩
        {x : Fin m → ℝ | ∑ j : Fin m, x j = (k : ℝ)} by ext x; simp]
    exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine hbox.of_isClosed_subset hclosed fun x hx j _ ↦ ?_
  rcases mem_kSymmetricSet_iff.mp hx with ⟨hx0, hxsum⟩
  exact ⟨hx0 j, hxsum ▸ Finset.single_le_sum (fun u _ ↦ hx0 u) (Finset.mem_univ j)⟩

theorem nonempty_kSymmetricSet {m : ℕ} (hm : 0 < m) (k : ℕ) : (kSymmetricSet m k).Nonempty := by
  refine ⟨fun _ ↦ (k : ℝ) / m, mem_kSymmetricSet_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne'

theorem continuous_kSymmetricRatio {n m : ℕ} (μ : Fin m → ℝ) (lam : Fin n → ℝ) (k : ℕ) :
    Continuous (kSymmetricRatio μ lam k) := by rw [kSymmetricRatio_def]; fun_prop

theorem exists_isMaxOn_kSymmetricRatio {n m : ℕ} (hm : 0 < m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (k : ℕ) : ∃ x ∈ kSymmetricSet m k, kSymmetricMax μ lam k = kSymmetricRatio μ lam k x ∧
      ∀ y ∈ kSymmetricSet m k, kSymmetricRatio μ lam k y ≤ kSymmetricMax μ lam k := by
  obtain ⟨x, hx_mem, hx_max⟩ := (isCompact_kSymmetricSet m k).exists_isMaxOn
    (nonempty_kSymmetricSet hm k) (continuous_kSymmetricRatio μ lam k).continuousOn
  have hsup : kSymmetricMax μ lam k = kSymmetricRatio μ lam k x := by
    rw [kSymmetricMax_apply]
    exact le_antisymm (csSup_le ((nonempty_kSymmetricSet hm k).image _)
      (by rintro _ ⟨y, hy, rfl⟩; exact isMaxOn_iff.mp hx_max y hy))
      (le_csSup ((isCompact_kSymmetricSet m k).image
        (continuous_kSymmetricRatio μ lam k)).bddAbove ⟨x, hx_mem, rfl⟩)
  exact ⟨x, hx_mem, hsup, fun y hy ↦ hsup ▸ isMaxOn_iff.mp hx_max y hy⟩

theorem le_kSymmetricMax {n m : ℕ} (hm : 0 < m) (μ : Fin m → ℝ) (lam : Fin n → ℝ) (k : ℕ)
    {y : Fin m → ℝ} (hy : y ∈ kSymmetricSet m k) :
    kSymmetricRatio μ lam k y ≤ kSymmetricMax μ lam k :=
  (exists_isMaxOn_kSymmetricRatio hm μ lam k).choose_spec.2.2 y hy

/-! ### Backward-level deformation theorem and Theorem 5.1 -/

private noncomputable def serverLoad {n m : ℕ} (S₁ : Finset (Fin n)) (p : StrategyProfile n m)
    (j : Fin m) : ℝ :=
  ∑ r ∈ S₁, (p r).weights j

private lemma serverLoad_sum {n m : ℕ} (S₁ : Finset (Fin n)) (p : StrategyProfile n m) :
    ∑ j : Fin m, serverLoad S₁ p j = (S₁.card : ℝ) := by
  simp only [serverLoad, Finset.sum_comm (s := Finset.univ) (t := S₁), strategy_sum_eq_one,
    Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma serverLoad_update_of_mem {n m : ℕ} {S₁ : Finset (Fin n)} {p : StrategyProfile n m}
    {r : Fin n} (hr : r ∈ S₁) {j j' : Fin m} (hjj' : j ≠ j') {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ (p r).weights j) (u : Fin m) :
    serverLoad S₁ (Function.update p r (shiftSimplex (p r) j j' δ hδ0 hδ)) u =
      if u = j' then serverLoad S₁ p j' + δ
      else if u = j then serverLoad S₁ p j - δ else serverLoad S₁ p u := by
  classical
  set q := shiftSimplex (p r) j j' δ hδ0 hδ
  have hsum : ∀ v : Fin m, serverLoad S₁ (Function.update p r q) v =
      serverLoad S₁ p v + (q.weights v - (p r).weights v) := fun v ↦ by
    simp only [serverLoad, ← Finset.add_sum_erase _ _ hr, Function.update_self]
    rw [Finset.sum_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]]
    ring
  split_ifs with huj' huj
  · subst huj'; rw [hsum, shiftSimplex_weights_target _ hjj' δ hδ0 hδ]; ring
  · subst huj; rw [hsum, shiftSimplex_weights_source _ hjj' δ hδ0 hδ]; ring
  · rw [hsum, shiftSimplex_weights_other _ j j' huj huj' δ hδ0 hδ]; ring

private def DeformState {n m : ℕ} (p : StrategyProfile n m) (μ : Fin m → ℝ) (lam : Fin n → ℝ)
    (x : Fin m → ℝ) (U : Finset (Fin n)) (p' : StrategyProfile n m) : Prop :=
  let S₁ := nextBottleneckSet p μ lam ∅ Finset.univ
  clearRatio p' μ lam ∅ S₁ ≤ clearRatio p μ lam ∅ S₁ ∧
    (∀ j : Fin m, x j < serverLoad S₁ p j → ∀ r, (p' r).weights j ≤ (p r).weights j) ∧
    (∀ j : Fin m, serverLoad S₁ p j ≤ x j → ∀ r, (p r).weights j ≤ (p' r).weights j) ∧
    (∀ j : Fin m, x j < serverLoad S₁ p j → x j ≤ serverLoad S₁ p' j) ∧
    (∀ j : Fin m, serverLoad S₁ p j ≤ x j → serverLoad S₁ p' j ≤ x j) ∧
    (∀ r ∈ S₁ \ U, ∀ j : Fin m, x j < serverLoad S₁ p' j → (p' r).weights j = 0)

private lemma exists_undersat_of_oversat {n m : ℕ} (S₁ : Finset (Fin n)) (p' : StrategyProfile n m)
    {x : Fin m → ℝ} (hxsum : ∑ u : Fin m, x u = S₁.card) {j : Fin m}
    (hj : x j < serverLoad S₁ p' j) : ∃ j' : Fin m, serverLoad S₁ p' j' < x j' := by
  by_contra hnone; push Not at hnone
  have hlt := Finset.sum_lt_sum (fun u _ ↦ hnone u) ⟨j, Finset.mem_univ j, hj⟩
  rw [hxsum, serverLoad_sum] at hlt; exact lt_irrefl _ hlt

private lemma deformState_shift_step {n m : ℕ} (hn : 0 < n) {p p' : StrategyProfile n m}
    {μ : Fin m → ℝ} (hμ : ∀ u, 0 ≤ μ u) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l)
    (hnash : IsPatientRateNash μ lam p)
    (hf₁ : clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) < 1) {x : Fin m → ℝ}
    {ℓ : ℕ} (hℓ : ℓ < (levelBlocks p μ lam).length)
    (hinv : DeformState p μ lam x (levelPrefixUnion p μ lam (ℓ + 1)) p')
    {C : Finset (Fin n)} (hC : C ∈ (levelBlocks p μ lam)[ℓ]) {i : Fin n} (hiC : i ∈ C)
    {j j' : Fin m} (hj_over : x j < serverLoad (nextBottleneckSet p μ lam ∅ Finset.univ) p' j)
    (hj'_under : serverLoad (nextBottleneckSet p μ lam ∅ Finset.univ) p' j' < x j')
    (hpi_pos : 0 < (p' i).weights j) :
    ∃ p₁ : StrategyProfile n m, DeformState p μ lam x (levelPrefixUnion p μ lam (ℓ + 1)) p₁ ∧
      (∀ q ∈ nextBottleneckSet p μ lam ∅ Finset.univ, ∀ u : Fin m,
        (x u < serverLoad (nextBottleneckSet p μ lam ∅ Finset.univ) p' u →
          (p' q).weights u = 0) →
        (x u < serverLoad (nextBottleneckSet p μ lam ∅ Finset.univ) p₁ u →
          (p₁ q).weights u = 0)) ∧
      ((x j < serverLoad (nextBottleneckSet p μ lam ∅ Finset.univ) p₁ j → (p₁ i).weights j = 0) ∨
        (Finset.univ.filter fun u : Fin m ↦
          serverLoad (nextBottleneckSet p μ lam ∅ Finset.univ) p₁ u < x u).card <
        (Finset.univ.filter fun u : Fin m ↦
          serverLoad (nextBottleneckSet p μ lam ∅ Finset.univ) p' u < x u).card) := by
  set S₁ := nextBottleneckSet p μ lam ∅ Finset.univ
  set δ := min (serverLoad S₁ p' j - x j) (min ((p' i).weights j) (x j' - serverLoad S₁ p' j'))
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hj_over) (lt_min hpi_pos (sub_pos.mpr hj'_under))
  have hδ_p : δ ≤ (p' i).weights j := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_j' : δ ≤ x j' - serverLoad S₁ p' j' := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_j : δ ≤ serverLoad S₁ p' j - x j := min_le_left _ _
  set p₁ := Function.update p' i (shiftSimplex (p' i) j j' δ hδ_pos.le hδ_p)
  rcases hinv with ⟨hcr_p', hwt_over, hwt_under, hload_over, hload_under, hzero⟩
  have hj_init : x j < serverLoad S₁ p j := not_le.mp fun h ↦ by linarith [hload_under j h]
  have hj'_init : serverLoad S₁ p j' ≤ x j' := not_lt.mp fun h ↦ by linarith [hload_over j' h]
  have hjj' : j ≠ j' := fun heq ↦ by subst heq; linarith
  have hiS₁ : i ∈ S₁ :=
    (Finset.mem_sdiff.mp ((mem_levelBlocks_nonempty_subset p μ lam hℓ).2 C hC |>.2 hiC)).1
  have hcr_step : clearRatio p₁ μ lam ∅ S₁ ≤ clearRatio p' μ lam ∅ S₁ := by
    obtain ⟨S', hS'_min, hpref, hmarg_p⟩ :=
      exists_tight_level_superset_marginal_le_of_isPatientRateNash hn hμ hlam hnash hf₁ hℓ hC hiC
        j j' (hpi_pos.trans_le (hwt_over j hj_init i))
    have hEr_sub : S'.erase i ⊆ S₁.erase i :=
      Finset.erase_subset_erase i (subset_nextBottleneckSet_of_isRatioMinimizer hS'_min)
    have hprod_j' : ∏ r ∈ S₁.erase i, (1 - (p' r).weights j') ≤
        ∏ r ∈ S'.erase i, (1 - (p r).weights j') :=
      (Finset.prod_le_prod_of_subset_of_le_one₀ hEr_sub (fun r _ ↦ one_sub_strategy_nonneg p' r j')
        (fun r _ _ ↦ one_sub_strategy_le_one p' r j')).trans
        (Finset.prod_le_prod₀ (fun r _ ↦ one_sub_strategy_nonneg p' r j')
          (fun r _ ↦ sub_le_sub_left (hwt_under j' hj'_init r) 1))
    have hprod_j : ∏ r ∈ S'.erase i, (1 - (p r).weights j) ≤
        ∏ r ∈ S₁.erase i, (1 - (p' r).weights j) := by
      have h1 : ∏ r ∈ S'.erase i, (1 - (p r).weights j) ≤
          ∏ r ∈ S'.erase i, (1 - (p' r).weights j) :=
        Finset.prod_le_prod₀ (fun r _ ↦ one_sub_strategy_nonneg p r j)
          (fun r _ ↦ sub_le_sub_left (hwt_over j hj_init r) 1)
      have h2 : ∏ r ∈ (S₁.erase i) \ (S'.erase i), (1 - (p' r).weights j) = 1 := by
        refine Finset.prod_eq_one fun r hr ↦ ?_; rcases Finset.mem_sdiff.mp hr with ⟨hr1, hr2⟩
        have hr_np : r ∉ levelPrefixUnion p μ lam (ℓ + 1) :=
          fun h ↦ hr2 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr1).1, hpref h⟩)
        rw [hzero r (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hr1).2, hr_np⟩) j hj_over, sub_zero]
      rwa [← Finset.sdiff_union_of_subset hEr_sub, Finset.prod_union Finset.sdiff_disjoint, h2,
        one_mul]
    have hmarg_p' : serverMarginal p' μ (S₁.erase i) j' ≤ serverMarginal p' μ (S₁.erase i) j := by
      simp only [serverMarginal_apply] at hmarg_p ⊢
      exact (mul_le_mul_of_nonneg_left hprod_j' (hμ j')).trans
        (hmarg_p.trans (mul_le_mul_of_nonneg_left hprod_j (hμ j)))
    exact (clearRatio_shift_le_iff p' μ hlam hiS₁ hjj' hδ_pos hδ_p).mpr hmarg_p'
  have hi_pref : i ∈ levelPrefixUnion p μ lam (ℓ + 1) := by
    rw [levelPrefixUnion_succ p μ lam hℓ]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, hiC⟩)
  have hload_step := serverLoad_update_of_mem hiS₁ hjj' hδ_pos.le hδ_p
  have hload_j : serverLoad S₁ p₁ j = serverLoad S₁ p' j - δ := by rw [hload_step j]; simp [hjj']
  have hload_j' : serverLoad S₁ p₁ j' = serverLoad S₁ p' j' + δ := by rw [hload_step j']; simp
  have hu_ne_j' : ∀ u : Fin m, x u < serverLoad S₁ p u → u ≠ j' := fun u hu heq ↦
    absurd (hj'_under.trans_le' (heq ▸ hload_over u hu)) (lt_irrefl _)
  have hu_ne_j : ∀ u : Fin m, serverLoad S₁ p u ≤ x u → u ≠ j := fun u hu heq ↦
    absurd (hj_init.trans_le (heq ▸ hu)) (lt_irrefl _)
  have hwt_le_p₁ : ∀ q : Fin n, ∀ u : Fin m, u ≠ j' → (p₁ q).weights u ≤ (p' q).weights u := by
    intro q u huj'; dsimp only [p₁]
    by_cases hqi : q = i
    · rw [hqi, Function.update_self]; by_cases huj : u = j
      · rw [huj, shiftSimplex_weights_source _ hjj' δ hδ_pos.le hδ_p]; linarith
      · rw [shiftSimplex_weights_other _ j j' huj huj' δ hδ_pos.le hδ_p]
    · rw [Function.update_of_ne hqi]
  have hload_le_p₁ : ∀ u : Fin m, u ≠ j' → serverLoad S₁ p₁ u ≤ serverLoad S₁ p' u := by
    intro u huj'; rw [hload_step u, ite_eq_right_iff.mpr fun h ↦ absurd h huj']
    split_ifs with huj <;> [rw [huj]; exact le_rfl]; linarith
  have hdeform : DeformState p μ lam x (levelPrefixUnion p μ lam (ℓ + 1)) p₁ := by
    refine ⟨hcr_step.trans hcr_p',
      fun u hu r ↦ (hwt_le_p₁ r u (hu_ne_j' u hu)).trans (hwt_over u hu r), ?_, ?_, ?_, ?_⟩
    · intro u hu r; refine (hwt_under u hu r).trans ?_; dsimp only [p₁]
      by_cases hri : r = i
      · rw [hri, Function.update_self]; by_cases huj' : u = j'
        · rw [huj', shiftSimplex_weights_target _ hjj' δ hδ_pos.le hδ_p]; linarith
        · rw [shiftSimplex_weights_other _ j j' (hu_ne_j u hu) huj' δ hδ_pos.le hδ_p]
      · rw [Function.update_of_ne hri]
    · intro u hu; rw [hload_step u, ite_eq_right_iff.mpr fun h ↦ absurd h (hu_ne_j' u hu)]
      split_ifs with huj <;> [rw [huj]; exact hload_over u hu]; linarith
    · intro u hu; rw [hload_step u]; split_ifs with huj' huj
      · rw [huj']; linarith
      · exact absurd huj (hu_ne_j u hu)
      · exact hload_under u hu
    · intro r hr u hu_over
      have hri : r ≠ i := fun h ↦ (Finset.mem_sdiff.mp hr).2 (h ▸ hi_pref)
      have hu_ne : u ≠ j' := fun h ↦ by rw [h, hload_j'] at hu_over; linarith
      simpa [p₁, Function.update_of_ne hri] using
        hzero r hr u (hu_over.trans_le (hload_le_p₁ u hu_ne))
  have hpres : ∀ q ∈ S₁, ∀ u : Fin m, (x u < serverLoad S₁ p' u → (p' q).weights u = 0) →
      (x u < serverLoad S₁ p₁ u → (p₁ q).weights u = 0) := fun q _ u hq hu_over ↦ by
    have hu_ne : u ≠ j' := fun h ↦ by rw [h, hload_j'] at hu_over; linarith
    exact le_antisymm ((hwt_le_p₁ q u hu_ne).trans
      (hq (hu_over.trans_le (hload_le_p₁ u hu_ne))).le) (strategy_nonneg p₁ q u)
  refine ⟨p₁, hdeform, hpres, ?_⟩
  by_cases hcont : x j < serverLoad S₁ p₁ j ∧ 0 < (p₁ i).weights j
  · have hpi : (p₁ i).weights j = (p' i).weights j - δ := by
      simp [p₁, shiftSimplex_weights_source _ hjj' δ hδ_pos.le hδ_p]
    have hδ_eq : δ = x j' - serverLoad S₁ p' j' := by
      by_contra hne; exact lt_irrefl δ (lt_min (by linarith [hcont.1])
        (lt_min (by linarith [hcont.2]) (lt_of_le_of_ne hδ_j' hne)))
    refine Or.inr (Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩)
    · rw [Finset.mem_filter] at hu ⊢; refine ⟨Finset.mem_univ u, ?_⟩
      have hu1 : u ≠ j' := fun h ↦ by rw [h, hload_j', hδ_eq] at hu; linarith [hu.2]
      have hu2 : u ≠ j := fun h ↦ by rw [h, hload_j] at hu; linarith [hu.2]
      rw [hload_step u, ite_eq_right_iff.mpr fun h ↦ absurd h hu1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hu2] at hu; exact hu.2
    · have hm := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'_under⟩)
      rw [Finset.mem_filter, hload_j', hδ_eq] at hm; linarith
  · rw [not_and, not_lt] at hcont
    exact Or.inl fun hj₁ ↦ le_antisymm (hcont hj₁) (strategy_nonneg p₁ i j)

private lemma drain_level {n m : ℕ} (hn : 0 < n) {p : StrategyProfile n m} {μ : Fin m → ℝ}
    (hμ : ∀ u, 0 ≤ μ u) {lam : Fin n → ℝ} (hlam : ∀ l, 0 < lam l)
    (hnash : IsPatientRateNash μ lam p)
    (hf₁ : clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) < 1)
    {x : Fin m → ℝ} (hxsum : ∑ u : Fin m, x u = (nextBottleneckSet p μ lam ∅ Finset.univ).card)
    {ℓ : ℕ} (hℓ : ℓ < (levelBlocks p μ lam).length)
    (R : Finset (Fin n)) (hR : R ⊆ (levelSets p μ lam)[ℓ]'(by simpa using hℓ))
    (p' : StrategyProfile n m)
    (hinv : DeformState p μ lam x (levelPrefixUnion p μ lam (ℓ + 1)) p') :
    ∃ p'' : StrategyProfile n m, DeformState p μ lam x (levelPrefixUnion p μ lam (ℓ + 1)) p'' ∧
      ∀ r ∈ R, ∀ j : Fin m, x j < serverLoad (nextBottleneckSet p μ lam ∅ Finset.univ) p'' j →
        (p'' r).weights j = 0 := by
  set S₁ := nextBottleneckSet p μ lam ∅ Finset.univ
  have hpair : ∀ {C : Finset (Fin n)}, C ∈ (levelBlocks p μ lam)[ℓ] → ∀ {i : Fin n}, i ∈ C →
      ∀ (j : Fin m) (c : ℕ) (pa : StrategyProfile n m),
      (Finset.univ.filter fun u : Fin m ↦ serverLoad S₁ pa u < x u).card = c →
      DeformState p μ lam x (levelPrefixUnion p μ lam (ℓ + 1)) pa →
      ∃ pb : StrategyProfile n m, DeformState p μ lam x (levelPrefixUnion p μ lam (ℓ + 1)) pb ∧
        (∀ q ∈ S₁, ∀ u : Fin m, (x u < serverLoad S₁ pa u → (pa q).weights u = 0) →
          (x u < serverLoad S₁ pb u → (pb q).weights u = 0)) ∧
        (x j < serverLoad S₁ pb j → (pb i).weights j = 0) := by
    intro C hC i hiC j c
    induction c using Nat.strong_induction_on with | _ c ih =>
      intro pa hc hinva
      by_cases htodo : x j < serverLoad S₁ pa j ∧ 0 < (pa i).weights j
      · obtain ⟨j', hj'_under⟩ := exists_undersat_of_oversat S₁ pa hxsum htodo.1
        obtain ⟨p₁, hinv₁, hpres₁, hdone | hdrop⟩ :=
          deformState_shift_step hn hμ hlam hnash hf₁ hℓ hinva hC hiC htodo.1 hj'_under htodo.2
        · exact ⟨p₁, hinv₁, hpres₁, hdone⟩
        · obtain ⟨pb, hinvb, hpresb, hdoneb⟩ := ih _ (hc ▸ hdrop) p₁ rfl hinv₁
          exact ⟨pb, hinvb, fun q hq u hqu ↦ hpresb q hq u (hpres₁ q hq u hqu), hdoneb⟩
      · rw [not_and, not_lt] at htodo; exact ⟨pa, hinva, fun _ _ _ h ↦ h,
          fun hj_over ↦ le_antisymm (htodo hj_over) (strategy_nonneg pa i j)⟩
  have hmem_S₁ : ∀ {r : Fin n}, r ∈ (levelSets p μ lam)[ℓ]'(by simpa using hℓ) → r ∈ S₁ := by
    intro r hr; rw [levelSets_getElem] at hr; rcases Finset.mem_biUnion.mp hr with ⟨C', hC', hrC'⟩
    exact (Finset.mem_sdiff.mp ((mem_levelBlocks_nonempty_subset p μ lam hℓ).2 C' hC' |>.2 hrC')).1
  induction R using Finset.induction_on with
  | empty => exact ⟨p', hinv, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert i R _ ih =>
    obtain ⟨p₁, hinv₁, hR₁⟩ := ih ((Finset.subset_insert i R).trans hR)
    have hi_L : i ∈ (levelSets p μ lam)[ℓ]'(by simpa using hℓ) := hR (Finset.mem_insert_self i R)
    have hiS₁ := hmem_S₁ hi_L
    rw [levelSets_getElem] at hi_L; rcases Finset.mem_biUnion.mp hi_L with ⟨C, hC, hiC⟩
    have hhi : ∀ J : Finset (Fin m), ∃ p₂ : StrategyProfile n m,
        DeformState p μ lam x (levelPrefixUnion p μ lam (ℓ + 1)) p₂ ∧
        (∀ q ∈ S₁, ∀ u : Fin m, (x u < serverLoad S₁ p₁ u → (p₁ q).weights u = 0) →
          (x u < serverLoad S₁ p₂ u → (p₂ q).weights u = 0)) ∧
        (∀ j ∈ J, x j < serverLoad S₁ p₂ j → (p₂ i).weights j = 0) := by
      intro J; induction J using Finset.induction_on with
      | empty => exact ⟨p₁, hinv₁, fun _ _ _ h ↦ h, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      | @insert j J _ ihJ =>
        obtain ⟨pa, hinva, hpresa, hJa⟩ := ihJ
        obtain ⟨pb, hinvb, hpresb, hjb⟩ := hpair hC hiC j _ pa rfl hinva
        refine ⟨pb, hinvb, fun q hq u hqu ↦ hpresb q hq u (hpresa q hq u hqu), fun u hu huo ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huJ
        · exact hjb huo
        · exact hpresb i hiS₁ u (hJa u huJ) huo
    obtain ⟨p₂, hinv₂, hpres₂, hi₂⟩ := hhi Finset.univ
    refine ⟨p₂, hinv₂, fun r hr j hj_over ↦ ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hrR
    · exact hi₂ j (Finset.mem_univ j) hj_over
    · exact hpres₂ r (hmem_S₁ (hR (Finset.mem_insert_of_mem hrR))) j (hR₁ r hrR j) hj_over

/-- Finite-step backward-level deformation theorem: for any Nash equilibrium `p` with
`clearRatio p μ lam ∅ S₁ < 1` and any nonnegative target server loads `x` summing to `S₁.card`,
there exists a deformed strategy profile `p''` whose `S₁`-clearance ratio does not exceed that of
`p` and whose total weight on each server `j` over `S₁` equals `x j`. -/
theorem exists_deformed_profile_of_isPatientRateNash {n m : ℕ} (hn : 0 < n)
    {p : StrategyProfile n m} {μ : Fin m → ℝ} (hμ : ∀ u, 0 ≤ μ u) {lam : Fin n → ℝ}
    (hlam : ∀ l, 0 < lam l) (hnash : IsPatientRateNash μ lam p)
    (hf₁ : clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) < 1)
    {x : Fin m → ℝ} (hx0 : ∀ j : Fin m, 0 ≤ x j)
    (hxsum : ∑ j : Fin m, x j = (nextBottleneckSet p μ lam ∅ Finset.univ).card) :
    ∃ p'' : StrategyProfile n m,
      clearRatio p'' μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) ≤
        clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) ∧
      ∀ j : Fin m, ∑ r ∈ nextBottleneckSet p μ lam ∅ Finset.univ, (p'' r).weights j = x j := by
  set S₁ := nextBottleneckSet p μ lam ∅ Finset.univ; set s := (levelBlocks p μ lam).length
  have hback : ∀ d : ℕ, d ≤ s →
      ∃ p' : StrategyProfile n m, DeformState p μ lam x (levelPrefixUnion p μ lam (s - d)) p' := by
    intro d; induction d with
    | zero => exact fun _ ↦ ⟨p, le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl,
        fun _ hj ↦ hj.le, fun _ hj ↦ hj, fun r hr _ _ ↦ by
          rw [Nat.sub_zero, levelPrefixUnion_length, Finset.sdiff_self] at hr
          exact absurd hr (Finset.notMem_empty r)⟩
    | succ d ih =>
      intro hd1; obtain ⟨p₁, hinv₁⟩ := ih (Nat.le_of_succ_le hd1)
      set ℓ := s - (d + 1); have hℓ : ℓ < s := by omega
      have hℓ1 : ℓ + 1 = s - d := by omega
      rw [← hℓ1] at hinv₁
      obtain ⟨p₂, hinv₂, hdone_L⟩ := drain_level hn hμ hlam hnash hf₁ hxsum hℓ _ le_rfl p₁ hinv₁
      refine ⟨p₂, hinv₂.1, hinv₂.2.1, hinv₂.2.2.1, hinv₂.2.2.2.1, hinv₂.2.2.2.2.1,
        fun r hr j hj_over ↦ ?_⟩
      rw [Finset.mem_sdiff] at hr; by_cases hr_pref : r ∈ levelPrefixUnion p μ lam (ℓ + 1)
      · rw [levelPrefixUnion_succ p μ lam hℓ] at hr_pref
        rcases Finset.mem_union.mp hr_pref with hr_ℓ | hr_bi
        · exact absurd hr_ℓ hr.2
        · exact hdone_L r (by rw [levelSets_getElem]; exact hr_bi) j hj_over
      · exact hinv₂.2.2.2.2.2 r (Finset.mem_sdiff.mpr ⟨hr.1, hr_pref⟩) j hj_over
  obtain ⟨p'', hcr'', _, _, _, _, hzero''⟩ := hback s le_rfl
  rw [Nat.sub_self, levelPrefixUnion_zero, Finset.sdiff_empty] at hzero''
  have hle : ∀ j : Fin m, serverLoad S₁ p'' j ≤ x j := fun j ↦ by_contra fun hlt ↦
    absurd (Finset.sum_eq_zero fun r hr ↦ hzero'' r hr j (not_le.mp hlt))
      (ne_of_gt (lt_of_le_of_lt (hx0 j) (not_le.mp hlt)))
  refine ⟨p'', hcr'', fun j ↦ ?_⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ sub_nonneg.mpr (hle u)).mp
    (by rw [Finset.sum_sub_distrib, hxsum, serverLoad_sum, sub_self]) j (Finset.mem_univ j)
  dsimp [serverLoad] at h0; linarith

private lemma card_filter_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ j.1 < k).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  exact Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun a _ b _ h ↦ Fin.ext h) fun t ht ↦ ⟨⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩

private lemma arrivalSum_le_arrivalPrefixSum {n : ℕ} {lam : Fin n → ℝ} (hanti : Antitone lam)
    (S : Finset (Fin n)) : arrivalSum lam S ≤ arrivalPrefixSum lam S.card := by
  classical
  set k := S.card; set P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  have hP_card : P.card = k := card_filter_lt (by simpa [k] using Finset.card_le_univ S)
  have hdiff_card : (S \ P).card = (P \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S P
    have h2 := Finset.card_sdiff_add_card_inter P S; rw [Finset.inter_comm] at h2; omega
  rw [arrivalSum_apply, arrivalPrefixSum_apply,
    ← Finset.sum_sdiff (Finset.inter_subset_left : S ∩ P ⊆ S),
    ← Finset.sum_sdiff (Finset.inter_subset_left : P ∩ S ⊆ P)]
  simp only [Finset.inter_comm P S, Finset.sdiff_inter_self_left, Finset.sdiff_inter_self_right]
  refine add_le_add ?_ le_rfl
  by_cases hne : (S \ P).Nonempty
  · obtain ⟨a, ha⟩ : (P \ S).Nonempty := Finset.card_pos.mp (hdiff_card ▸ hne.card_pos)
    have hk_pos : 0 < k := Nat.zero_lt_of_lt (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
    have hkn : k ≤ n := by simpa [k] using Finset.card_le_univ S
    let i₀ : Fin n := ⟨k - 1, by omega⟩
    have hle_b : ∑ b ∈ S \ P, lam b ≤ (S \ P).card • lam i₀ :=
      Finset.sum_le_card_nsmul _ _ _ fun b hb ↦ hanti (by
        have hnb : ¬ b.1 < k := fun h ↦
          (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
        change k - 1 ≤ b.1; omega)
    have hge_a : (P \ S).card • lam i₀ ≤ ∑ a ∈ P \ S, lam a :=
      Finset.card_nsmul_le_sum _ _ _ fun a ha ↦ hanti (by
        have hlt : a.1 < k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
        change a.1 ≤ k - 1; omega)
    rw [hdiff_card] at hle_b; exact hle_b.trans hge_a
  · have hSe : S \ P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hPe : P \ S = ∅ := Finset.card_eq_zero.mp (by rw [← hdiff_card, hSe, Finset.card_empty])
    rw [hSe, hPe]

theorem kSymmetricRatio_le_clearRatio_of_deform {n m : ℕ} {p'' : StrategyProfile n m}
    {μ : Fin m → ℝ} (hμ : ∀ j, 0 ≤ μ j) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (hanti : Antitone lam) {S₁ : Finset (Fin n)} (hS₁ : S₁.Nonempty) {x : Fin m → ℝ}
    (hload : ∀ j : Fin m, ∑ r ∈ S₁, (p'' r).weights j = x j) :
    kSymmetricRatio μ lam S₁.card x ≤ clearRatio p'' μ lam ∅ S₁ := by
  have hk_real : (0 : ℝ) < S₁.card := Nat.cast_pos.mpr hS₁.card_pos
  have hnum : ∑ j : Fin m, μ j * (1 - (1 - x j / (S₁.card : ℝ)) ^ S₁.card) ≤
      expectedCleared p'' μ ∅ S₁ := by
    rw [expectedCleared_apply]; refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Finset.prod_empty, mul_one]
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (hμ j)
    have hgm := Real.geom_mean_le_arith_mean_weighted S₁ (fun _ ↦ (1 : ℝ) / S₁.card)
      (fun r ↦ 1 - (p'' r).weights j) (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, hk_real.ne']) (fun r _ ↦ one_sub_strategy_nonneg p'' r j)
    rw [show ∑ r ∈ S₁, (1 : ℝ) / S₁.card * (1 - (p'' r).weights j) = 1 - x j / S₁.card by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        hload j]; field_simp [hk_real.ne']] at hgm
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun r _ ↦
      Real.rpow_nonneg (one_sub_strategy_nonneg p'' r j) _) hgm S₁.card
    rwa [show (∏ r ∈ S₁, (1 - (p'' r).weights j) ^ ((1 : ℝ) / S₁.card)) ^ S₁.card =
        ∏ r ∈ S₁, (1 - (p'' r).weights j) by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun r _ ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (one_sub_strategy_nonneg p'' r j)]
        simp [hk_real.ne']] at hpow
  rw [kSymmetricRatio_apply, clearRatio_apply]
  exact div_le_div₀ (expectedCleared_nonneg p'' hμ ∅ S₁) hnum (arrivalSum_pos hlam hS₁)
    (arrivalSum_le_arrivalPrefixSum hanti S₁)

/-- **Theorem (Theorem 5.1)**: For `0 < n`, `0 < m`, valid system parameters `(μ, lam)`, and
any pure Nash equilibrium `p`, the clearance ratio of `S₁ = nextBottleneckSet p μ lam ∅ Finset.univ`
is at least `ebound1RHS μ lam`. -/
theorem clearRatio_nextBottleneckSet_ge_ebound1RHS {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {p : StrategyProfile n m} (hnash : IsPatientRateNash μ lam p) :
    ebound1RHS μ lam ≤ clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) := by
  set S₁ := nextBottleneckSet p μ lam ∅ Finset.univ
  by_cases hf₁ : 1 ≤ clearRatio p μ lam ∅ S₁
  · exact (ebound1RHS_le_one μ lam).trans hf₁
  · push Not at hf₁
    have hS₁ := nextBottleneckSet_nonempty p μ lam ∅ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨x₀, hx₀_mem, hx₀_max, _⟩ := exists_isMaxOn_kSymmetricRatio hm μ lam S₁.card
    rcases mem_kSymmetricSet_iff.mp hx₀_mem with ⟨hx₀_nn, hx₀_sum⟩
    obtain ⟨p'', hcr_le, hload⟩ := exists_deformed_profile_of_isPatientRateNash hn
      hvalid.μ_nonneg hvalid.lam_pos hnash hf₁ hx₀_nn hx₀_sum
    exact (ebound1RHS_le_kSymmetricMax μ lam hS₁.card_pos
      (by simpa using Finset.card_le_univ S₁)).trans (hx₀_max.symm ▸
      (kSymmetricRatio_le_clearRatio_of_deform hvalid.μ_nonneg hvalid.lam_pos hvalid.antitone_lam
        hS₁ hload).trans hcr_le)

/-! ### Sharp `e / (e - 1)` bicriteria stability (Corollary 5.2) -/

private lemma one_sub_inv_pow_lt_exp_neg_one {t : ℕ} (ht : 0 < t) :
    (1 - (t : ℝ)⁻¹) ^ t < Real.exp (-1) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hpow := pow_lt_pow_left₀ (Real.one_sub_lt_exp_neg (inv_ne_zero ht_pos.ne'))
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast ht))) ht.ne'
  rw [← Real.exp_nat_mul] at hpow; simpa [mul_neg, ht_pos.ne'] using hpow

private lemma one_lt_kSymmetricMax_of_e_majorizes {n m : ℕ} (hm : 0 < m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hmaj : (Real.exp 1 / (Real.exp 1 - 1)) * arrivalPrefixSum lam k ≤ serverPrefixSum μ k) :
    1 < kSymmetricMax μ lam k := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hk1.trans hkn)
  have har_pos : 0 < arrivalPrefixSum lam k := by
    rw [arrivalPrefixSum_apply]; exact Finset.sum_pos (fun i _ ↦ hvalid.lam_pos i)
      ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
  have hexp_gt1 : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_two]
  have hsrv_pos : 0 < serverPrefixSum μ k :=
    (mul_pos (div_pos (Real.exp_pos 1) (by linarith)) har_pos).trans_le hmaj
  have h1_sub_exp : 1 - Real.exp (-1) = (Real.exp 1 - 1) / Real.exp 1 := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
  have har_le_srv : arrivalPrefixSum lam k ≤ serverPrefixSum μ k * (1 - Real.exp (-1)) := by
    rw [h1_sub_exp, mul_div_assoc', le_div_iff₀ (Real.exp_pos 1)]
    have h := (mul_le_mul_iff_of_pos_right (by linarith : 0 < Real.exp 1 - 1)).mpr hmaj
    rw [mul_right_comm, div_mul_cancel₀ _ (by linarith : Real.exp 1 - 1 ≠ 0)] at h; linarith
  have hmain : ∃ x ∈ kSymmetricSet m k, ∃ r < Real.exp (-1),
      ∑ j : Fin m, μ j * (1 - (1 - x j / (k : ℝ)) ^ k) = serverPrefixSum μ k * (1 - r) := by
    by_cases hkm : k ≤ m
    · refine ⟨fun j ↦ if j.1 < k then 1 else 0, mem_kSymmetricSet_iff.mpr
        ⟨fun j ↦ by split_ifs <;> norm_num, by simp [card_filter_lt hkm]⟩,
        (1 - (k : ℝ)⁻¹) ^ k, one_sub_inv_pow_lt_exp_neg_one hk1, ?_⟩
      rw [serverPrefixSum_apply, Finset.sum_mul,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.1 < k), add_comm,
        Finset.sum_eq_zero (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]), zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2, one_div]
    · have hmk : m < k := not_le.mp hkm; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      refine ⟨fun _ ↦ (k : ℝ) / m, mem_kSymmetricSet_iff.mpr ⟨fun _ ↦ by positivity, by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hm_pos.ne'⟩, (1 - (m : ℝ)⁻¹) ^ k,
        (pow_le_pow_of_le_one (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hm)))
          (sub_le_self 1 (by positivity)) hmk.le).trans_lt (one_sub_inv_pow_lt_exp_neg_one hm), ?_⟩
      rw [serverPrefixSum_apply, Finset.filter_true_of_mem fun j _ ↦ j.isLt.trans hmk,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show (k : ℝ) / m / (k : ℝ) = (m : ℝ)⁻¹ by
          field_simp [(Nat.cast_pos.mpr hk1).ne', hm_pos.ne']]
  rcases hmain with ⟨x, hx_mem, r, hr, hnum_eq⟩
  exact ((one_lt_div har_pos).mpr (hnum_eq ▸
    har_le_srv.trans_lt (mul_lt_mul_of_pos_left (by linarith) hsrv_pos))).trans_le
    (le_kSymmetricMax hm μ lam k hx_mem)

/-- **Theorem (Corollary 5.2, ratio form)**: under `(e / (e - 1)) * arrivalPrefixSum lam k ≤
serverPrefixSum μ k` for all `1 ≤ k ≤ n`, every pure Nash equilibrium satisfies
`1 ≤ clearRatio p μ lam ∅ S₁`. -/
theorem one_le_clearRatio_of_isPatientRateNash_of_e_majorizes_le {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {p : StrategyProfile n m} (hnash : IsPatientRateNash μ lam p)
    (hmaj : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (Real.exp 1 / (Real.exp 1 - 1)) * arrivalPrefixSum lam k ≤ serverPrefixSum μ k) :
    1 ≤ clearRatio p μ lam ∅ (nextBottleneckSet p μ lam ∅ Finset.univ) := by
  have he1 : 1 ≤ ebound1RHS μ lam := by
    rw [ebound1RHS_def]; split_ifs
    refine le_min le_rfl ((Finset.le_inf'_iff _ _).mpr fun k hk ↦ ?_)
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    exact (one_lt_kSymmetricMax_of_e_majorizes hm hvalid hk1 hkn (hmaj k hk1 hkn)).le
  exact he1.trans (clearRatio_nextBottleneckSet_ge_ebound1RHS hn hm hvalid hnash)

/-- **Theorem (Corollary 5.2, rate form under `≤` majorization)**: every queue has `patientRate = 0`
at any pure Nash equilibrium when `(e / (e - 1)) * arrivalPrefixSum lam k ≤ serverPrefixSum μ k`
for all `1 ≤ k ≤ n`. -/
theorem patientRate_eq_zero_of_isPatientRateNash_of_e_majorizes_le {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {p : StrategyProfile n m} (hnash : IsPatientRateNash μ lam p)
    (hmaj : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (Real.exp 1 / (Real.exp 1 - 1)) * arrivalPrefixSum lam k ≤ serverPrefixSum μ k) :
    ∀ i : Fin n, patientRate p μ lam i = 0 := by
  have h1 := one_le_clearRatio_of_isPatientRateNash_of_e_majorizes_le hn hm hvalid hnash hmaj
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [clearRatio_nextBottleneckSet_eq_minClearRatio p hvalid.μ_nonneg hvalid.lam_pos ∅ huniv] at h1
  intro i; rw [patientRate_apply]
  exact algRate_of_forall_one_le p μ lam ∅ Finset.univ
    (fun T hT hTu ↦ h1.trans (minClearRatio_le p μ lam ∅ Finset.univ huniv hT hTu)) i

/-- **Theorem (Corollary 5.2, strict majorization)**: every queue has `patientRate = 0` at any pure
Nash equilibrium when `(e / (e - 1)) * arrivalPrefixSum lam k < serverPrefixSum μ k` for all
`1 ≤ k ≤ n`. -/
theorem patientRate_eq_zero_of_isPatientRateNash_of_e_majorizes {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    {p : StrategyProfile n m} (hnash : IsPatientRateNash μ lam p)
    (hmaj : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (Real.exp 1 / (Real.exp 1 - 1)) * arrivalPrefixSum lam k < serverPrefixSum μ k) :
    ∀ i : Fin n, patientRate p μ lam i = 0 :=
  patientRate_eq_zero_of_isPatientRateNash_of_e_majorizes_le hn hm hvalid hnash
    fun k hk1 hkn ↦ (hmaj k hk1 hkn).le

/-- Every unstable scale factor of a nonempty valid centrally feasible system is at most
`e / (e - 1)`. -/
theorem le_exp_div_of_mem_instanceUnstableScales {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {μ : Fin m → ℝ} {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam)
    (hfeas : IsCentrallyFeasible μ lam) {α : ℝ} (hα : α ∈ instanceUnstableScales μ lam) :
    α ≤ Real.exp 1 / (Real.exp 1 - 1) := by
  rcases mem_instanceUnstableScales.mp hα with ⟨hα1, p, hnash, i, hrate⟩
  by_contra hlt; have hgt := not_le.mp hlt; have hα_pos : 0 < α := by linarith
  have hvalid_α : IsValidSystemParams μ (scaledArrival α lam) := isValidSystemParams_iff.mpr
    ⟨fun l ↦ ⟨by rw [scaledArrival_apply]; exact mul_pos (inv_pos.mpr hα_pos) (hvalid.lam_pos l),
        by rw [scaledArrival_apply]; exact (mul_le_of_le_one_left (hvalid.lam_pos l).le
          (inv_le_one_of_one_le₀ hα1)).trans_lt (hvalid.lam_lt_one l)⟩,
      fun _ _ hab ↦ by simpa [scaledArrival_apply] using
        mul_le_mul_of_nonneg_left (hvalid.antitone_lam hab) (inv_pos.mpr hα_pos).le,
      fun j ↦ ⟨hvalid.μ_nonneg j, hvalid.μ_le_one j⟩, hvalid.antitone_μ⟩
  have hmaj : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (Real.exp 1 / (Real.exp 1 - 1)) * arrivalPrefixSum (scaledArrival α lam) k <
        serverPrefixSum μ k := fun k hk1 hkn ↦ by
    have har_pos : 0 < arrivalPrefixSum lam k := by
      rw [arrivalPrefixSum_apply]; exact Finset.sum_pos (fun l _ ↦ hvalid.lam_pos l)
        ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
    have hmul_lt : (Real.exp 1 / (Real.exp 1 - 1)) * α⁻¹ < 1 := by
      rwa [← div_eq_mul_inv, div_lt_one hα_pos]
    rw [show arrivalPrefixSum (scaledArrival α lam) k = α⁻¹ * arrivalPrefixSum lam k by
      simp [arrivalPrefixSum_apply, Finset.mul_sum], ← mul_assoc]
    exact ((mul_lt_mul_of_pos_right hmul_lt har_pos).trans_eq (one_mul _)).trans
      (isCentrallyFeasible_iff.mp hfeas k hk1 hkn)
  linarith [patientRate_eq_zero_of_isPatientRateNash_of_e_majorizes hn hm hvalid_α hnash hmaj i]

/-- Instance Price of Anarchy upper bound `instancePoA μ lam ≤ e / (e - 1)` for every nonempty
valid centrally feasible system `(μ, lam)`. -/
theorem instancePoA_le_exp_div {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {μ : Fin m → ℝ}
    {lam : Fin n → ℝ} (hvalid : IsValidSystemParams μ lam) (hfeas : IsCentrallyFeasible μ lam) :
    instancePoA μ lam ≤ Real.exp 1 / (Real.exp 1 - 1) := by
  have hge1 : 1 ≤ Real.exp 1 / (Real.exp 1 - 1) := by
    have := Real.exp_one_gt_two; rw [le_div_iff₀ (by linarith)]; linarith
  rw [instancePoA_def]
  exact csSup_le (Set.insert_nonempty 1 _) fun α hα ↦ hα.elim (fun h ↦ h.symm ▸ hge1)
    fun h ↦ le_exp_div_of_mem_instanceUnstableScales hn hm hvalid hfeas h

/-! ### Symmetric uniform Nash tightness and exact Price of Anarchy `e / (e - 1)` -/

/-- Uniform distribution `(1 / n, ..., 1 / n)` over `n` servers (`0 < n`). -/
noncomputable def uniformSimplex (n : ℕ) (hn : 0 < n) : Convexity.StdSimplex ℝ (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ (n : ℝ)⁻¹)
  nonneg _ := by simp
  total := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp [hn.ne']

@[simp] theorem uniformSimplex_weights (n : ℕ) (hn : 0 < n) (j : Fin n) :
    (uniformSimplex n hn).weights j = (n : ℝ)⁻¹ := by simp [uniformSimplex]

/-- Symmetric strategy profile in which all `n` queues play `uniformSimplex n hn`. -/
noncomputable def uniformProfile (n : ℕ) (hn : 0 < n) : StrategyProfile n n :=
  fun _ ↦ uniformSimplex n hn

theorem uniformProfile_def (n : ℕ) (hn : 0 < n) :
    uniformProfile n hn = fun _ ↦ uniformSimplex n hn := by rfl

@[simp] theorem uniformProfile_weights (n : ℕ) (hn : 0 < n) (i j : Fin n) :
    (uniformProfile n hn i).weights j = (n : ℝ)⁻¹ := by simp [uniformProfile]

theorem expectedCleared_update_uniformProfile {n : ℕ} (hn : 0 < n) (i : Fin n)
    (q : Convexity.StdSimplex ℝ (Fin n)) (T : Finset (Fin n)) :
    expectedCleared (Function.update (uniformProfile n hn) i q) (fun _ ↦ 1) ∅ T =
      (n : ℝ) * (1 - (1 - (n : ℝ)⁻¹) ^ T.card) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [expectedCleared_apply]
  by_cases hiT : i ∈ T
  · have hprod : ∀ j : Fin n, ∏ r ∈ T,
        (1 - (Function.update (uniformProfile n hn) i q r).weights j) =
          (1 - q.weights j) * (1 - (n : ℝ)⁻¹) ^ (T.card - 1) := fun j ↦ by
      rw [prod_one_sub_update_mem _ i q hiT j,
        Finset.prod_congr rfl fun _ _ ↦ by rw [uniformProfile_weights], Finset.prod_const,
        Finset.card_erase_of_mem hiT]
    simp_rw [Finset.prod_empty, mul_one, one_mul, hprod, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, q.total_of_fintype]
    conv_rhs => rw [← Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hiT⟩), pow_succ]
    field_simp [hn_ne]
  · simp_rw [Finset.prod_empty, mul_one, one_mul, prod_one_sub_update_notMem _ i q hiT,
      uniformProfile_weights, Finset.prod_const]
    simp; ring

theorem clearRatio_update_uniformProfile_eq {n : ℕ} (hn : 0 < n) (i : Fin n)
    (q : Convexity.StdSimplex ℝ (Fin n)) (lam' : Fin n → ℝ) (T : Finset (Fin n)) :
    clearRatio (Function.update (uniformProfile n hn) i q) (fun _ ↦ 1) lam' ∅ T =
      clearRatio (uniformProfile n hn) (fun _ ↦ 1) lam' ∅ T := by
  rw [clearRatio_apply, clearRatio_apply, expectedCleared_update_uniformProfile hn i q T]
  conv_rhs => rw [← Function.update_eq_self i (uniformProfile n hn),
    expectedCleared_update_uniformProfile hn i (uniformProfile n hn i) T]

private lemma mul_pow_one_sub_le_one_sub_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ k : ℕ, (k : ℝ) * r ^ k * (1 - r) ≤ 1 - r ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := mul_pow_one_sub_le_one_sub_pow hr0 hr1 k
    have hsq : 0 ≤ (k + 1 : ℝ) * r ^ k * (1 - r) ^ 2 := by positivity
    rw [pow_succ, Nat.cast_add, Nat.cast_one]; nlinarith

private lemma one_sub_pow_div_antitone {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ {k n : ℕ}, 1 ≤ k → k ≤ n → (k : ℝ) * (1 - r ^ n) ≤ (n : ℝ) * (1 - r ^ k) := by
  intro k n hk hkn; induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.of_le_succ hkn with hle | rfl
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hk hle)
      have hstep : (n : ℝ) * (1 - r ^ (n + 1)) ≤ ((n : ℝ) + 1) * (1 - r ^ n) := by
        have := mul_pow_one_sub_le_one_sub_pow hr0 hr1 n; rw [pow_succ]; linarith
      have h1 := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg k)
      have h2 := mul_le_mul_of_nonneg_right (ih hle) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      rw [Nat.cast_add, Nat.cast_one]; exact le_of_mul_le_mul_left (by linarith) hn_pos
    · simp

theorem clearRatio_uniformProfile_univ_le {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    {T : Finset (Fin n)} (hT : T.Nonempty) :
    clearRatio (uniformProfile n hn) (fun _ ↦ 1) (fun _ ↦ c) ∅ Finset.univ ≤
      clearRatio (uniformProfile n hn) (fun _ ↦ 1) (fun _ ↦ c) ∅ T := by
  have hmem : ∀ A : Finset (Fin n), expectedCleared (uniformProfile n hn) (fun _ ↦ 1) ∅ A =
      (n : ℝ) * (1 - (1 - (n : ℝ)⁻¹) ^ A.card) := fun A ↦ by
    simpa [Function.update_eq_self] using
      expectedCleared_update_uniformProfile hn ⟨0, hn⟩ (uniformProfile n hn ⟨0, hn⟩) A
  rw [clearRatio_apply, clearRatio_apply, hmem, hmem]
  simp only [arrivalSum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hc)
    (mul_pos (Nat.cast_pos.mpr hT.card_pos) hc)]
  have hineq := one_sub_pow_div_antitone (r := 1 - (n : ℝ)⁻¹)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hn))) (sub_le_self 1 (by positivity))
    hT.card_pos (by simpa using Finset.card_le_univ T)
  nlinarith [mul_pos (Nat.cast_pos.mpr hn) hc]

theorem isPatientRateNash_uniformProfile {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    IsPatientRateNash (fun _ : Fin n ↦ 1) (fun _ : Fin n ↦ c) (uniformProfile n hn) := by
  rw [isPatientRateNash_iff]; intro i q
  set p := uniformProfile n hn; set μ : Fin n → ℝ := fun _ ↦ 1
  set lam' : Fin n → ℝ := fun _ ↦ c; set p' := Function.update p i q
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  by_cases hf1 : 1 ≤ clearRatio p μ lam' ∅ Finset.univ
  · rw [patientRate_apply, algRate_of_forall_one_le p μ lam' ∅ Finset.univ
      (fun T hT _ ↦ hf1.trans (clearRatio_uniformProfile_univ_le hn hc hT)) i]
    exact patientRate_nonneg p' μ lam' i
  · push Not at hf1
    have hrate : ∀ r : StrategyProfile n n,
        (∀ T : Finset (Fin n), T.Nonempty → clearRatio r μ lam' ∅ T = clearRatio p μ lam' ∅ T) →
        patientRate r μ lam' i = 1 - clearRatio p μ lam' ∅ Finset.univ := fun r hr ↦ by
      have hnot : ¬ ∀ T : Finset (Fin n), T.Nonempty → T ⊆ Finset.univ →
          1 ≤ clearRatio r μ lam' ∅ T :=
        fun hge ↦ by linarith [hr Finset.univ huniv ▸ hge Finset.univ huniv le_rfl]
      have hnb : nextBottleneckSet r μ lam' ∅ Finset.univ = Finset.univ :=
        Finset.Subset.antisymm (Finset.subset_univ _) (subset_nextBottleneckSet_of_isRatioMinimizer
          ((isRatioMinimizer_iff).mpr ⟨huniv, le_rfl, fun T hT _ ↦ by
            rw [hr Finset.univ huniv, hr T hT]; exact clearRatio_uniformProfile_univ_le hn hc hT⟩))
      rw [patientRate_apply, algRate_of_not_forall_one_le r μ lam' ∅ huniv hnot, hnb,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h, hr Finset.univ huniv]
      exact max_eq_right (sub_nonneg.mpr hf1.le)
    rw [hrate p fun _ _ ↦ rfl, hrate p' fun T _ ↦ clearRatio_update_uniformProfile_eq hn i q lam' T]

theorem mem_globalUnstableScales_of_lt_exp_div {α : ℝ} (hα1 : 1 ≤ α)
    (hα_lt : α < Real.exp 1 / (Real.exp 1 - 1)) : α ∈ globalUnstableScales := by
  have hα_pos : 0 < α := by linarith
  have h1_sub_exp : 1 - Real.exp (-1) = (Real.exp 1 - 1) / Real.exp 1 := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
  set L : ℝ := α * (1 - Real.exp (-1)); set c : ℝ := (L + 1) / 2
  have hL_lt1 : L < 1 := by
    have := Real.exp_one_gt_two
    have hlt := mul_lt_mul_of_pos_right hα_lt
      (div_pos (by linarith : 0 < Real.exp 1 - 1) (Real.exp_pos 1))
    rw [div_mul_div_cancel₀ (by linarith : Real.exp 1 - 1 ≠ 0),
      div_self (Real.exp_pos 1).ne'] at hlt
    simpa [L, h1_sub_exp] using hlt
  have hL_pos : 0 < L := mul_pos hα_pos (sub_pos.mpr <| Real.exp_lt_one_iff.mpr (by norm_num))
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_lt1 : c < 1 := by dsimp [c]; linarith
  have htend : Tendsto (fun n : ℕ ↦ α * (1 - (1 - (n : ℝ)⁻¹) ^ n)) atTop (𝓝 L) := by
    have h0 := Real.tendsto_one_add_div_pow_exp (-1)
    rw [show (fun n : ℕ ↦ (1 + (-1 : ℝ) / n) ^ n) = (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) ^ n) from
      funext fun n ↦ by congr 1; ring] at h0
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
  rcases Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htend) (c - L) (by dsimp [c]; linarith)) with ⟨N, hN⟩
  set n := max N 1; have hn : 0 < n := by omega
  have hα_prod_lt_c : α * (1 - (1 - (n : ℝ)⁻¹) ^ n) < c := by
    have hb := hN n (le_max_left N 1); rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).2]
  let μ : Fin n → ℝ := fun _ ↦ 1; let lam : Fin n → ℝ := fun _ ↦ c
  have hvalid : IsValidSystemParams μ lam := isValidSystemParams_iff.mpr
    ⟨fun _ ↦ ⟨hc_pos, hc_lt1⟩, fun _ _ _ ↦ le_rfl,
      fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ _ ↦ le_rfl⟩
  have hfeas : IsCentrallyFeasible μ lam := isCentrallyFeasible_iff.mpr fun k hk1 _ ↦ by
    simp only [arrivalPrefixSum_apply, serverPrefixSum_apply, lam, μ, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    refine mul_lt_of_lt_one_right (Nat.cast_pos.mpr (Finset.card_pos.mpr ?_)) hc_lt1
    exact ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
  have hlam_scaled : scaledArrival α lam = fun _ ↦ α⁻¹ * c := by ext l; simp [lam]
  have hscaled_pos : 0 < α⁻¹ * c := mul_pos (inv_pos.mpr hα_pos) hc_pos
  have hcr_lt1 : clearRatio (uniformProfile n hn) μ (scaledArrival α lam) ∅ Finset.univ < 1 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [clearRatio_apply, show expectedCleared (uniformProfile n hn) μ ∅ Finset.univ =
        (n : ℝ) * (1 - (1 - (n : ℝ)⁻¹) ^ n) by
      simpa [μ, Function.update_eq_self] using expectedCleared_update_uniformProfile hn ⟨0, hn⟩
        (uniformProfile n hn ⟨0, hn⟩) Finset.univ,
      arrivalSum_apply, hlam_scaled, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, div_lt_one (mul_pos hn_pos hscaled_pos)]
    have h1 := mul_lt_mul_of_pos_left hα_prod_lt_c (inv_pos.mpr hα_pos)
    rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at h1
    exact mul_lt_mul_of_pos_left h1 hn_pos
  have hrate_pos : 0 < patientRate (uniformProfile n hn) μ (scaledArrival α lam) ⟨0, hn⟩ := by
    rw [patientRate_apply, algRate_of_not_forall_one_le _ _ _ ∅ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun hge ↦ by linarith [hge Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ le_rfl]),
      Finset.Subset.antisymm (Finset.subset_univ _) (subset_nextBottleneckSet_of_isRatioMinimizer
        ((isRatioMinimizer_iff).mpr ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩, le_rfl, fun T hT _ ↦ by
          rw [hlam_scaled]; exact clearRatio_uniformProfile_univ_le hn hscaled_pos hT⟩)),
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
    exact lt_max_of_lt_right (sub_pos.mpr hcr_lt1)
  exact mem_globalUnstableScales.mpr ⟨hα1, n, n, μ, lam, hn, hn, hvalid, hfeas,
    mem_instanceUnstableScales.mpr ⟨hα1, uniformProfile n hn,
      by rw [hlam_scaled]; exact isPatientRateNash_uniformProfile hn hscaled_pos, ⟨0, hn⟩,
      hrate_pos⟩⟩

/-- **Exact Global Price of Anarchy**: `patientQueuingPoA = Real.exp 1 / (Real.exp 1 - 1)`. -/
theorem patientQueuingPoA_eq : patientQueuingPoA = Real.exp 1 / (Real.exp 1 - 1) := by
  have hgt1 : 1 < Real.exp 1 / (Real.exp 1 - 1) := by
    have := Real.exp_one_gt_two; rw [lt_div_iff₀ (by linarith)]; linarith
  rw [patientQueuingPoA_def]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨1, mem_globalUnstableScales_of_lt_exp_div le_rfl hgt1⟩ (fun α hα ↦ ?_) fun w hw ↦ ?_
  · rcases mem_globalUnstableScales.mp hα with ⟨_, n, m, μ, lam, hn, hm, hv, hf, hi⟩
    exact le_exp_div_of_mem_instanceUnstableScales hn hm hv hf hi
  · set α := (max 1 w + Real.exp 1 / (Real.exp 1 - 1)) / 2
    exact ⟨α, mem_globalUnstableScales_of_lt_exp_div
      (by dsimp [α]; linarith [le_max_left 1 w, max_lt hgt1 hw])
      (by dsimp [α]; linarith [max_lt hgt1 hw]),
      by dsimp [α]; linarith [le_max_right 1 w, max_lt hgt1 hw]⟩

end Papers.arxiv_2011_10205
