module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification in the stochastic block model with an unknown number of classes",
   arXiv:2005.01362 (arXiv:2005.01362v1), https://arxiv.org/abs/2005.01362. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2005_01362.PairDiscrepancy

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat

/-!
# Within-Block Pair Bounds, SBM Posterior Mass, and Hellinger Posterior Bounds

This module formalizes the cross-level vertex-pair discrepancy lower bound and tightness witness
from Appendix B, the stochastic block model posterior distribution wrapper, and the finite-sample
expected posterior Hellinger bound from Section 2 of van Waaij and Kleijn (`arXiv:2005.01362v1`)
under standard Lean axioms:

1. **Within-block vertex pairs and cross-level discrepancy lower bound**: `samePartPairs`, set
   difference identities `sameToDiffPairs_eq_sdiff` and `diffToSamePairs_eq_sdiff`, exact count
   `two_mul_card_samePartPairs`, extremal bounds `card_samePartPairs_bounds`, cross-level lower
   bound `card_sameToDiff_union_diffToSame_ge`, ordering consequence
   `maxClassSize_max_le_minClassSize_min_of_isOrdered`, and tightness witness
   `exists_tight_sameToDiff_union_diffToSame`.
2. **Stochastic block model posterior mass**: `sbmPosterior` wrapping `posteriorMass` and
   `sbmLikelihood`, interval bounds, monotonicity, finite additivity, strict positivity
   `sbmPosterior_pos`, and support complement identities `sbmPosterior_compl_eq_sdiff_thetaTotal`
   and `sbmPosterior_add_sdiff_thetaTotal_eq_one`.
3. **Expected posterior contraction via pairwise Hellinger affinity**: finite-sum bound
   `sum_max_one_le_two_mul_max` and expected posterior bounds
   `integral_sbmPosterior_le_of_nat_discrepancy_ge`,
   `integral_sbmPosterior_le_of_nonneg_discrepancy_ge`, and
   `integral_sbmPosterior_le_of_discrepancy_ge`.

## Main declarations

- `Papers.arxiv_2005_01362.samePartPairs`,
  `Papers.arxiv_2005_01362.two_mul_card_samePartPairs`,
  `Papers.arxiv_2005_01362.card_samePartPairs_bounds`,
  `Papers.arxiv_2005_01362.card_sameToDiff_union_diffToSame_ge`,
  `Papers.arxiv_2005_01362.maxClassSize_max_le_minClassSize_min_of_isOrdered`,
  `Papers.arxiv_2005_01362.exists_tight_sameToDiff_union_diffToSame`.
- `Papers.arxiv_2005_01362.sbmPosterior`,
  `Papers.arxiv_2005_01362.sbmPosterior_pos`,
  `Papers.arxiv_2005_01362.sbmPosterior_compl_eq_sdiff_thetaTotal`,
  `Papers.arxiv_2005_01362.sbmPosterior_add_sdiff_thetaTotal_eq_one`,
  `Papers.arxiv_2005_01362.sbmPosterior_thetaTotal_eq_one`.
- `Papers.arxiv_2005_01362.sum_max_one_le_two_mul_max`,
  `Papers.arxiv_2005_01362.integral_sbmPosterior_le_of_nat_discrepancy_ge`,
  `Papers.arxiv_2005_01362.integral_sbmPosterior_le_of_nonneg_discrepancy_ge`,
  `Papers.arxiv_2005_01362.integral_sbmPosterior_le_of_discrepancy_ge`.

## Source correspondence

- `hierarchicalprior.tex`: Section 2 (Assumption 2.4, Proposition 2.5, Equation (3)), Appendix A
  (Equation (24)), and Appendix B.1 (Lemma B.2, Remark B.3).
-/

public section

namespace Papers.arxiv_2005_01362

open Finset MeasureTheory ProbabilityTheory Set SimpleGraph

/-! ### 1. Within-block pair counts and cross-level discrepancy lower bound -/

section WithinBlockPairs

/-- Unordered non-diagonal pairs of vertices belonging to the same block of `P`. -/
noncomputable def samePartPairs {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Sym2 (Fin n)) := by
  classical
  exact ((SimpleGraph.nonDiagSym2Finset (Fin n)).filter fun e ↦
    Sym2.lift ⟨fun u v ↦ P.part u = P.part v, fun _ _ ↦ propext eq_comm⟩ e)

/-- Definitional unfolding of `samePartPairs`. -/
theorem samePartPairs_def {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    samePartPairs P = (by classical
      exact ((SimpleGraph.nonDiagSym2Finset (Fin n)).filter fun e ↦
        Sym2.lift ⟨fun u v ↦ P.part u = P.part v, fun _ _ ↦ propext eq_comm⟩ e)) := by
  rfl

/-- Membership characterization for `samePartPairs`. -/
@[simp]
theorem mem_samePartPairs_iff {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {u v : Fin n} :
    s(u, v) ∈ samePartPairs P ↔ u ≠ v ∧ P.part u = P.part v := by
  classical
  simp only [samePartPairs, Finset.mem_filter, SimpleGraph.mem_nonDiagSym2Finset_iff,
    Sym2.mk_isDiag_iff, Sym2.lift_mk]

/-- `sameToDiffPairs P₀ P` equals the set difference `samePartPairs P₀ \ samePartPairs P`. -/
theorem sameToDiffPairs_eq_sdiff {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) :
    sameToDiffPairs P₀ P = samePartPairs P₀ \ samePartPairs P := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_sdiff, mem_sameToDiffPairs_iff, mem_samePartPairs_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun h ↦ h3 h.2⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun h ↦ h3 ⟨h1, h⟩⟩⟩

/-- `diffToSamePairs P₀ P` equals the set difference `samePartPairs P \ samePartPairs P₀`. -/
theorem diffToSamePairs_eq_sdiff {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) :
    diffToSamePairs P₀ P = samePartPairs P \ samePartPairs P₀ := by
  rw [← sameToDiffPairs_swap, sameToDiffPairs_eq_sdiff]

/-- Twice the number of within-block vertex pairs equals $\sum_{C \in P} |C|(|C| - 1)$. -/
theorem two_mul_card_samePartPairs {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    2 * (samePartPairs P).card = ∑ C ∈ P.parts, C.card * (C.card - 1) := by
  classical
  have hpart : samePartPairs P = P.parts.biUnion fun C ↦
      (C.offDiag).image fun uv ↦ s(uv.1, uv.2) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_samePartPairs_iff, Finset.mem_biUnion, Finset.mem_image, Finset.mem_offDiag,
      Prod.exists]
    constructor
    · rintro ⟨huv, heq⟩
      refine ⟨P.part u, P.part_mem.2 (Finset.mem_univ u), u, v,
        ⟨P.mem_part (Finset.mem_univ u), heq ▸ P.mem_part (Finset.mem_univ v), huv⟩, rfl⟩
    · rintro ⟨C, hC, a, b, ⟨ha, hb, hab⟩, hEq⟩
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hab, (P.part_eq_of_mem hC ha).trans (P.part_eq_of_mem hC hb).symm⟩
      · exact ⟨hab.symm, (P.part_eq_of_mem hC hb).trans (P.part_eq_of_mem hC ha).symm⟩
  have hdisj : (P.parts : Set (Finset (Fin n))).PairwiseDisjoint fun C ↦
      (C.offDiag).image fun uv ↦ s(uv.1, uv.2) := by
    intro C₁ hC₁ C₂ hC₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_image] at he1 he2
    obtain ⟨⟨u₁, v₁⟩, hu1, rfl⟩ := he1
    obtain ⟨⟨u₂, v₂⟩, hu2, hEq⟩ := he2
    rw [Finset.mem_offDiag] at hu1 hu2
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (P.eq_of_mem_parts hC₁ hC₂ hu1.1 hu2.1)
    · exact hne (P.eq_of_mem_parts hC₁ hC₂ hu1.1 hu2.2.1)
  have hcard_each : ∀ C : Finset (Fin n),
      2 * ((C.offDiag).image fun uv ↦ s(uv.1, uv.2)).card = C.card * (C.card - 1) := by
    intro C
    have hfib : (C.offDiag).card =
        ∑ e ∈ (C.offDiag).image fun uv ↦ s(uv.1, uv.2),
          (C.offDiag.filter fun uv ↦ s(uv.1, uv.2) = e).card :=
      Finset.card_eq_sum_card_fiberwise fun _ h ↦ Finset.mem_image_of_mem _ h
    have h2 : ∀ e ∈ (C.offDiag).image fun uv ↦ s(uv.1, uv.2),
        (C.offDiag.filter fun uv ↦ s(uv.1, uv.2) = e).card = 2 := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := he
      have huv' := Finset.mem_offDiag.mp huv
      have heq : C.offDiag.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hEq⟩
          exact Sym2.eq_iff.mp hEq
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨huv'.1, huv'.2.1, huv'.2.2⟩, rfl⟩
          · exact ⟨⟨huv'.2.1, huv'.1, huv'.2.2.symm⟩, Sym2.eq_swap⟩
      rw [heq, Finset.card_pair]
      intro hswap
      exact huv'.2.2 (congrArg Prod.fst hswap)
    rw [Finset.offDiag_card] at hfib
    calc 2 * ((C.offDiag).image fun uv ↦ s(uv.1, uv.2)).card
        = ∑ e ∈ (C.offDiag).image fun uv ↦ s(uv.1, uv.2),
            (C.offDiag.filter fun uv ↦ s(uv.1, uv.2) = e).card := by
          rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
      _ = C.card * C.card - C.card := hfib.symm
      _ = C.card * (C.card - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hpart, Finset.card_biUnion hdisj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun C _ ↦ hcard_each C

/-- Lower and upper bounds on `2 * (samePartPairs P).card` in terms of `minClassSize` and
`maxClassSize` for `P ∈ thetaAtLevel n M ℓ`. -/
theorem card_samePartPairs_bounds {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M)
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P ∈ thetaAtLevel n M ℓ) :
    n * (minClassSize M ℓ hℓ - 1) ≤ 2 * (samePartPairs P).card ∧
      2 * (samePartPairs P).card ≤ n * (maxClassSize M ℓ hℓ - 1) := by
  have hsum : ∑ C ∈ P.parts, C.card = n := by simpa using P.sum_card_parts
  rw [two_mul_card_samePartPairs]
  constructor
  · calc n * (minClassSize M ℓ hℓ - 1) = ∑ C ∈ P.parts, C.card * (minClassSize M ℓ hℓ - 1) := by
          rw [← Finset.sum_mul, hsum]
      _ ≤ ∑ C ∈ P.parts, C.card * (C.card - 1) := by
          refine Finset.sum_le_sum fun C hC ↦ Nat.mul_le_mul_left _ ?_
          exact Nat.sub_le_sub_right (card_part_mem_Icc_of_mem_thetaAtLevel hM hℓ hP hC).1 1
  · calc ∑ C ∈ P.parts, C.card * (C.card - 1)
        ≤ ∑ C ∈ P.parts, C.card * (maxClassSize M ℓ hℓ - 1) := by
          refine Finset.sum_le_sum fun C hC ↦ Nat.mul_le_mul_left _ ?_
          exact Nat.sub_le_sub_right (card_part_mem_Icc_of_mem_thetaAtLevel hM hℓ hP hC).2 1
      _ = n * (maxClassSize M ℓ hℓ - 1) := by rw [← Finset.sum_mul, hsum]

/-- Cross-level lower bound on the number of discrepant vertex pairs: for
`P₀ ∈ thetaAtLevel n M ℓ₀` and `P ∈ thetaAtLevel n M ℓ`,
$\frac{1}{2} n (m_{n, \ell_0 \wedge \ell, \min} - m_{n, \ell_0 \vee \ell, \max}) \le
|D_{1,n} \cup D_{2,n}|$. -/
theorem card_sameToDiff_union_diffToSame_ge {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    {ℓ₀ ℓ : ℕ} (h₀ : ℓ₀ ∈ activeLevels n M) (hℓ : ℓ ∈ activeLevels n M)
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))}
    (hP₀ : P₀ ∈ thetaAtLevel n M ℓ₀) (hP : P ∈ thetaAtLevel n M ℓ) :
    (1 / 2 : ℝ) * (n : ℝ) *
        ((minClassSize M (min ℓ₀ ℓ) (min_mem_activeLevels h₀ hℓ) : ℝ) -
          (maxClassSize M (max ℓ₀ ℓ) (max_mem_activeLevels h₀ hℓ) : ℝ)) ≤
      ((sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card : ℝ) := by
  let hmin := min_mem_activeLevels h₀ hℓ
  let hmax := max_mem_activeLevels h₀ hℓ
  have hb₀ := card_samePartPairs_bounds hM h₀ hP₀
  have hb := card_samePartPairs_bounds hM hℓ hP
  have hm₀ : 1 ≤ minClassSize M ℓ₀ h₀ := one_le_minClassSize hM h₀
  have hm : 1 ≤ minClassSize M ℓ hℓ := one_le_minClassSize hM hℓ
  have hM₀ : 1 ≤ maxClassSize M ℓ₀ h₀ := hm₀.trans (minClassSize_le_maxClassSize hM h₀)
  have hM' : 1 ≤ maxClassSize M ℓ hℓ := hm.trans (minClassSize_le_maxClassSize hM hℓ)
  have hdisj : Disjoint (sameToDiffPairs P₀ P) (diffToSamePairs P₀ P) :=
    disjoint_sameToDiffPairs_diffToSamePairs P₀ P
  have hunion_card : ((sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card : ℝ) =
      ((samePartPairs P₀ \ samePartPairs P).card : ℝ) +
        ((samePartPairs P \ samePartPairs P₀).card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdisj, sameToDiffPairs_eq_sdiff, diffToSamePairs_eq_sdiff,
      Nat.cast_add]
  have hsdiff_sub : ∀ (A B : Finset (Sym2 (Fin n))),
      (A.card : ℝ) - (B.card : ℝ) ≤ ((A \ B).card : ℝ) := by
    intro A B
    have h1 : A.card ≤ (A \ B).card + B.card := by
      calc A.card ≤ (A \ B ∪ B).card := by
            refine Finset.card_le_card ?_
            rw [@Finset.sdiff_union_self_eq_union (Sym2 (Fin n)) _ A B]
            exact Finset.subset_union_left
        _ ≤ (A \ B).card + B.card := Finset.card_union_le _ _
    have : (A.card : ℝ) ≤ ((A \ B).card : ℝ) + (B.card : ℝ) := by exact_mod_cast h1
    linarith
  rcases lt_trichotomy ℓ₀ ℓ with hlt | rfl | hgt
  · have hmin_eq : min ℓ₀ ℓ = ℓ₀ := Nat.min_eq_left hlt.le
    have hmax_eq : max ℓ₀ ℓ = ℓ := Nat.max_eq_right hlt.le
    have hb0_r : (n : ℝ) * ((minClassSize M ℓ₀ h₀ : ℝ) - 1) ≤
        2 * ((samePartPairs P₀).card : ℝ) := by exact_mod_cast hb₀.1
    have hb_r : 2 * ((samePartPairs P).card : ℝ) ≤
        (n : ℝ) * ((maxClassSize M ℓ hℓ : ℝ) - 1) := by exact_mod_cast hb.2
    have hdiff := hsdiff_sub (samePartPairs P₀) (samePartPairs P)
    have hnn : (0 : ℝ) ≤ ((samePartPairs P \ samePartPairs P₀).card : ℝ) := Nat.cast_nonneg _
    have hmin_c : (minClassSize M (min ℓ₀ ℓ) hmin : ℝ) = minClassSize M ℓ₀ h₀ := by congr 2
    have hmax_c : (maxClassSize M (max ℓ₀ ℓ) hmax : ℝ) = maxClassSize M ℓ hℓ := by congr 2
    rw [hunion_card, hmin_c, hmax_c]
    linarith
  · simp only [min_self, max_self]
    have hle : (minClassSize M ℓ₀ h₀ : ℝ) ≤ (maxClassSize M ℓ₀ h₀ : ℝ) := by
      exact_mod_cast minClassSize_le_maxClassSize hM h₀
    have hsub : (1 / 2 : ℝ) * (n : ℝ) *
        ((minClassSize M ℓ₀ h₀ : ℝ) - (maxClassSize M ℓ₀ h₀ : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (sub_nonpos.mpr hle)
    exact hsub.trans (Nat.cast_nonneg _)
  · have hmin_eq : min ℓ₀ ℓ = ℓ := Nat.min_eq_right hgt.le
    have hmax_eq : max ℓ₀ ℓ = ℓ₀ := Nat.max_eq_left hgt.le
    have hb_r : (n : ℝ) * ((minClassSize M ℓ hℓ : ℝ) - 1) ≤
        2 * ((samePartPairs P).card : ℝ) := by exact_mod_cast hb.1
    have hb0_r : 2 * ((samePartPairs P₀).card : ℝ) ≤
        (n : ℝ) * ((maxClassSize M ℓ₀ h₀ : ℝ) - 1) := by exact_mod_cast hb₀.2
    have hdiff := hsdiff_sub (samePartPairs P) (samePartPairs P₀)
    have hnn : (0 : ℝ) ≤ ((samePartPairs P₀ \ samePartPairs P).card : ℝ) := Nat.cast_nonneg _
    have hmin_c : (minClassSize M (min ℓ₀ ℓ) hmin : ℝ) = minClassSize M ℓ hℓ := by congr 2
    have hmax_c : (maxClassSize M (max ℓ₀ ℓ) hmax : ℝ) = maxClassSize M ℓ₀ h₀ := by congr 2
    rw [hunion_card, hmin_c, hmax_c]
    linarith

/-- Under `IsOrderedBlockSizes n M`, distinct active class counts `ℓ₀ ≠ ℓ` satisfy
`maxClassSize M (max ℓ₀ ℓ) _ ≤ minClassSize M (min ℓ₀ ℓ) _`. -/
theorem maxClassSize_max_le_minClassSize_min_of_isOrdered {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hord : IsOrderedBlockSizes n M) {ℓ₀ ℓ : ℕ}
    (h₀ : ℓ₀ ∈ activeLevels n M) (hℓ : ℓ ∈ activeLevels n M) (hne : ℓ₀ ≠ ℓ) :
    maxClassSize M (max ℓ₀ ℓ) (max_mem_activeLevels h₀ hℓ) ≤
      minClassSize M (min ℓ₀ ℓ) (min_mem_activeLevels h₀ hℓ) := by
  rw [isOrderedBlockSizes_def] at hord
  exact hord (min ℓ₀ ℓ) (min_mem_activeLevels h₀ hℓ) (max ℓ₀ ℓ) (max_mem_activeLevels h₀ hℓ)
    (by omega)

private lemma card_filter_div_eq {n ℓ m : ℕ} (hn : n = ℓ * m) (hm : 0 < m) (a : Fin ℓ) :
    #(Finset.univ.filter fun i : Fin n ↦ i.1 / m = a.1) = m := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 / m = a.1) =
      (Finset.Ico (a.1 * m) ((a.1 + 1) * m)).attach.map
        ⟨fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2.trans_le
          (hn ▸ Nat.mul_le_mul_right m a.isLt)⟩,
          fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_Ico, Fin.ext_iff]
    refine ⟨fun h ↦ ⟨i.1, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact h ▸ Nat.div_mul_le_self i.1 m
    · calc i.1 < (i.1 / m) * m + m := Nat.lt_div_mul_add hm
        _ = (a.1 + 1) * m := by rw [h]; ring
    · rintro ⟨_, ⟨hx1, hx2⟩, rfl⟩
      exact Nat.div_eq_of_lt_le hx1 (by simpa [add_mul, one_mul] using hx2)
  rw [hfilt, Finset.card_map, Finset.card_attach, Nat.card_Ico]
  have : (a.1 + 1) * m = a.1 * m + m := by ring
  omega

/-- Tightness witness for the cross-level pair-discrepancy lower bound: for even class count
`ℓ₀ = 2 * k` with equal block sizes `m₀ ≥ 1` and coarse class count `ℓ = k` with equal block sizes
`2 * m₀` on `n = 2 * k * m₀` vertices, there exist partitions `P₀` and `P` achieving
`sameToDiffPairs P₀ P = ∅` and
`((sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card : ℝ) = (1 / 2) * n * (2 * m₀ - m₀)`. -/
theorem exists_tight_sameToDiff_union_diffToSame {k m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    let n := 2 * k * m₀
    ∃ P₀ P : Finpartition (Finset.univ : Finset (Fin n)),
      P₀.parts.card = 2 * k ∧ P.parts.card = k ∧
      (∀ C ∈ P₀.parts, C.card = m₀) ∧ (∀ C ∈ P.parts, C.card = 2 * m₀) ∧
      sameToDiffPairs P₀ P = ∅ ∧
      ((sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card : ℝ) =
        (1 / 2 : ℝ) * (n : ℝ) * ((2 * m₀ : ℝ) - (m₀ : ℝ)) := by
  intro n
  let θ₀' : Fin n → Fin (2 * k) := fun i ↦
    ⟨i.1 / m₀, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.isLt)⟩
  let θ' : Fin n → Fin k := fun i ↦
    ⟨(i.1 / m₀) / 2, by
      have h1 : i.1 / m₀ < 2 * k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.isLt)
      omega⟩
  let P₀ := finpartitionOfLabelVec θ₀'
  let P := finpartitionOfLabelVec θ'
  have hθ₀_surj : Function.Surjective θ₀' := fun a ↦
    ⟨⟨a.1 * m₀, (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self a.1) hm₀).trans_le
      (Nat.mul_le_mul_right m₀ a.isLt)⟩, by ext; simp [θ₀', Nat.mul_div_cancel _ hm₀]⟩
  have hθ_surj : Function.Surjective θ' := fun b ↦
    ⟨⟨(2 * b.1) * m₀, (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hm₀).trans_le
      (Nat.mul_le_mul_right m₀ (by omega : 2 * b.1 + 1 ≤ 2 * k))⟩,
      by ext; simp [θ', Nat.mul_div_cancel _ hm₀]⟩
  have hP₀_cards : ∀ C ∈ P₀.parts, C.card = m₀ := by
    intro C hC
    rw [parts_finpartitionOfLabelVec, Finset.mem_image] at hC
    obtain ⟨a, _, rfl⟩ := hC
    have hcongr : (Finset.univ.filter fun i : Fin n ↦ θ₀' i = a) =
        (Finset.univ.filter fun i : Fin n ↦ i.1 / m₀ = a.1) := by ext i; simp [Fin.ext_iff, θ₀']
    rw [hcongr]
    exact card_filter_div_eq rfl hm₀ a
  have hP_cards : ∀ C ∈ P.parts, C.card = 2 * m₀ := by
    intro C hC
    rw [parts_finpartitionOfLabelVec, Finset.mem_image] at hC
    obtain ⟨b, _, rfl⟩ := hC
    have hcongr : (Finset.univ.filter fun i : Fin n ↦ θ' i = b) =
        (Finset.univ.filter fun i : Fin n ↦ i.1 / (2 * m₀) = b.1) := by
      ext i; simp [Fin.ext_iff, θ', Nat.div_div_eq_div_mul, mul_comm]
    rw [hcongr]
    exact card_filter_div_eq (by ring) (by omega) b
  have hD1_empty : sameToDiffPairs P₀ P = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_sameToDiffPairs_iff] at he
    have h0 := congrArg Fin.val ((part_finpartitionOfLabelVec_eq_iff θ₀' u v).mp he.2.1)
    exact (part_finpartitionOfLabelVec_eq_iff θ' u v).not.mp he.2.2
      (Fin.ext (by dsimp [θ'] at *; dsimp [θ₀'] at h0; rw [h0]))
  have hcard0 : P₀.parts.card = 2 * k := card_parts_finpartitionOfLabelVec_of_surjective hθ₀_surj
  have hcard : P.parts.card = k := card_parts_finpartitionOfLabelVec_of_surjective hθ_surj
  refine ⟨P₀, P, hcard0, hcard, hP₀_cards, hP_cards, hD1_empty, ?_⟩
  have hS0 : 2 * (samePartPairs P₀).card = n * (m₀ - 1) := by
    rw [two_mul_card_samePartPairs]
    calc ∑ C ∈ P₀.parts, C.card * (C.card - 1) = ∑ _C ∈ P₀.parts, m₀ * (m₀ - 1) :=
          Finset.sum_congr rfl fun C hC ↦ by rw [hP₀_cards C hC]
      _ = n * (m₀ - 1) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hcard0]; ring
  have hS : 2 * (samePartPairs P).card = n * (2 * m₀ - 1) := by
    rw [two_mul_card_samePartPairs]
    calc ∑ C ∈ P.parts, C.card * (C.card - 1) = ∑ _C ∈ P.parts, (2 * m₀) * (2 * m₀ - 1) :=
          Finset.sum_congr rfl fun C hC ↦ by rw [hP_cards C hC]
      _ = n * (2 * m₀ - 1) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hcard]; ring
  have hsub : samePartPairs P₀ ⊆ samePartPairs P := fun e he ↦ by
    by_contra hnot
    have heD : e ∈ sameToDiffPairs P₀ P :=
      sameToDiffPairs_eq_sdiff P₀ P ▸ Finset.mem_sdiff.mpr ⟨he, hnot⟩
    exact Finset.notMem_empty e (hD1_empty ▸ heD)
  rw [hD1_empty, Finset.empty_union, diffToSamePairs_eq_sdiff, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hsub]
  have hdiff_nat : 2 * ((samePartPairs P).card - (samePartPairs P₀).card) = n * m₀ := by
    rw [Nat.mul_sub_left_distrib, hS, hS0, ← Nat.mul_sub_left_distrib]
    congr 1; omega
  have hdiff_real : ((2 * ((samePartPairs P).card - (samePartPairs P₀).card) : ℕ) : ℝ) =
      ((n * m₀ : ℕ) : ℝ) := by exact_mod_cast hdiff_nat
  push_cast at hdiff_real
  linarith

end WithinBlockPairs

/-! ### 2. Stochastic block model posterior mass -/

section SbmPosterior

/-- Posterior probability mass $\Pi_n(S \mid G)$ of a partition subset `S` given an observed graph
`G` under prior mass function `π` and edge probabilities `p, q`. -/
noncomputable def sbmPosterior {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval)
    (S : Set (Finpartition (Finset.univ : Finset (Fin n)))) (G : SimpleGraph (Fin n)) : ℝ :=
  posteriorMass π (sbmLikelihood p q) S G

/-- Definitional unfolding of `sbmPosterior`. -/
theorem sbmPosterior_def {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval)
    (S : Set (Finpartition (Finset.univ : Finset (Fin n)))) (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q S G = posteriorMass π (sbmLikelihood p q) S G := by rfl

/-- Posterior mass of the empty parameter set equals `0`. -/
@[simp]
theorem sbmPosterior_empty {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval)
    (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q ∅ G = 0 :=
  posteriorMass_empty π (sbmLikelihood p q) G

/-- `sbmPosterior` takes values in `[0, 1]` whenever `π` is nonnegative. -/
theorem sbmPosterior_mem_Icc {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ} (hπ : ∀ P, 0 ≤ π P)
    (p q : unitInterval) (S : Set (Finpartition (Finset.univ : Finset (Fin n))))
    (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q S G ∈ Icc (0 : ℝ) 1 :=
  posteriorMass_mem_Icc hπ (sbmLikelihood_nonneg p q) S G

/-- Monotonicity of `sbmPosterior` in the parameter subset `S ⊆ T`. -/
theorem sbmPosterior_mono {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ} (hπ : ∀ P, 0 ≤ π P)
    (p q : unitInterval) {S T : Set (Finpartition (Finset.univ : Finset (Fin n)))}
    (hST : S ⊆ T) (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q S G ≤ sbmPosterior π p q T G :=
  posteriorMass_mono hπ (sbmLikelihood_nonneg p q) hST G

/-- Finite additivity of `sbmPosterior` over disjoint parameter sets `S` and `T`. -/
theorem sbmPosterior_union_of_disjoint {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ} {p q : unitInterval}
    {S T : Set (Finpartition (Finset.univ : Finset (Fin n)))} (hdisj : Disjoint S T)
    (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q (S ∪ T) G = sbmPosterior π p q S G + sbmPosterior π p q T G :=
  posteriorMass_union_of_disjoint hdisj G

/-- Finite additivity of `sbmPosterior` over a pairwise disjoint family of parameter sets. -/
theorem sbmPosterior_biUnion {n : ℕ} {ι : Type*} (I : Finset ι)
    (T : ι → Set (Finpartition (Finset.univ : Finset (Fin n))))
    (hdisj : (I : Set ι).PairwiseDisjoint T)
    (π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ) (p q : unitInterval)
    (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q (⋃ i ∈ I, T i) G = ∑ i ∈ I, sbmPosterior π p q (T i) G :=
  posteriorMass_biUnion I T hdisj π (sbmLikelihood p q) G

/-- Sum of `sbmPosterior` on disjoint parameter sets `S` and `T` is at most `1` when `π ≥ 0`. -/
theorem sbmPosterior_add_le_one_of_disjoint {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ} (hπ : ∀ P, 0 ≤ π P)
    (p q : unitInterval) {S T : Set (Finpartition (Finset.univ : Finset (Fin n)))}
    (hdisj : Disjoint S T) (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q S G + sbmPosterior π p q T G ≤ 1 :=
  posteriorMass_add_le_one_of_disjoint hπ (sbmLikelihood_nonneg p q) hdisj G

/-- Strict positivity of `sbmPosterior π p q S G` when `π` is a positive prior on `thetaTotal n M`,
`p, q ∈ (0, 1)`, and `S` meets `thetaTotal n M`. -/
theorem sbmPosterior_pos {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsPositivePriorOn (thetaTotal n M) π)
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {S : Set (Finpartition (Finset.univ : Finset (Fin n)))}
    (hS : ∃ P ∈ S, P ∈ thetaTotal n M) (G : SimpleGraph (Fin n)) :
    0 < sbmPosterior π p q S G := by
  obtain ⟨P, hPS, hPΘ⟩ := hS
  have hπ' := isPositivePriorOn_iff.mp hπ
  exact posteriorMass_pos hπ.nonneg (sbmLikelihood_nonneg p q)
    ⟨P, hPS, mul_pos (hπ'.1 P hPΘ) (sbmLikelihood_pos hp0 hp1 hq0 hq1 P G)⟩

/-- Since `IsPositivePriorOn (thetaTotal n M) π` vanishes outside `thetaTotal n M`, the posterior
mass on `Sᶜ` equals the posterior mass on `(thetaTotal n M : Set _) \ S`. -/
theorem sbmPosterior_compl_eq_sdiff_thetaTotal {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsPositivePriorOn (thetaTotal n M) π)
    (p q : unitInterval) (S : Set (Finpartition (Finset.univ : Finset (Fin n))))
    (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q Sᶜ G =
      sbmPosterior π p q ((thetaTotal n M : Set (Finpartition (Finset.univ : Finset (Fin n)))) \ S)
        G := by
  classical
  have hπ' := isPositivePriorOn_iff.mp hπ
  rw [sbmPosterior_def, sbmPosterior_def, posteriorMass_def, posteriorMass_def]
  congr 1
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  by_cases hPΘ : P ∈ thetaTotal n M
  · by_cases hPS : P ∈ S <;> simp [hPΘ, hPS]
  · simp [hPΘ, hπ'.2.1 P hPΘ]

/-- Total posterior mass decomposition on `thetaTotal n M`: when `IsPositivePriorOn` holds on
`thetaTotal n M` and `p, q ∈ (0, 1)`, `sbmPosterior π p q S G + sbmPosterior π p q
((thetaTotal n M : Set _) \ S) G = 1`. -/
theorem sbmPosterior_add_sdiff_thetaTotal_eq_one {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsPositivePriorOn (thetaTotal n M) π)
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (S : Set (Finpartition (Finset.univ : Finset (Fin n)))) (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q S G +
      sbmPosterior π p q ((thetaTotal n M : Set (Finpartition (Finset.univ : Finset (Fin n)))) \ S)
        G = 1 := by
  have hπ' := isPositivePriorOn_iff.mp hπ
  have hne : (thetaTotal n M).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hsum := hπ'.2.2
    rw [h, Finset.sum_empty] at hsum
    norm_num at hsum
  obtain ⟨P₀, hP₀⟩ := hne
  have hpred_pos : 0 < priorPredictive π (sbmLikelihood p q) G := by
    rw [priorPredictive_def]
    refine lt_of_lt_of_le (mul_pos (hπ'.1 P₀ hP₀) (sbmLikelihood_pos hp0 hp1 hq0 hq1 P₀ G)) ?_
    exact Finset.single_le_sum (fun P _ ↦ mul_nonneg (hπ.nonneg P) (sbmLikelihood_nonneg p q P G))
      (Finset.mem_univ P₀)
  rw [← sbmPosterior_compl_eq_sdiff_thetaTotal hπ p q S G, sbmPosterior_def, sbmPosterior_def]
  exact posteriorMass_add_compl_eq_one S hpred_pos

/-- Posterior mass of the full parameter space `thetaTotal n M` equals `1` when `p, q ∈ (0, 1)`. -/
theorem sbmPosterior_thetaTotal_eq_one {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsPositivePriorOn (thetaTotal n M) π)
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) (G : SimpleGraph (Fin n)) :
    sbmPosterior π p q (thetaTotal n M : Set (Finpartition (Finset.univ : Finset (Fin n)))) G =
      1 := by
  have h := sbmPosterior_add_sdiff_thetaTotal_eq_one hπ hp0 hp1 hq0 hq1
    (thetaTotal n M : Set (Finpartition (Finset.univ : Finset (Fin n)))) G
  rwa [Set.sdiff_self, sbmPosterior_empty, add_zero] at h

end SbmPosterior

/-! ### 3. Expected posterior upper bound via pairwise Hellinger affinity -/

section ExpectedPosteriorBound

/-- Finite-sum upper bound for maxima with `1`: for any `S : Finset α` and `x : α → ℝ` nonnegative
on `S`, `∑ i ∈ S, max (x i) 1 ≤ 2 * max (∑ i ∈ S, x i) (S.card : ℝ)`. -/
theorem sum_max_one_le_two_mul_max {α : Type*} (S : Finset α) {x : α → ℝ}
    (hx : ∀ i ∈ S, 0 ≤ x i) :
    ∑ i ∈ S, max (x i) 1 ≤ 2 * max (∑ i ∈ S, x i) (S.card : ℝ) := by
  have hpt : ∀ i ∈ S, max (x i) 1 ≤ x i + 1 := fun i hi ↦
    max_le (by linarith) (by linarith [hx i hi])
  have hsum : ∑ i ∈ S, max (x i) 1 ≤ (∑ i ∈ S, x i) + (S.card : ℝ) := by
    calc ∑ i ∈ S, max (x i) 1 ≤ ∑ i ∈ S, (x i + 1) := Finset.sum_le_sum hpt
      _ = (∑ i ∈ S, x i) + (S.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 : ∑ i ∈ S, x i ≤ max (∑ i ∈ S, x i) (S.card : ℝ) := le_max_left _ _
  have h2 : (S.card : ℝ) ≤ max (∑ i ∈ S, x i) (S.card : ℝ) := le_max_right _ _
  linarith

private lemma bernoulliHellingerAffinity_rpow_le_rpow_of_le (p q : unitInterval) {B E : ℝ}
    (hB : 0 ≤ B) (hBE : B ≤ E) :
    bernoulliHellingerAffinity p q ^ E ≤ bernoulliHellingerAffinity p q ^ B := by
  rcases (bernoulliHellingerAffinity_nonneg p q).eq_or_lt with h0 | hpos
  · rw [← h0]
    rcases hB.eq_or_lt with rfl | hB_pos
    · rw [Real.rpow_zero]
      rcases hBE.eq_or_lt with rfl | hE_pos
      · rw [Real.rpow_zero]
      · rw [Real.zero_rpow hE_pos.ne']; exact zero_le_one
    · have hE_pos : 0 < E := hB_pos.trans_le hBE
      rw [Real.zero_rpow hE_pos.ne', Real.zero_rpow hB_pos.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hpos (bernoulliHellingerAffinity_le_one p q) hBE

private lemma integral_sbmPosterior_le_of_card_pow_le
    {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsPositivePriorOn (thetaTotal n M) π)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaTotal n M)
    {S : Finset (Finpartition (Finset.univ : Finset (Fin n)))}
    (hS : S ⊆ (thetaTotal n M).erase P₀)
    (p q : unitInterval) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK : ∀ P ∈ S,
      bernoulliHellingerAffinity p q ^ (sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card ≤ K) :
    ∫ G, sbmPosterior π p q (S : Set (Finpartition (Finset.univ : Finset (Fin n)))) G
        ∂(sbmMeasure p q P₀) ≤
      2 * max ((∑ P ∈ S, π P) / π P₀) (S.card : ℝ) * K := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [Finset.coe_empty, sbmPosterior_empty, integral_zero, Finset.card_empty,
      Nat.cast_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) hK_nn
  · have hπ_pos := (isPositivePriorOn_iff.mp hπ).1
    have hπ0 : 0 < π P₀ := hπ_pos P₀ hP₀
    choose φ_P hφ_rand hφ_err using fun P ↦ exists_isRandomizedTest_sbm p q P₀ P
    let φ_S : SimpleGraph (Fin n) → ℝ := fun G ↦ S.sup' hSne (fun P ↦ φ_P P G)
    have hφ_S_Icc : ∀ G, φ_S G ∈ Icc (0 : ℝ) 1 := fun G ↦
      let ⟨P₁, hP₁⟩ := hSne
      ⟨((hφ_rand P₁).nonneg G).trans (Finset.le_sup' (fun P ↦ φ_P P G) hP₁),
        Finset.sup'_le hSne _ fun P _ ↦ (hφ_rand P).le_one G⟩
    have hsing : ∀ g : Finpartition (Finset.univ : Finset (Fin n)) → ℝ,
        (∑ P, ({P₀} : Set (Finpartition (Finset.univ : Finset (Fin n)))).indicator g P) = g P₀ :=
      fun g ↦ by simp [Set.indicator_apply]
    have hfin : ∀ g : Finpartition (Finset.univ : Finset (Fin n)) → ℝ,
        (∑ P, (S : Set (Finpartition (Finset.univ : Finset (Fin n)))).indicator g P) =
          ∑ P ∈ S, g P := fun g ↦ by
      have hfilt : (Finset.univ.filter fun P ↦ P ∈ S) = S := by ext; simp
      simp only [Set.indicator_apply, Finset.mem_coe, ← Finset.sum_filter, hfilt]
    have hkleijn := kleijn_posterior_test_bound hπ.nonneg (sbmLikelihood_nonneg p q)
      ({P₀} : Set (Finpartition (Finset.univ : Finset (Fin n))))
      (S : Set (Finpartition (Finset.univ : Finset (Fin n))))
      (by rw [hsing]; exact hπ0) hφ_S_Icc
    dsimp only at hkleijn
    rw [hsing, hsing, hsing, hfin, mul_div_cancel_left₀ _ hπ0.ne',
      mul_div_cancel_left₀ _ hπ0.ne'] at hkleijn
    have hLHS : (∑ G, sbmLikelihood p q P₀ G *
          posteriorMass π (sbmLikelihood p q)
            (S : Set (Finpartition (Finset.univ : Finset (Fin n)))) G) =
        ∫ G, sbmPosterior π p q (S : Set (Finpartition (Finset.univ : Finset (Fin n)))) G
          ∂(sbmMeasure p q P₀) := by
      rw [integral_sbmMeasure]; rfl
    have hT1 : (∑ G, sbmLikelihood p q P₀ G * φ_S G) ≤
        ∑ P ∈ S, testPower (φ_P P) (sbmMeasure p q P₀) := by
      calc ∑ G, sbmLikelihood p q P₀ G * φ_S G
          ≤ ∑ G, sbmLikelihood p q P₀ G * (∑ P ∈ S, φ_P P G) := by
            refine Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left ?_
              (sbmLikelihood_nonneg p q P₀ G)
            exact Finset.sup'_le hSne _ fun P hP ↦
              Finset.single_le_sum (fun Q _ ↦ (hφ_rand Q).nonneg G) hP
        _ = ∑ G, ∑ P ∈ S, sbmLikelihood p q P₀ G * φ_P P G :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        _ = ∑ P ∈ S, ∑ G, sbmLikelihood p q P₀ G * φ_P P G := Finset.sum_comm
        _ = ∑ P ∈ S, testPower (φ_P P) (sbmMeasure p q P₀) :=
            Finset.sum_congr rfl fun P _ ↦ by rw [testPower_def, integral_sbmMeasure]
    have hT2 : (∑ P ∈ S, π P * ∑ G, sbmLikelihood p q P G * (1 - φ_S G)) / π P₀ ≤
        ∑ P ∈ S, (π P / π P₀) * testPower (fun G ↦ 1 - φ_P P G) (sbmMeasure p q P) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun P hP ↦ ?_
      have hπP_nn : 0 ≤ π P / π P₀ :=
        div_nonneg (hπ_pos P (Finset.mem_of_mem_erase (hS hP))).le hπ0.le
      rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_left ?_ hπP_nn
      rw [testPower_def, integral_sbmMeasure]
      refine Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left ?_ (sbmLikelihood_nonneg p q P G)
      exact sub_le_sub_left (Finset.le_sup' (fun Q ↦ φ_P Q G) hP) 1
    rw [hLHS] at hkleijn
    have hcomb : ∫ G, sbmPosterior π p q (S : Set (Finpartition (Finset.univ : Finset (Fin n)))) G
          ∂(sbmMeasure p q P₀) ≤
        ∑ P ∈ S, max (π P / π P₀) 1 * K := by
      refine (hkleijn.trans (add_le_add hT1 hT2)).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun P hP ↦ ?_
      have herr_P : testPower (φ_P P) (sbmMeasure p q P₀) +
          testPower (fun G ↦ 1 - φ_P P G) (sbmMeasure p q P) ≤ K := by
        refine (hφ_err P).trans ?_
        rw [← Finset.card_union_of_disjoint (disjoint_sameToDiffPairs_diffToSamePairs P₀ P)]
        exact hK P hP
      have h1_nn : 0 ≤ testPower (φ_P P) (sbmMeasure p q P₀) := (hφ_rand P).testPower_nonneg _
      have h2_nn : 0 ≤ testPower (fun G ↦ 1 - φ_P P G) (sbmMeasure p q P) := by
        rw [testPower_def]
        exact integral_nonneg fun G ↦ sub_nonneg.mpr ((hφ_rand P).le_one G)
      have hm1 : testPower (φ_P P) (sbmMeasure p q P₀) ≤
          max (π P / π P₀) 1 * testPower (φ_P P) (sbmMeasure p q P₀) :=
        le_mul_of_one_le_left h1_nn (le_max_right _ _)
      have hm2 : (π P / π P₀) * testPower (fun G ↦ 1 - φ_P P G) (sbmMeasure p q P) ≤
          max (π P / π P₀) 1 * testPower (fun G ↦ 1 - φ_P P G) (sbmMeasure p q P) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h2_nn
      calc testPower (φ_P P) (sbmMeasure p q P₀) +
            (π P / π P₀) * testPower (fun G ↦ 1 - φ_P P G) (sbmMeasure p q P)
          ≤ max (π P / π P₀) 1 *
              (testPower (φ_P P) (sbmMeasure p q P₀) +
                testPower (fun G ↦ 1 - φ_P P G) (sbmMeasure p q P)) := by linarith
        _ ≤ max (π P / π P₀) 1 * K :=
            mul_le_mul_of_nonneg_left herr_P (zero_le_one.trans (le_max_right _ _))
    refine hcomb.trans ?_
    rw [← Finset.sum_mul, Finset.sum_div]
    exact mul_le_mul_of_nonneg_right
      (sum_max_one_le_two_mul_max S fun P hP ↦
        div_nonneg (hπ_pos P (Finset.mem_of_mem_erase (hS hP))).le hπ0.le)
      hK_nn

/-- Natural-exponent expected posterior upper bound: if `S ⊆ (thetaTotal n M).erase P₀` and every
`P ∈ S` has at least `B : ℕ` discrepant vertex pairs relative to `P₀`, then
`∫ G, sbmPosterior π p q S G ∂(sbmMeasure p q P₀) ≤ 2 * max (π(S) / π(P₀)) |S| * ρ(p, q) ^ B`. -/
theorem integral_sbmPosterior_le_of_nat_discrepancy_ge
    {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsPositivePriorOn (thetaTotal n M) π)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaTotal n M)
    {S : Finset (Finpartition (Finset.univ : Finset (Fin n)))}
    (hS : S ⊆ (thetaTotal n M).erase P₀)
    (p q : unitInterval) {B : ℕ}
    (hdisc : ∀ P ∈ S, B ≤ (sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card) :
    ∫ G, sbmPosterior π p q (S : Set (Finpartition (Finset.univ : Finset (Fin n)))) G
        ∂(sbmMeasure p q P₀) ≤
      2 * max ((∑ P ∈ S, π P) / π P₀) (S.card : ℝ) *
        bernoulliHellingerAffinity p q ^ B :=
  integral_sbmPosterior_le_of_card_pow_le hπ hP₀ hS p q
    (pow_nonneg (bernoulliHellingerAffinity_nonneg p q) B) fun P hP ↦
    pow_le_pow_of_le_one (bernoulliHellingerAffinity_nonneg p q)
      (bernoulliHellingerAffinity_le_one p q) (hdisc P hP)

/-- Nonnegative real-exponent expected posterior upper bound: if `0 ≤ B` and every `P ∈ S` has
discrepancy pair count at least `B`, then
`∫ G, sbmPosterior π p q S G ∂(sbmMeasure p q P₀) ≤ 2 * max (π(S) / π(P₀)) |S| * ρ(p, q) ^ B`. -/
theorem integral_sbmPosterior_le_of_nonneg_discrepancy_ge
    {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsPositivePriorOn (thetaTotal n M) π)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaTotal n M)
    {S : Finset (Finpartition (Finset.univ : Finset (Fin n)))}
    (hS : S ⊆ (thetaTotal n M).erase P₀)
    (p q : unitInterval) {B : ℝ} (hB : 0 ≤ B)
    (hdisc : ∀ P ∈ S, B ≤ ((sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card : ℝ)) :
    ∫ G, sbmPosterior π p q (S : Set (Finpartition (Finset.univ : Finset (Fin n)))) G
        ∂(sbmMeasure p q P₀) ≤
      2 * max ((∑ P ∈ S, π P) / π P₀) (S.card : ℝ) *
        bernoulliHellingerAffinity p q ^ B :=
  integral_sbmPosterior_le_of_card_pow_le hπ hP₀ hS p q
    (Real.rpow_nonneg (bernoulliHellingerAffinity_nonneg p q) B) fun P hP ↦ by
    rw [← Real.rpow_natCast]
    exact bernoulliHellingerAffinity_rpow_le_rpow_of_le p q hB (hdisc P hP)

/-- Positive real-exponent expected posterior upper bound: if `0 < B` and every `P ∈ S` has
discrepancy pair count at least `B`, then
`∫ G, sbmPosterior π p q S G ∂(sbmMeasure p q P₀) ≤ 2 * max (π(S) / π(P₀)) |S| * ρ(p, q) ^ B`. -/
theorem integral_sbmPosterior_le_of_discrepancy_ge
    {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    {π : Finpartition (Finset.univ : Finset (Fin n)) → ℝ}
    (hπ : IsPositivePriorOn (thetaTotal n M) π)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} (hP₀ : P₀ ∈ thetaTotal n M)
    {S : Finset (Finpartition (Finset.univ : Finset (Fin n)))}
    (hS : S ⊆ (thetaTotal n M).erase P₀)
    (p q : unitInterval) {B : ℝ} (hB : 0 < B)
    (hdisc : ∀ P ∈ S, B ≤ ((sameToDiffPairs P₀ P ∪ diffToSamePairs P₀ P).card : ℝ)) :
    ∫ G, sbmPosterior π p q (S : Set (Finpartition (Finset.univ : Finset (Fin n)))) G
        ∂(sbmMeasure p q P₀) ≤
      2 * max ((∑ P ∈ S, π P) / π P₀) (S.card : ℝ) *
        bernoulliHellingerAffinity p q ^ B :=
  integral_sbmPosterior_le_of_nonneg_discrepancy_ge hπ hP₀ hS p q hB.le hdisc

end ExpectedPosteriorBound

end Papers.arxiv_2005_01362
