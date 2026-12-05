module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. A. Draziotis, V. Martidis, S.
   Tiganourias, "Product Subset Problem : Applications to number theory and cryptography",
   arXiv:2002.07095v3, https://arxiv.org/abs/2002.07095v3. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_07095.SubsetProduct
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Sampling
public import TauCeti.Probability.Distributions.Hypergeometric.Symmetry
public import TauCeti.Probability.Distributions.Uniform.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Data.Nat.Choose.Basic

/-!
# Success Probability, Hypergeometric Law, and Multicollisions for $\mathrm{BA\_MSPP}$

Formalizes Sections 3.3 and 3.4 of K. A. Draziotis, V. Martidis, and S. Tiganourias,
*Product Subset Problem : Applications to number theory and cryptography* (`arXiv:2002.07095v3`,
`product_subset_5.tex`, lines 285–365):

1. **Disjoint $b$-subset sample space**: `disjointPairFinset`, `card_disjointPairFinset`, and
   `disjointPairFinset_nonempty_iff`.
2. **Success probability of $\mathrm{BA\_MSPP}$ (Section 3.3, Lemma 3.5)**: exact split-event
   count `card_filter_disjointPairFinset_mul_choose` and probability
   `uniformOn_disjointPairFinset_inter_card_real`, `baMsppSuccessSet`, lower bound
   `le_uniformOn_baMsppSuccess_real`, and unique-solution equality
   `uniformOn_baMsppSuccess_real_of_unique`.
3. **Hypergeometric specialization when $2b = n + 1$**: `map_fst_uniformOn_disjointPairFinset`,
   `map_card_inter_uniformOn_disjointPairFinset`,
   `map_card_inter_uniformOn_disjointPairFinset_real_singleton`,
   `integral_id_map_cast_hypergeometricMeasure_half`, and
   `integral_card_inter_uniformOn_disjointPairFinset`.
4. **Parameter sensitivity and optimal split $(h_1, h_2)$ (Section 3.3.1, Proposition 3.6 &
   Lemma 3.7)**: `binomial_rearrangement_identity`, `halfSplitDomain`, `splitSuccessProb`,
   `splitSuccessProb_le_half_pair`, `isGreatest_splitSuccessProb_half_pair`, `prob_inc_b_gt_inc_h`,
   and `fig3_concrete_inc_b_gt_inc_h`.
5. **Expected $r$-multicollisions (Section 3.4, Lemma 3.8)**: `multiCollisionCount`,
   `integral_multiCollisionCount_uniformOn`, `expected_multiCollision_le`, and
   `tendsto_multiCollision_ratio_one`.

## Source correspondence

- `product_subset_5.tex` (`arXiv:2002.07095v3`):
  - Section 3.3 (Lemma 3.5, lines 285–294): `disjointPairFinset`,
    `uniformOn_disjointPairFinset_inter_card_real`, `baMsppSuccessSet`,
    `le_uniformOn_baMsppSuccess_real`, `uniformOn_baMsppSuccess_real_of_unique`.
  - Section 3.3 (Hypergeometric specialization and Figure 1, lines 297–320):
    `map_fst_uniformOn_disjointPairFinset`, `map_card_inter_uniformOn_disjointPairFinset`,
    `integral_id_map_cast_hypergeometricMeasure_half`, `prob_inc_b_gt_inc_h`,
    `fig3_concrete_inc_b_gt_inc_h`.
  - Section 3.3.1 (Proposition 3.6, Lemma 3.7, Eq. (3.3), lines 323–348):
    `binomial_rearrangement_identity`, `halfSplitDomain`, `splitSuccessProb`,
    `splitSuccessProb_le_half_pair`, `isGreatest_splitSuccessProb_half_pair`.
  - Section 3.4 (Lemma 3.8, Eq. (3.4), lines 349–365): `multiCollisionCount`,
    `integral_multiCollisionCount_uniformOn`, `expected_multiCollision_le`,
    `tendsto_multiCollision_ratio_one`.

## Formalization notes

- See `README.md` (`## Formalization Notes`) for Lemma 3.5's sample-space condition
  `2 * b ≤ n + 1`, the existence lower bound `le_uniformOn_baMsppSuccess_real`, and the
  unique-solution equality `uniformOn_baMsppSuccess_real_of_unique`.
-/

@[expose] public section

namespace Papers.arxiv_2002_07095

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### 1. Disjoint `b`-Subset Sample Space -/

/-- Sample space of ordered disjoint `b`-element subsets `(I₁, I₂)` of `Fin (n + 1)`. -/
def disjointPairFinset (n b : ℕ) :
    Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1))) :=
  Finset.univ.filter (fun p ↦ p.1.card = b ∧ p.2.card = b ∧ Disjoint p.1 p.2)

theorem disjointPairFinset_def (n b : ℕ) :
    disjointPairFinset n b =
      Finset.univ.filter (fun p ↦ p.1.card = b ∧ p.2.card = b ∧ Disjoint p.1 p.2) :=
  rfl

@[simp, grind =]
theorem mem_disjointPairFinset_iff {n b : ℕ}
    {p : Finset (Fin (n + 1)) × Finset (Fin (n + 1))} :
    p ∈ disjointPairFinset n b ↔ p.1.card = b ∧ p.2.card = b ∧ Disjoint p.1 p.2 := by
  simp [disjointPairFinset_def]

/-- Exact cardinality of `disjointPairFinset n b`:
`C(n + 1, b) * C(n + 1 - b, b)`. -/
theorem card_disjointPairFinset (n b : ℕ) :
    (disjointPairFinset n b).card = (n + 1).choose b * (n + 1 - b).choose b := by
  let S := ((Finset.univ : Finset (Fin (n + 1))).powersetCard b).sigma
    (fun I₁ ↦ (Finset.univ \ I₁).powersetCard b)
  have hbij : (disjointPairFinset n b).card = S.card := by
    refine Finset.card_nbij' (fun p ↦ ⟨p.1, p.2⟩) (fun q ↦ (q.1, q.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_coe, mem_disjointPairFinset_iff] at hp
      exact mem_coe.mpr (Finset.mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hp.1⟩,
        mem_powersetCard.mpr ⟨Finset.subset_sdiff.mpr ⟨subset_univ _, hp.2.2.symm⟩, hp.2.1⟩⟩)
    · intro q hq
      rw [mem_coe, Finset.mem_sigma] at hq
      rcases hq with ⟨hq1, hq2⟩
      rw [mem_powersetCard] at hq1 hq2
      exact mem_coe.mpr (mem_disjointPairFinset_iff.mpr
        ⟨hq1.2, hq2.2, (Finset.subset_sdiff.mp hq2.1).2.symm⟩)
    · intro p _; ext <;> rfl
    · intro q _; rfl
  rw [hbij, Finset.card_sigma]
  have hsum :
      ∑ I₁ ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard b,
          ((Finset.univ \ I₁).powersetCard b).card =
        ∑ _ ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard b, (n + 1 - b).choose b := by
    refine Finset.sum_congr rfl fun I₁ hI₁ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ I₁),
      Finset.card_univ, Fintype.card_fin, (mem_powersetCard.mp hI₁).2]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- The disjoint `b`-subset sample space is nonempty if and only if `2 * b ≤ n + 1`. -/
theorem disjointPairFinset_nonempty_iff (n b : ℕ) :
    (disjointPairFinset n b).Nonempty ↔ 2 * b ≤ n + 1 := by
  rw [← Finset.card_pos, card_disjointPairFinset, Nat.pos_iff_ne_zero, Nat.mul_ne_zero_iff,
    Nat.choose_ne_zero_iff, Nat.choose_ne_zero_iff]
  omega

/-! ### 2. Success Probability of $\mathrm{BA\_MSPP}$ (Section 3.3, Lemma 3.5) -/

private lemma card_filter_disjointPairFinset_eq {n b l h₁ h₂ : ℕ}
    {I : Finset (Fin (n + 1))} (hI : I.card = l) (hl : h₁ + h₂ = l)
    (hb₁ : h₁ ≤ b) (hb₂ : h₂ ≤ b) :
    ((disjointPairFinset n b).filter
        (fun p ↦ (I ∩ p.1).card = h₁ ∧ (I ∩ p.2).card = h₂)).card =
      l.choose h₁ * (n + 1 - l).choose (b - h₁) * (n + 1 - l - (b - h₁)).choose (b - h₂) := by
  let S := (disjointPairFinset n b).filter (fun p ↦ (I ∩ p.1).card = h₁ ∧ (I ∩ p.2).card = h₂)
  let T := (I.powersetCard h₁ ×ˢ (Finset.univ \ I).powersetCard (b - h₁)).sigma
    (fun q ↦ ((Finset.univ \ I) \ q.2).powersetCard (b - h₂))
  have hbij : S.card = T.card := by
    refine Finset.card_nbij' (fun p ↦ ⟨(I ∩ p.1, p.1 \ I), p.2 \ I⟩)
      (fun t ↦ (t.1.1 ∪ t.1.2, (I \ t.1.1) ∪ t.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_coe, mem_filter, mem_disjointPairFinset_iff] at hp
      rcases hp with ⟨⟨hp1, hp2, hdisj⟩, hc1, hc2⟩
      refine mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact mem_powersetCard.mpr ⟨inter_subset_left, hc1⟩
      · refine mem_powersetCard.mpr
          ⟨Finset.subset_sdiff.mpr ⟨subset_univ _, disjoint_sdiff_self_left⟩, ?_⟩
        have hs := Finset.card_sdiff_add_card_inter p.1 I
        rw [Finset.inter_comm] at hc1; dsimp only; omega
      · refine mem_powersetCard.mpr ⟨Finset.subset_sdiff.mpr
          ⟨Finset.subset_sdiff.mpr ⟨subset_univ _, disjoint_sdiff_self_left⟩,
            hdisj.symm.mono sdiff_subset sdiff_subset⟩, ?_⟩
        have hs := Finset.card_sdiff_add_card_inter p.2 I
        rw [Finset.inter_comm] at hc2; dsimp only; omega
    · intro t ht
      rw [mem_coe, Finset.mem_sigma, Finset.mem_product] at ht
      rcases ht with ⟨⟨htA, htB1⟩, htB2⟩
      rw [mem_powersetCard] at htA htB1 htB2
      have hB1_disj : Disjoint t.1.2 I := (Finset.subset_sdiff.mp htB1.1).2
      have hB2_sdiff := Finset.subset_sdiff.mp htB2.1
      have hB2_disj : Disjoint t.2 I := (Finset.subset_sdiff.mp hB2_sdiff.1).2
      have hcA2 : (I \ t.1.1).card = h₂ := by
        rw [Finset.card_sdiff_of_subset htA.1, hI, htA.2]; omega
      have hcI1 : (t.1.1 ∪ t.1.2).card = b := by
        rw [Finset.card_union_of_disjoint (hB1_disj.symm.mono_left htA.1), htA.2, htB1.2]; omega
      have hcI2 : ((I \ t.1.1) ∪ t.2).card = b := by
        rw [Finset.card_union_of_disjoint (hB2_disj.symm.mono_left sdiff_subset), hcA2, htB2.2]
        omega
      have hdisj_pair : Disjoint (t.1.1 ∪ t.1.2) ((I \ t.1.1) ∪ t.2) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr
            ⟨disjoint_sdiff_self_right, hB2_disj.symm.mono_left htA.1⟩,
           Finset.disjoint_union_right.mpr ⟨hB1_disj.mono_right sdiff_subset, hB2_sdiff.2.symm⟩⟩
      have hinter1 : I ∩ (t.1.1 ∪ t.1.2) = t.1.1 := by
        rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr htA.1,
          Finset.disjoint_iff_inter_eq_empty.mp hB1_disj.symm, Finset.union_empty]
      have hinter2 : I ∩ ((I \ t.1.1) ∪ t.2) = I \ t.1.1 := by
        rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr sdiff_subset,
          Finset.disjoint_iff_inter_eq_empty.mp hB2_disj.symm, Finset.union_empty]
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_disjointPairFinset_iff.mpr
        ⟨hcI1, hcI2, hdisj_pair⟩, ?_, ?_⟩)
      · rw [hinter1, htA.2]
      · rw [hinter2, hcA2]
    · intro p hp
      rw [mem_coe, mem_filter, mem_disjointPairFinset_iff] at hp
      rcases hp with ⟨⟨_, _, hdisj⟩, hc1, hc2⟩
      have hdisjI : Disjoint (I ∩ p.1) (I ∩ p.2) :=
        hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hunionI : (I ∩ p.1) ∪ (I ∩ p.2) = I :=
        Finset.eq_of_subset_of_card_le
          (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          (by rw [Finset.card_union_of_disjoint hdisjI, hc1, hc2, hI, hl])
      have hsdiffI : I \ (I ∩ p.1) = I ∩ p.2 := by
        have h := congrArg (· \ (I ∩ p.1)) hunionI
        rw [Finset.union_sdiff_cancel_left hdisjI] at h
        exact h.symm
      refine Prod.ext (by ext x; simp; tauto) ?_
      dsimp only
      rw [hsdiffI]
      ext x; simp; tauto
    · intro t ht
      rw [mem_coe, Finset.mem_sigma, Finset.mem_product] at ht
      rcases ht with ⟨⟨htA, htB1⟩, htB2⟩
      rw [mem_powersetCard] at htA htB1 htB2
      have hB1 : ∀ x ∈ t.1.2, x ∉ I :=
        fun x hx ↦ Finset.disjoint_left.mp (Finset.subset_sdiff.mp htB1.1).2 hx
      have hB2 : ∀ x ∈ t.2, x ∉ I :=
        fun x hx ↦ Finset.disjoint_left.mp
          (Finset.subset_sdiff.mp (Finset.subset_sdiff.mp htB2.1).1).2 hx
      have h1 : I ∩ (t.1.1 ∪ t.1.2) = t.1.1 := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hxI, hx⟩ ↦ hx.elim id (fun hxB ↦ absurd hxI (hB1 x hxB)),
          fun hx ↦ ⟨htA.1 hx, Or.inl hx⟩⟩
      have h2 : (t.1.1 ∪ t.1.2) \ I = t.1.2 := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hx, hxI⟩ ↦ hx.elim (fun hxA ↦ absurd (htA.1 hxA) hxI) id,
          fun hx ↦ ⟨Or.inr hx, hB1 x hx⟩⟩
      have h3 : ((I \ t.1.1) ∪ t.2) \ I = t.2 := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hx, hxI⟩ ↦ hx.elim (fun h ↦ absurd h.1 hxI) id,
          fun hx ↦ ⟨Or.inr hx, hB2 x hx⟩⟩
      exact Sigma.ext (Prod.ext h1 h2) (heq_of_eq h3)
  rw [hbij, Finset.card_sigma]
  have hsum :
      ∑ q ∈ I.powersetCard h₁ ×ˢ (Finset.univ \ I).powersetCard (b - h₁),
          (((Finset.univ \ I) \ q.2).powersetCard (b - h₂)).card =
        ∑ _ ∈ I.powersetCard h₁ ×ˢ (Finset.univ \ I).powersetCard (b - h₁),
          (n + 1 - l - (b - h₁)).choose (b - h₂) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_product, mem_powersetCard, mem_powersetCard] at hq
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hq.2.1,
      Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin,
      hI, hq.2.2]
  rw [hsum, Finset.sum_const, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ I),
    Finset.card_univ, Fintype.card_fin, hI, smul_eq_mul, Nat.mul_comm]

/-- Counting identity in `ℕ` for fixed-intersection pairs in `disjointPairFinset n b`:
`#((disjointPairFinset n b).filter ...) * C(n + 1, l) = C(b, h₁) * C(b, h₂) * C(n + 1, b) *
C(n + 1 - b, b)`. -/
theorem card_filter_disjointPairFinset_mul_choose {n b l h₁ h₂ : ℕ}
    {I : Finset (Fin (n + 1))} (hI : I.card = l) (hl : h₁ + h₂ = l) (hb : 2 * b ≤ n + 1) :
    ((disjointPairFinset n b).filter
        (fun p ↦ (I ∩ p.1).card = h₁ ∧ (I ∩ p.2).card = h₂)).card * (n + 1).choose l =
      b.choose h₁ * b.choose h₂ * ((n + 1).choose b * (n + 1 - b).choose b) := by
  by_cases hle : h₁ ≤ b ∧ h₂ ≤ b
  · obtain ⟨hb₁, hb₂⟩ := hle
    rw [card_filter_disjointPairFinset_eq hI hl hb₁ hb₂]
    have hl_le : l ≤ n + 1 := by
      simpa [hI] using (Finset.card_le_univ I : I.card ≤ (Finset.univ : Finset (Fin (n + 1))).card)
    have hf1 : l.choose h₁ * h₁.factorial * h₂.factorial = l.factorial := by
      rw [show h₂ = l - h₁ by omega]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have hf2 :
        (n + 1 - l).choose (b - h₁) * (b - h₁).factorial * (n + 1 - l - (b - h₁)).factorial =
          (n + 1 - l).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
    have hf3 :
        (n + 1 - l - (b - h₁)).choose (b - h₂) * (b - h₂).factorial *
            (n + 1 - 2 * b).factorial =
          (n + 1 - l - (b - h₁)).factorial := by
      rw [show n + 1 - 2 * b = n + 1 - l - (b - h₁) - (b - h₂) by omega]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have hf4 := Nat.choose_mul_factorial_mul_factorial hl_le
    have hf5 := Nat.choose_mul_factorial_mul_factorial hb₁
    have hf6 := Nat.choose_mul_factorial_mul_factorial hb₂
    have hf7 := Nat.choose_mul_factorial_mul_factorial (show b ≤ n + 1 by omega)
    have hf8 :
        (n + 1 - b).choose b * b.factorial * (n + 1 - 2 * b).factorial =
          (n + 1 - b).factorial := by
      rw [show n + 1 - 2 * b = n + 1 - b - b by omega]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    let M : ℕ :=
      h₁.factorial * h₂.factorial * (b - h₁).factorial * (n + 1 - l - (b - h₁)).factorial *
        (b - h₂).factorial * (n + 1 - 2 * b).factorial * l.factorial * (n + 1 - l).factorial *
        b.factorial * b.factorial * (n + 1 - b).factorial
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < M)
    calc
      l.choose h₁ * (n + 1 - l).choose (b - h₁) * (n + 1 - l - (b - h₁)).choose (b - h₂) *
            (n + 1).choose l * M
          = (l.choose h₁ * h₁.factorial * h₂.factorial) *
              ((n + 1 - l).choose (b - h₁) * (b - h₁).factorial *
                (n + 1 - l - (b - h₁)).factorial) *
              ((n + 1 - l - (b - h₁)).choose (b - h₂) * (b - h₂).factorial *
                (n + 1 - 2 * b).factorial) *
              ((n + 1).choose l * l.factorial * (n + 1 - l).factorial) *
              (b.factorial * b.factorial * (n + 1 - b).factorial) := by dsimp [M]; ring
      _ = l.factorial * (n + 1 - l).factorial * (n + 1 - l - (b - h₁)).factorial *
              (n + 1).factorial * (b.factorial * b.factorial * (n + 1 - b).factorial) := by
            rw [hf1, hf2, hf3, hf4]
      _ = (b.choose h₁ * h₁.factorial * (b - h₁).factorial) *
              (b.choose h₂ * h₂.factorial * (b - h₂).factorial) *
              ((n + 1).choose b * b.factorial * (n + 1 - b).factorial) *
              ((n + 1 - b).choose b * b.factorial * (n + 1 - 2 * b).factorial) *
              (n + 1 - l - (b - h₁)).factorial * l.factorial * (n + 1 - l).factorial := by
            rw [hf5, hf6, hf7, hf8]; ring
      _ = b.choose h₁ * b.choose h₂ * ((n + 1).choose b * (n + 1 - b).choose b) * M := by
            dsimp [M]; ring
  · have hempty :
        (disjointPairFinset n b).filter
          (fun p ↦ (I ∩ p.1).card = h₁ ∧ (I ∩ p.2).card = h₂) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun p hp ↦ ?_
      rw [mem_disjointPairFinset_iff] at hp
      rintro ⟨hc1, hc2⟩
      exact hle ⟨hc1 ▸ hp.1 ▸ Finset.card_le_card Finset.inter_subset_right,
        hc2 ▸ hp.2.1 ▸ Finset.card_le_card Finset.inter_subset_right⟩
    rw [hempty, Finset.card_empty, Nat.zero_mul]
    rcases not_and_or.mp hle with hlt | hlt <;>
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)]

/-- Fixed-solution intersection probability under uniform sampling on `disjointPairFinset n b`:
for `I` of cardinality `l = h₁ + h₂` and `2 * b ≤ n + 1`, the probability that `#(I ∩ p.1) = h₁`
and `#(I ∩ p.2) = h₂` equals `C(b, h₁) * C(b, h₂) / C(n + 1, l)`. -/
theorem uniformOn_disjointPairFinset_inter_card_real {n b l h₁ h₂ : ℕ}
    {I : Finset (Fin (n + 1))} (hI : I.card = l) (hl : h₁ + h₂ = l) (hb : 2 * b ≤ n + 1) :
    (ProbabilityTheory.uniformOn (disjointPairFinset n b :
        Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).real
        {p | (I ∩ p.1).card = h₁ ∧ (I ∩ p.2).card = h₂} =
      (b.choose h₁ : ℝ) * (b.choose h₂ : ℝ) / ((n + 1).choose l : ℝ) := by
  let s := disjointPairFinset n b
  let t : Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))) :=
    {p | (I ∩ p.1).card = h₁ ∧ (I ∩ p.2).card = h₂}
  let f := s.filter (fun p ↦ (I ∩ p.1).card = h₁ ∧ (I ∩ p.2).card = h₂)
  have hinter : (s : Set _) ∩ t = (f : Set _) := by ext p; simp [s, t, f]
  rw [measureReal_def, ← uniformOn_inter_self s.finite_toSet, hinter, uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _), ENNReal.toReal_div]
  norm_cast
  have hs_pos : 0 < s.card := (disjointPairFinset_nonempty_iff n b).mpr hb |> Finset.card_pos.mpr
  have hl_le : l ≤ n + 1 := by
    simpa [hI] using (Finset.card_le_univ I : I.card ≤ (Finset.univ : Finset (Fin (n + 1))).card)
  rw [div_eq_div_iff (by exact_mod_cast hs_pos.ne')
    (by exact_mod_cast (Nat.choose_pos hl_le).ne')]
  have hnat := card_filter_disjointPairFinset_mul_choose hI hl hb
  rw [← card_disjointPairFinset n b] at hnat
  exact_mod_cast hnat

/-- Success event for $\mathrm{BA\_MSPP}$ (without hash collision): pairs `(I₁, I₂)` for which
`weightLeftSet u I₁ h₁` and `weightRightSet u c I₂ h₂` intersect nonemptily. -/
def baMsppSuccessSet {G : Type*} [CommGroup G] [DecidableEq G] {n : ℕ}
    (u : Fin (n + 1) → G) (c : G) (h₁ h₂ : ℕ) :
    Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))) :=
  {p | (weightLeftSet u p.1 h₁ ∩ weightRightSet u c p.2 h₂).Nonempty}

theorem baMsppSuccessSet_def {G : Type*} [CommGroup G] [DecidableEq G] {n : ℕ}
    (u : Fin (n + 1) → G) (c : G) (h₁ h₂ : ℕ) :
    baMsppSuccessSet u c h₁ h₂ =
      {p | (weightLeftSet u p.1 h₁ ∩ weightRightSet u c p.2 h₂).Nonempty} :=
  rfl

@[simp, grind =]
theorem mem_baMsppSuccessSet_iff {G : Type*} [CommGroup G] [DecidableEq G] {n : ℕ}
    {u : Fin (n + 1) → G} {c : G} {h₁ h₂ : ℕ}
    {p : Finset (Fin (n + 1)) × Finset (Fin (n + 1))} :
    p ∈ baMsppSuccessSet u c h₁ h₂ ↔
      (weightLeftSet u p.1 h₁ ∩ weightRightSet u c p.2 h₂).Nonempty :=
  Iff.rfl

private lemma inter_split_subset_baMsppSuccessSet {G : Type*} [CommGroup G] [DecidableEq G]
    {n b l h₁ h₂ : ℕ} {u : Fin (n + 1) → G} {c : G} {I : Finset (Fin (n + 1))}
    (hI : I ∈ groupMsppSol u c) (hIcard : I.card = l) (hl : h₁ + h₂ = l) :
    (disjointPairFinset n b : Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))) ∩
        {p | (I ∩ p.1).card = h₁ ∧ (I ∩ p.2).card = h₂} ⊆
      (disjointPairFinset n b : Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))) ∩
        baMsppSuccessSet u c h₁ h₂ := by
  rintro p ⟨hp, hc1, hc2⟩
  have hmem := hp
  rw [Finset.mem_coe, mem_disjointPairFinset_iff] at hp
  have hdisjI : Disjoint (I ∩ p.1) (I ∩ p.2) :=
    hp.2.2.mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion : (I ∩ p.1) ∪ (I ∩ p.2) = I :=
    Finset.eq_of_subset_of_card_le
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      (by rw [Finset.card_union_of_disjoint hdisjI, hc1, hc2, hIcard, hl])
  have hsub : I ⊆ p.1 ∪ p.2 := by
    rw [← hunion]
    exact Finset.union_subset_union Finset.inter_subset_right Finset.inter_subset_right
  exact ⟨hmem, mem_baMsppSuccessSet_iff.mpr
    ((baMspp_iff_exists_split hp.2.2 h₁ h₂).mpr ⟨I, hI, hsub, hc1, hc2⟩)⟩

/-- Unconditional lower bound on the $\mathrm{BA\_MSPP}$ success probability: whenever
`groupMsppSol u c` contains a solution of weight `l = h₁ + h₂` and `2 * b ≤ n + 1`, the success
probability is at least `C(b, h₁) * C(b, h₂) / C(n + 1, l)`. -/
theorem le_uniformOn_baMsppSuccess_real {G : Type*} [CommGroup G] [DecidableEq G] {n : ℕ}
    {u : Fin (n + 1) → G} {c : G} {b l h₁ h₂ : ℕ} (hb : 2 * b ≤ n + 1) (hl : h₁ + h₂ = l)
    (hex : ∃ I ∈ groupMsppSol u c, I.card = l) :
    (b.choose h₁ : ℝ) * (b.choose h₂ : ℝ) / ((n + 1).choose l : ℝ) ≤
      (ProbabilityTheory.uniformOn (disjointPairFinset n b :
          Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).real
        (baMsppSuccessSet u c h₁ h₂) := by
  obtain ⟨I, hI, hIcard⟩ := hex
  rw [← uniformOn_disjointPairFinset_inter_card_real hIcard hl hb]
  have h1 :
      (ProbabilityTheory.uniformOn (disjointPairFinset n b :
          Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).real
          {p | (I ∩ p.1).card = h₁ ∧ (I ∩ p.2).card = h₂} =
        (ProbabilityTheory.uniformOn (disjointPairFinset n b :
          Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).real
          ((disjointPairFinset n b : Set _) ∩
            {p | (I ∩ p.1).card = h₁ ∧ (I ∩ p.2).card = h₂}) := by
    simp only [measureReal_def, uniformOn_inter_self (disjointPairFinset n b).finite_toSet]
  have h2 :
      (ProbabilityTheory.uniformOn (disjointPairFinset n b :
          Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).real
          (baMsppSuccessSet u c h₁ h₂) =
        (ProbabilityTheory.uniformOn (disjointPairFinset n b :
          Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).real
          ((disjointPairFinset n b : Set _) ∩ baMsppSuccessSet u c h₁ h₂) := by
    simp only [measureReal_def, uniformOn_inter_self (disjointPairFinset n b).finite_toSet]
  rw [h1, h2]
  exact measureReal_mono (inter_split_subset_baMsppSuccessSet hI hIcard hl)

/-- Exact $\mathrm{BA\_MSPP}$ success probability under a unique weight-`l` solution: when
`groupMsppSol u c` has a unique solution of Hamming weight `l = h₁ + h₂` and `2 * b ≤ n + 1`, the
success probability equals `C(b, h₁) * C(b, h₂) / C(n + 1, l)`. -/
theorem uniformOn_baMsppSuccess_real_of_unique {G : Type*} [CommGroup G] [DecidableEq G] {n : ℕ}
    {u : Fin (n + 1) → G} {c : G} {b l h₁ h₂ : ℕ} (hb : 2 * b ≤ n + 1) (hl : h₁ + h₂ = l)
    (huniq : ∃! I, I ∈ groupMsppSol u c ∧ I.card = l) :
    (ProbabilityTheory.uniformOn (disjointPairFinset n b :
          Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).real
        (baMsppSuccessSet u c h₁ h₂) =
      (b.choose h₁ : ℝ) * (b.choose h₂ : ℝ) / ((n + 1).choose l : ℝ) := by
  obtain ⟨I, ⟨hI, hIcard⟩, hIuniq⟩ := huniq
  have heq :
      (disjointPairFinset n b : Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))) ∩
          baMsppSuccessSet u c h₁ h₂ =
        (disjointPairFinset n b : Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))) ∩
          {p | (I ∩ p.1).card = h₁ ∧ (I ∩ p.2).card = h₂} := by
    refine Set.Subset.antisymm ?_ (inter_split_subset_baMsppSuccessSet hI hIcard hl)
    rintro p ⟨hp, hsucc⟩
    have hmem := hp
    rw [Finset.mem_coe, mem_disjointPairFinset_iff] at hp
    rw [mem_baMsppSuccessSet_iff] at hsucc
    obtain ⟨I', hI', hsub, hc1, hc2⟩ := (baMspp_iff_exists_split hp.2.2 h₁ h₂).mp hsucc
    have hI'card : I'.card = l := by
      have hdisjI' : Disjoint (I' ∩ p.1) (I' ∩ p.2) :=
        hp.2.2.mono Finset.inter_subset_right Finset.inter_subset_right
      have hI'eq : I' = (I' ∩ p.1) ∪ (I' ∩ p.2) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
      conv_lhs => rw [hI'eq]
      rw [Finset.card_union_of_disjoint hdisjI', hc1, hc2, hl]
    have hI'eqI : I' = I := hIuniq I' ⟨hI', hI'card⟩
    subst hI'eqI
    exact ⟨hmem, hc1, hc2⟩
  rw [measureReal_def, ← uniformOn_inter_self (disjointPairFinset n b).finite_toSet, heq,
    uniformOn_inter_self (disjointPairFinset n b).finite_toSet]
  exact uniformOn_disjointPairFinset_inter_card_real hIcard hl hb

/-! ### 3. Hypergeometric Specialization When `2 * b = n + 1` -/

/-- Under `2 * b ≤ n + 1`, the first coordinate of a uniformly random disjoint pair `(I₁, I₂)`
of `b`-subsets of `Fin (n + 1)` is uniformly distributed on `(Finset.univ).powersetCard b`. -/
theorem map_fst_uniformOn_disjointPairFinset {n b : ℕ} (hb : 2 * b ≤ n + 1) :
    (ProbabilityTheory.uniformOn (disjointPairFinset n b :
        Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).map Prod.fst =
      ProbabilityTheory.uniformOn
        (((Finset.univ : Finset (Fin (n + 1))).powersetCard b :
          Finset (Finset (Fin (n + 1)))) : Set (Finset (Fin (n + 1)))) := by
  let s := disjointPairFinset n b
  let t : Finset (Finset (Fin (n + 1))) := Finset.univ.powersetCard b
  apply Measure.ext_of_singleton
  intro I₁
  rw [Measure.map_apply_of_aemeasurable (Finset.aemeasurable_uniformOn_finset _ _)
    (measurableSet_singleton I₁),
    Finset.uniformOn_coe_finset_apply_singleton t I₁]
  have hfiber :
      (s : Set _) ∩ (Prod.fst ⁻¹' {I₁}) =
        ((s.filter (fun p ↦ p.1 = I₁) :
          Finset (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))) :
          Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))) := by
    ext p; simp [s]
  rw [← uniformOn_inter_self s.finite_toSet, hfiber, uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  by_cases hI₁ : I₁.card = b
  · rw [ite_eq_left (mem_powersetCard.mpr ⟨subset_univ _, hI₁⟩), Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    have hcount : (s.filter (fun p ↦ p.1 = I₁)).card = (n + 1 - b).choose b := by
      have hbij :
          (s.filter (fun p ↦ p.1 = I₁)).card = ((Finset.univ \ I₁).powersetCard b).card := by
        refine Finset.card_nbij' (fun p ↦ p.2) (fun I₂ ↦ (I₁, I₂)) ?_ ?_ ?_ ?_
        · intro p hp
          rw [mem_coe, mem_filter, mem_disjointPairFinset_iff] at hp
          rcases hp with ⟨⟨_, hp2, hdisj⟩, rfl⟩
          exact mem_coe.mpr (mem_powersetCard.mpr
            ⟨Finset.subset_sdiff.mpr ⟨subset_univ _, hdisj.symm⟩, hp2⟩)
        · intro I₂ hI₂
          rw [mem_coe, mem_powersetCard] at hI₂
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_disjointPairFinset_iff.mpr
            ⟨hI₁, hI₂.2, (Finset.subset_sdiff.mp hI₂.1).2.symm⟩, rfl⟩)
        · intro p hp; rw [mem_coe, mem_filter] at hp; exact Prod.ext hp.2.symm rfl
        · intro _ _; rfl
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (subset_univ I₁),
        Finset.card_univ, Fintype.card_fin, hI₁]
    rw [hcount, card_disjointPairFinset]
    have hne0 : ((n + 1 - b).choose b : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : b ≤ n + 1 - b)).ne'
    have hntop : ((n + 1 - b).choose b : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr hntop) (Or.inr hne0),
      mul_assoc, ENNReal.inv_mul_cancel hne0 hntop, mul_one]
  · rw [ite_eq_right (fun h ↦ absurd (mem_powersetCard.mp h).2 hI₁)]
    have hempty : s.filter (fun p ↦ p.1 = I₁) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun p hp heq ↦ ?_
      rw [mem_disjointPairFinset_iff] at hp
      exact hI₁ (heq ▸ hp.1)
    simp [hempty]

/-- The overlap cardinality `p ↦ (I ∩ p.1).card` under `uniformOn (disjointPairFinset n b)` has
the hypergeometric distribution `hypergeometricMeasure (n + 1) b I.card` when `2 * b ≤ n + 1`. -/
theorem map_card_inter_uniformOn_disjointPairFinset {n b : ℕ} (hb : 2 * b ≤ n + 1)
    (I : Finset (Fin (n + 1))) :
    (ProbabilityTheory.uniformOn (disjointPairFinset n b :
        Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).map (fun p ↦ (I ∩ p.1).card) =
      TauCeti.Probability.hypergeometricMeasure (n + 1) b I.card := by
  have hcomp : (fun p : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) ↦ (I ∩ p.1).card) =
      (fun u : Finset (Fin (n + 1)) ↦ (u ∩ I).card) ∘ Prod.fst := by
    ext p; simp [Finset.inter_comm]
  rw [hcomp, ← Measure.map_map Measurable.of_discrete measurable_fst,
    map_fst_uniformOn_disjointPairFinset hb,
    Finset.map_card_inter_uniformOn_powersetCard Finset.univ I b, Finset.card_univ,
    Fintype.card_fin, Finset.univ_inter, TauCeti.Probability.hypergeometricMeasure_comm]

/-- Symmetric form `hypergeometricMeasure (n + 1) I.card b` of
`map_card_inter_uniformOn_disjointPairFinset`. -/
theorem map_card_inter_uniformOn_disjointPairFinset_eq_sample {n b : ℕ} (hb : 2 * b ≤ n + 1)
    (I : Finset (Fin (n + 1))) :
    (ProbabilityTheory.uniformOn (disjointPairFinset n b :
        Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).map (fun p ↦ (I ∩ p.1).card) =
      TauCeti.Probability.hypergeometricMeasure (n + 1) I.card b := by
  rw [map_card_inter_uniformOn_disjointPairFinset hb,
    TauCeti.Probability.hypergeometricMeasure_comm]

/-- Real singleton mass of the hypergeometric overlap law when `2 * b = n + 1`. -/
theorem map_card_inter_uniformOn_disjointPairFinset_real_singleton {n b h₁ : ℕ}
    (hb : 2 * b = n + 1) (I : Finset (Fin (n + 1))) (hh₁ : h₁ ≤ I.card) :
    ((ProbabilityTheory.uniformOn (disjointPairFinset n b :
          Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).map
        (fun p ↦ (I ∩ p.1).card)).real {h₁} =
      (b.choose h₁ : ℝ) * (b.choose (I.card - h₁) : ℝ) / ((n + 1).choose I.card : ℝ) := by
  rw [map_card_inter_uniformOn_disjointPairFinset (by omega),
    TauCeti.Probability.hypergeometricMeasure_real_singleton (by omega : b ≤ n + 1),
    ite_eq_left hh₁, show n + 1 - b = b by omega]

/-- Expected overlap count under `hypergeometricMeasure (n + 1) b l` when `2 * b = n + 1` and
`l ≤ n + 1` equals `l / 2`. -/
theorem integral_id_map_cast_hypergeometricMeasure_half {n b l : ℕ}
    (hb : 2 * b = n + 1) (hl : l ≤ n + 1) :
    ∫ x, x ∂((TauCeti.Probability.hypergeometricMeasure (n + 1) b l).map (Nat.cast : ℕ → ℝ)) =
      (l : ℝ) / 2 := by
  rw [TauCeti.Probability.integral_id_map_cast_hypergeometricMeasure (by omega : b ≤ n + 1) hl]
  have hb_pos : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < b).ne'
  rw [show ((n + 1 : ℕ) : ℝ) = 2 * (b : ℝ) by exact_mod_cast hb.symm]
  field_simp

/-- Expected size of `I ∩ p.1` under uniform sampling on `disjointPairFinset n b` when
`2 * b = n + 1` equals `#I / 2`. -/
theorem integral_card_inter_uniformOn_disjointPairFinset {n b : ℕ} (hb : 2 * b = n + 1)
    (I : Finset (Fin (n + 1))) :
    ∫ p, ((I ∩ p.1).card : ℝ)
        ∂ProbabilityTheory.uniformOn (disjointPairFinset n b :
          Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))) =
      (I.card : ℝ) / 2 := by
  have hlaw :
      (ProbabilityTheory.uniformOn (disjointPairFinset n b :
          Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).map
          (fun p ↦ ((I ∩ p.1).card : ℝ)) =
        (TauCeti.Probability.hypergeometricMeasure (n + 1) b I.card).map
          (Nat.cast : ℕ → ℝ) := by
    have hcomp :
        (fun p : Finset (Fin (n + 1)) × Finset (Fin (n + 1)) ↦ ((I ∩ p.1).card : ℝ)) =
          (Nat.cast : ℕ → ℝ) ∘ (fun p ↦ (I ∩ p.1).card) := rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      map_card_inter_uniformOn_disjointPairFinset (by omega)]
  have hint :
      ∫ p, ((I ∩ p.1).card : ℝ)
          ∂ProbabilityTheory.uniformOn (disjointPairFinset n b :
            Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1)))) =
        ∫ x, x ∂(ProbabilityTheory.uniformOn (disjointPairFinset n b :
            Set (Finset (Fin (n + 1)) × Finset (Fin (n + 1))))).map
          (fun p ↦ ((I ∩ p.1).card : ℝ)) := by
    simpa using (integral_map (f := fun x : ℝ ↦ x)
      (Finset.aemeasurable_uniformOn_finset _ _) aestronglyMeasurable_id).symm
  rw [hint, hlaw]
  exact integral_id_map_cast_hypergeometricMeasure_half hb
    (by simpa using (Finset.card_le_univ I))

/-! ### 4. Parameter Sensitivity and Optimal Split `(h₁, h₂)` (Section 3.3.1) -/

/-- Binomial rearrangement identity:
`C(b, x) * C(b, l - x) * C(2 * b, b) = C(l, x) * C(2 * b - l, b - x) * C(2 * b, l)`
for `x ≤ l ≤ b`. -/
theorem binomial_rearrangement_identity {b l x : ℕ} (hxl : x ≤ l) (hlb : l ≤ b) :
    b.choose x * b.choose (l - x) * (2 * b).choose b =
      l.choose x * (2 * b - l).choose (b - x) * (2 * b).choose l := by
  have h := Nat.add_choose_mul_choose_mul_choose (i := b) (j := b) (r := x) (s := l - x)
    (by omega)
  have hsymm : (2 * b - l).choose (b - (l - x)) = (2 * b - l).choose (b - x) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [← Nat.two_mul b, Nat.add_sub_cancel' hxl, hsymm] at h
  calc
    b.choose x * b.choose (l - x) * (2 * b).choose b
        = (2 * b).choose b * b.choose x * b.choose (l - x) := by ring
    _ = (2 * b).choose l * l.choose x * (2 * b - l).choose (b - x) := h
    _ = l.choose x * (2 * b - l).choose (b - x) * (2 * b).choose l := by ring

/-- Domain $J_\ell = \{(x, y) \in \mathbb{Z}^2 : x + y = \ell,\, 0 \le x \le y\}$ for splitting a
local Hamming weight $\ell$. -/
def halfSplitDomain (l : ℕ) : Set (ℤ × ℤ) :=
  {p | p.1 + p.2 = (l : ℤ) ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2}

theorem halfSplitDomain_def (l : ℕ) :
    halfSplitDomain l = {p | p.1 + p.2 = (l : ℤ) ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2} :=
  rfl

@[simp, grind =]
theorem mem_halfSplitDomain_iff {l : ℕ} {p : ℤ × ℤ} :
    p ∈ halfSplitDomain l ↔ p.1 + p.2 = (l : ℤ) ∧ 0 ≤ p.1 ∧ p.1 ≤ p.2 :=
  Iff.rfl

/-- The balanced split `(⌊l / 2⌋, ⌈l / 2⌉)` belongs to `halfSplitDomain l`. -/
theorem half_pair_mem_halfSplitDomain (l : ℕ) :
    (((l / 2 : ℕ) : ℤ), (((l + 1) / 2 : ℕ) : ℤ)) ∈ halfSplitDomain l := by
  rw [mem_halfSplitDomain_iff]
  dsimp only
  refine ⟨?_, by positivity, ?_⟩
  · exact_mod_cast (by omega : l / 2 + (l + 1) / 2 = l)
  · exact_mod_cast (by omega : l / 2 ≤ (l + 1) / 2)

/-- Rational success probability
`splitSuccessProb n b l (x, y) = C(b, x) * C(b, y) / C(n + 1, l)`. -/
def splitSuccessProb (n b l : ℕ) (p : ℤ × ℤ) : ℚ :=
  (b.choose p.1.toNat * b.choose p.2.toNat : ℚ) / ((n + 1).choose l : ℚ)

theorem splitSuccessProb_def (n b l : ℕ) (p : ℤ × ℤ) :
    splitSuccessProb n b l p =
      (b.choose p.1.toNat * b.choose p.2.toNat : ℚ) / ((n + 1).choose l : ℚ) :=
  rfl

@[simp, grind =]
theorem splitSuccessProb_apply (n b l : ℕ) (x y : ℤ) :
    splitSuccessProb n b l (x, y) =
      (b.choose x.toNat * b.choose y.toNat : ℚ) / ((n + 1).choose l : ℚ) :=
  rfl

/-- Balanced split maximizes `splitSuccessProb` on `halfSplitDomain l` whenever `l ≤ b` and
`2 * b ≤ n`. -/
theorem splitSuccessProb_le_half_pair {n b l : ℕ}
    (hlb : l ≤ b) (hbn : 2 * b ≤ n) {p : ℤ × ℤ} (hp : p ∈ halfSplitDomain l) :
    splitSuccessProb n b l p ≤
      splitSuccessProb n b l (((l / 2 : ℕ) : ℤ), (((l + 1) / 2 : ℕ) : ℤ)) := by
  rw [mem_halfSplitDomain_iff] at hp
  rcases hp with ⟨hsum, h0, hle⟩
  let x := p.1.toNat
  let y := p.2.toNat
  have hx0 : (x : ℤ) = p.1 := Int.toNat_of_nonneg h0
  have hy0 : (y : ℤ) = p.2 := Int.toNat_of_nonneg (h0.trans hle)
  have hy_eq : y = l - x := by omega
  have hx_le : x ≤ l := by omega
  have hhalf_sum : (l + 1) / 2 = l - l / 2 := by omega
  rw [splitSuccessProb_def, splitSuccessProb_def]
  simp only [Int.toNat_natCast]
  change (b.choose x * b.choose y : ℚ) / ((n + 1).choose l : ℚ) ≤
    (b.choose (l / 2) * b.choose ((l + 1) / 2) : ℚ) / ((n + 1).choose l : ℚ)
  rw [hy_eq, hhalf_sum]
  have hden_pos : (0 : ℚ) < ((n + 1).choose l : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : l ≤ n + 1)
  rw [div_le_div_iff_of_pos_right hden_pos]
  norm_cast
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (by omega : b ≤ 2 * b))
  rw [binomial_rearrangement_identity hx_le hlb,
    binomial_rearrangement_identity (Nat.div_le_self l 2) hlb]
  have h1 : l.choose x ≤ l.choose (l / 2) := Nat.choose_le_middle x l
  have h2 : (2 * b - l).choose (b - x) ≤ (2 * b - l).choose (b - l / 2) := by
    refine (Nat.choose_le_middle (b - x) (2 * b - l)).trans_eq ?_
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (2 * b - (k + k)) / 2 = b - (k + k) / 2 by omega]
    · have hsub : 2 * b - (2 * k + 1) - (b - (2 * k + 1) / 2) =
          (2 * b - (2 * k + 1)) / 2 := by omega
      rw [← hsub, Nat.choose_symm (by omega : b - (2 * k + 1) / 2 ≤ 2 * b - (2 * k + 1))]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)

/-- The balanced split `((l / 2 : ℕ), ((l + 1) / 2 : ℕ))` achieves the greatest value of
`splitSuccessProb n b l` over `halfSplitDomain l`. -/
theorem isGreatest_splitSuccessProb_half_pair {n b l : ℕ}
    (hlb : l ≤ b) (hbn : 2 * b ≤ n) :
    IsGreatest (splitSuccessProb n b l '' halfSplitDomain l)
      (splitSuccessProb n b l (((l / 2 : ℕ) : ℤ), (((l + 1) / 2 : ℕ) : ℤ))) :=
  ⟨⟨_, half_pair_mem_halfSplitDomain l, rfl⟩,
    fun _ ⟨_, hp, hq⟩ ↦ hq ▸ splitSuccessProb_le_half_pair hlb hbn hp⟩

private lemma choose_succ_mul_choose_le {n b k l : ℕ} (hbn : 2 * b ≤ n) (hl : l + 1 ≤ 2 * b)
    (hk1 : 2 * k ≤ l) (hk2 : l ≤ 2 * k + 1) :
    b.choose (k + 1) * (n + 1).choose l ≤ b.choose k * (n + 1).choose (l + 1) := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (k + 1) * (l + 1))
  have hcb := Nat.choose_succ_right_eq b k
  have hcn := Nat.choose_succ_right_eq (n + 1) l
  have hcmp : (b - k) * (l + 1) ≤ (k + 1) * (n + 1 - l) := by
    zify [show k ≤ b by omega, show l ≤ n + 1 by omega]; nlinarith
  calc
    b.choose (k + 1) * (n + 1).choose l * ((k + 1) * (l + 1))
        = (b.choose (k + 1) * (k + 1)) * (n + 1).choose l * (l + 1) := by ring
    _ = b.choose k * (n + 1).choose l * ((b - k) * (l + 1)) := by rw [hcb]; ring
    _ ≤ b.choose k * (n + 1).choose l * ((k + 1) * (n + 1 - l)) := Nat.mul_le_mul_left _ hcmp
    _ = b.choose k * ((n + 1).choose l * (n + 1 - l)) * (k + 1) := by ring
    _ = b.choose k * (n + 1).choose (l + 1) * ((k + 1) * (l + 1)) := by rw [← hcn]; ring

private lemma splitSuccessProb_succ_l_le {n b l : ℕ} (hbn : 2 * b ≤ n) :
    splitSuccessProb n b (l + 1) ((((l + 1) / 2 : ℕ) : ℤ), (((l + 2) / 2 : ℕ) : ℤ)) ≤
      splitSuccessProb n b l (((l / 2 : ℕ) : ℤ), (((l + 1) / 2 : ℕ) : ℤ)) := by
  rw [splitSuccessProb_apply, splitSuccessProb_apply]
  simp only [Int.toNat_natCast]
  by_cases hl : l + 1 ≤ 2 * b
  · have hden1 : (0 : ℚ) < ((n + 1).choose (l + 1) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : l + 1 ≤ n + 1)
    have hden2 : (0 : ℚ) < ((n + 1).choose l : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : l ≤ n + 1)
    rw [div_le_div_iff₀ hden1 hden2]
    norm_cast
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k + 1) / 2 = k by omega, show (k + k + 2) / 2 = k + 1 by omega,
        show (k + k) / 2 = k by omega]
      have h := choose_succ_mul_choose_le hbn hl (by omega : 2 * k ≤ k + k) (by omega)
      nlinarith [Nat.zero_le (b.choose k)]
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show (2 * k + 1 + 2) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
      have h := choose_succ_mul_choose_le hbn hl (by omega : 2 * k ≤ 2 * k + 1) (by omega)
      nlinarith [Nat.zero_le (b.choose (k + 1))]
  · rw [Nat.choose_eq_zero_of_lt (by omega : b < (l + 2) / 2)]
    simp only [Nat.cast_zero, mul_zero, zero_div]
    positivity

/-- Parameter sensitivity for `splitSuccessProb`: for `l ≤ 2 * b` and `2 * b ≤ n`,
incrementing `b ↦ b + 1` yields a strictly higher success probability than incrementing
`l ↦ l + 1`. -/
theorem prob_inc_b_gt_inc_h {n b l : ℕ} (hlb : l ≤ 2 * b) (hbn : 2 * b ≤ n) :
    splitSuccessProb n b (l + 1) ((((l + 1) / 2 : ℕ) : ℤ), (((l + 2) / 2 : ℕ) : ℤ)) <
      splitSuccessProb n (b + 1) l (((l / 2 : ℕ) : ℤ), (((l + 1) / 2 : ℕ) : ℤ)) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · have h1 : (0 + 1) / 2 = 0 := rfl
    have h2 : (0 + 2) / 2 = 1 := rfl
    rw [splitSuccessProb_apply, splitSuccessProb_apply]
    simp only [Int.toNat_natCast]
    rw [h1, h2]
    simp only [Nat.zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul,
      div_one]
    rw [div_lt_one (by positivity : (0 : ℚ) < ((n + 1 : ℕ) : ℚ))]
    exact_mod_cast (by omega : b < n + 1)
  · refine (splitSuccessProb_succ_l_le hbn).trans_lt ?_
    rw [splitSuccessProb_apply, splitSuccessProb_apply]
    simp only [Int.toNat_natCast]
    have hden_pos : (0 : ℚ) < ((n + 1).choose l : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : l ≤ n + 1)
    rw [div_lt_div_iff_of_pos_right hden_pos]
    norm_cast
    have ha_pos : 0 < b.choose (l / 2) := Nat.choose_pos (by omega)
    have ha_le : b.choose (l / 2) ≤ (b + 1).choose (l / 2) := Nat.choose_le_succ b (l / 2)
    have hb_lt : b.choose ((l + 1) / 2) < (b + 1).choose ((l + 1) / 2) := by
      rw [Nat.choose_succ_left b ((l + 1) / 2) (by omega)]
      exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb_lt ha_pos)
      (Nat.mul_le_mul_right _ ha_le)

/-- Concrete parameter-sensitivity witness (`n = 23000`, `b = 35`): for every Hamming weight
`l < 35`, increasing `b` to `36` gives a strictly higher success probability than increasing `l` to
`l + 1`. -/
theorem fig3_concrete_inc_b_gt_inc_h {l : ℕ} (hl : l < 35) :
    splitSuccessProb 23000 35 (l + 1) ((((l + 1) / 2 : ℕ) : ℤ), (((l + 2) / 2 : ℕ) : ℤ)) <
      splitSuccessProb 23000 36 l (((l / 2 : ℕ) : ℤ), (((l + 1) / 2 : ℕ) : ℤ)) :=
  prob_inc_b_gt_inc_h (by omega) (by omega)

/-! ### 5. Expected `r`-Multicollisions (Section 3.4, Lemma 3.8) -/

/-- Number of `r`-element subsets `S ⊆ Fin n` on which `f : Fin n → Fin m` is constant
(`r`-multicollisions). -/
def multiCollisionCount (n m r : ℕ) (f : Fin n → Fin m) : ℕ :=
  ((Finset.univ.powersetCard r).filter (fun S ↦ ∀ i ∈ S, ∀ j ∈ S, f i = f j)).card

theorem multiCollisionCount_def (n m r : ℕ) (f : Fin n → Fin m) :
    multiCollisionCount n m r f =
      ((Finset.univ.powersetCard r).filter (fun S ↦ ∀ i ∈ S, ∀ j ∈ S, f i = f j)).card :=
  rfl

private lemma card_const_on_subset {n m r : ℕ} (hr : 1 ≤ r)
    {S : Finset (Fin n)} (hS : S.card = r) :
    (Finset.univ.filter (fun f : Fin n → Fin m ↦ ∀ i ∈ S, ∀ j ∈ S, f i = f j)).card =
      m * m ^ (n - r) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (hS ▸ hr)
  let i₀ : Fin n := S.min' hSne
  have hi₀ : i₀ ∈ S := Finset.min'_mem S hSne
  have hbij :
      (Finset.univ.filter (fun f : Fin n → Fin m ↦ ∀ i ∈ S, ∀ j ∈ S, f i = f j)).card =
        Fintype.card (Fin m × (↥(Finset.univ \ S) → Fin m)) := by
    rw [← Finset.card_univ]
    refine Finset.card_nbij'
      (fun f ↦ (f i₀, fun j : ↥(Finset.univ \ S) ↦ f j.1))
      (fun q i ↦ if hi : i ∈ S then q.1 else q.2 ⟨i, Finset.mem_sdiff.mpr ⟨mem_univ i, hi⟩⟩)
      (fun _ _ ↦ mem_coe.mpr (mem_univ _)) ?_ ?_ ?_
    · intro q _
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun i hi j hj ↦ ?_⟩)
      simp [hi, hj]
    · intro f hf
      rw [mem_coe, mem_filter] at hf
      funext i
      by_cases hi : i ∈ S
      · simp [hi, hf.2 i₀ hi₀ i hi]
      · simp [hi]
    · intro q _
      refine Prod.ext (by simp [hi₀]) (funext fun j ↦ ?_)
      simp [(Finset.mem_sdiff.mp j.2).2]
  rw [hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Finset.card_sdiff_of_subset (subset_univ S), Finset.card_univ, Fintype.card_fin, hS]

/-- Exact expected number of `r`-multicollisions: for `1 ≤ r` and `1 ≤ m`, the expectation of
`multiCollisionCount n m r` under uniform sampling of `f : Fin n → Fin m` equals
`C(n, r) / m ^ (r - 1)`. -/
theorem integral_multiCollisionCount_uniformOn {n m r : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ∫ f, (multiCollisionCount n m r f : ℝ)
        ∂ProbabilityTheory.uniformOn (Set.univ : Set (Fin n → Fin m)) =
      (n.choose r : ℝ) / (m : ℝ) ^ (r - 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  have hsum :
      ∑ f : Fin n → Fin m, multiCollisionCount n m r f = n.choose r * (m * m ^ (n - r)) := by
    calc
      ∑ f : Fin n → Fin m, multiCollisionCount n m r f
          = ∑ f : Fin n → Fin m, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              if ∀ i ∈ S, ∀ j ∈ S, f i = f j then 1 else 0 := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [multiCollisionCount_def, Finset.card_filter]
      _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∑ f : Fin n → Fin m,
              if ∀ i ∈ S, ∀ j ∈ S, f i = f j then 1 else 0 := Finset.sum_comm
      _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, m * m ^ (n - r) := by
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            rw [← Finset.card_filter]
            exact card_const_on_subset hr (mem_powersetCard.mp hS).2
      _ = n.choose r * (m * m ^ (n - r)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
  have hsumR :
      (∑ f : Fin n → Fin m, (multiCollisionCount n m r f : ℝ)) =
        ((n.choose r * (m * m ^ (n - r)) : ℕ) : ℝ) := by exact_mod_cast hsum
  rw [hsumR]
  by_cases hrn : r ≤ n
  · have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [inv_mul_eq_div]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hm_ne) (pow_ne_zero _ hm_ne)]
    have hpow : (m : ℝ) * (m : ℝ) ^ (n - r) * (m : ℝ) ^ (r - 1) = (m : ℝ) ^ n := by
      calc
        (m : ℝ) * (m : ℝ) ^ (n - r) * (m : ℝ) ^ (r - 1)
            = (m : ℝ) ^ (1 + (n - r) + (r - 1)) := by
              rw [← pow_one (m : ℝ), pow_add, pow_add]; simp only [pow_one]
        _ = (m : ℝ) ^ n := by congr 1; omega
    calc
      (n.choose r : ℝ) * ((m : ℝ) * (m : ℝ) ^ (n - r)) * (m : ℝ) ^ (r - 1)
          = (n.choose r : ℝ) * ((m : ℝ) * (m : ℝ) ^ (n - r) * (m : ℝ) ^ (r - 1)) := by ring
      _ = (n.choose r : ℝ) * (m : ℝ) ^ n := by rw [hpow]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hrn)]

/-- Upper bound `C(n, r) / m ^ (r - 1) ≤ n ^ r / (r ! * m ^ (r - 1))` connecting the exact
multicollision expectation to its factorial approximation. -/
theorem expected_multiCollision_le (n m r : ℕ) :
    (n.choose r : ℝ) / (m : ℝ) ^ (r - 1) ≤
      (n : ℝ) ^ r / ((Nat.factorial r : ℝ) * (m : ℝ) ^ (r - 1)) := by
  have hle_nat : n.choose r * Nat.factorial r ≤ n ^ r := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n r
  have hle : (n.choose r : ℝ) * (Nat.factorial r : ℝ) ≤ (n : ℝ) ^ r := by exact_mod_cast hle_nat
  have hfac_ne : (Nat.factorial r : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  calc
    (n.choose r : ℝ) / (m : ℝ) ^ (r - 1)
        = ((n.choose r : ℝ) * (Nat.factorial r : ℝ)) /
            ((Nat.factorial r : ℝ) * (m : ℝ) ^ (r - 1)) := by
          rw [mul_comm (n.choose r : ℝ), mul_div_mul_left _ _ hfac_ne]
    _ ≤ (n : ℝ) ^ r / ((Nat.factorial r : ℝ) * (m : ℝ) ^ (r - 1)) :=
          div_le_div_of_nonneg_right hle (by positivity)

/-- Asymptotic accuracy of the multicollision approximation: for fixed `r : ℕ` and `1 ≤ m`, the
ratio of `C(n, r) / m ^ (r - 1)` to `n ^ r / (r ! * m ^ (r - 1))` tends to `1` as `n → ∞`. -/
theorem tendsto_multiCollision_ratio_one {m r : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((n.choose r : ℝ) / (m : ℝ) ^ (r - 1)) /
          ((n : ℝ) ^ r / ((Nat.factorial r : ℝ) * (m : ℝ) ^ (r - 1))))
      Filter.atTop (𝓝 1) := by
  have hterm : ∀ i : ℕ,
      Filter.Tendsto (fun n : ℕ ↦ 1 - (i : ℝ) / (n : ℝ)) Filter.atTop (𝓝 (1 - 0)) :=
    fun i ↦ tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hprod :
      Filter.Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ)))
        Filter.atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (Finset.range r) (fun i _ ↦ hterm i)
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max r 1)] with n hn
  have hrn : r ≤ n := le_trans (le_max_left _ _) hn
  have hn_ne : (n : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)).ne'
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hmpow_ne : (m : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero _ hm_ne
  have hfac_ne : (Nat.factorial r : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hdesc : (n.descFactorial r : ℝ) = ∏ i ∈ Finset.range r, ((n : ℝ) - (i : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range]
    push_cast
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hrn)]
  have hfactor :
      ∏ i ∈ Finset.range r, ((n : ℝ) - (i : ℝ)) =
        (n : ℝ) ^ r * ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ)) := by
    calc
      ∏ i ∈ Finset.range r, ((n : ℝ) - (i : ℝ))
          = ∏ i ∈ Finset.range r, ((n : ℝ) * (1 - (i : ℝ) / (n : ℝ))) :=
            Finset.prod_congr rfl fun i _ ↦ by field_simp
      _ = (∏ _ ∈ Finset.range r, (n : ℝ)) * ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ)) :=
            Finset.prod_mul_distrib
      _ = (n : ℝ) ^ r * ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ)) := by
            simp [Finset.prod_const, Finset.card_range]
  have hmul : (n.choose r : ℝ) * (Nat.factorial r : ℝ) = (n.descFactorial r : ℝ) := by
    exact_mod_cast ((Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n r).symm)
  calc
    ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ))
        = ((n : ℝ) ^ r * ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (n : ℝ))) / (n : ℝ) ^ r := by
          field_simp
    _ = (n.descFactorial r : ℝ) / (n : ℝ) ^ r := by rw [← hfactor, ← hdesc]
    _ = ((n.choose r : ℝ) * (Nat.factorial r : ℝ)) / (n : ℝ) ^ r := by rw [hmul]
    _ = ((n.choose r : ℝ) / (m : ℝ) ^ (r - 1)) /
          ((n : ℝ) ^ r / ((Nat.factorial r : ℝ) * (m : ℝ) ^ (r - 1))) := by
          field_simp

end Papers.arxiv_2002_07095
