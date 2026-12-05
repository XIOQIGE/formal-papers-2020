module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, "A new approach to the Dyson
   rank conjectures", arXiv:2012.06676, https://arxiv.org/abs/2012.06676, DOI:
   https://doi.org/10.1007/s11139-021-00530-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06676.Defs
import PaperLib.Combinatorics.Enumerative.Partition
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Partitions

/-!
# Basic Identities for the Two-Variable Dyson Rank Generating Function

This module establishes the foundational combinatorial, formal power series, analytic, and
cyclotomic properties of the Dyson rank generating function $R(z; q)$ used in Frank Garvan's paper
*"A new approach to the Dyson rank conjectures"* (`arXiv:2012.06676`).

## Main results

* `rankCount_neg`, `rankCountMod_neg`, `rankGenSeries_inv`: conjugate symmetry
  $N(-m, n) = N(m, n)$, $N(-r, m, n) = N(r, m, n)$, and $R(z^{-1}; X) = R(z; X)$.
* `rankGenSeries_eq_tsum`: Durfee-square formal power series identity
  $R(z; X) = \sum_{k=0}^\infty \frac{X^{k^2}}{(zX; X)_k (z^{-1}X; X)_k}$.
* `summable_rankGenSeries_eval`, `tsum_coeff_rankGenSeries_eq_rankGen`: analytic convergence and
  identification of the evaluated formal series with `rankGen z q`.
* `rankGenSeries_one_mul_pentagonal`: specialization $R(1; X) \cdot (X; X)_\infty = 1$.
* `coeff_rankGenSeries_zeta5`, `coeff_rankGenSeries_zeta7`, `rankCountMod_eq_of_sum_zeta5_eq_zero`,
  `dysonMod5_of_dissect_eq_zero`, `dissect_five_four_iff_expand_two`: mod-5 and mod-7 root-of-unity
  expansions and equivalence of Dyson's mod-5 rank conjecture with
  $U_{5,4}(R(\zeta_5; X)) = 0$ and $U_{5,3}(R(\zeta_5; X^2)) = 0$.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open PowerSeries

public section

/-! ### Section 1: Conjugate symmetry of Dyson rank -/

private lemma multiset_le_fold_max {s : Multiset ℕ} {a : ℕ} (ha : a ∈ s) :
    a ≤ s.fold max 0 := by
  induction s using Multiset.induction_on with
  | empty => exact absurd ha (Multiset.notMem_zero a)
  | cons b t ih =>
    rw [Multiset.fold_cons_left]
    rcases Multiset.mem_cons.mp ha with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

private lemma multiset_fold_max_le {s : Multiset ℕ} {M : ℕ} (h : ∀ a ∈ s, a ≤ M) :
    s.fold max 0 ≤ M := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    rw [Multiset.fold_cons_left]
    exact max_le (h b (Multiset.mem_cons_self b t))
      (ih fun a ha => h a (Multiset.mem_cons_of_mem ha))

private lemma fold_max_eq_rowLen_zero {n : ℕ} (p : Nat.Partition n) :
    p.parts.fold max 0 = (YoungDiagram.ofPartition p).rowLen 0 := by
  rw [YoungDiagram.rowLen_ofPartition]
  have hcoe : (p.parts.sort (· ≥ ·) : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
  have hpair : (p.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  cases hl : p.parts.sort (· ≥ ·) with
  | nil =>
    rw [hl] at hcoe
    simp [← hcoe]
  | cons a t =>
    rw [hl] at hcoe hpair
    simp only [List.getD_cons_zero]
    apply le_antisymm
    · apply multiset_fold_max_le
      intro b hb
      rw [← hcoe, Multiset.mem_coe, List.mem_cons] at hb
      rcases hb with rfl | ht
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpair).1 b ht
    · apply multiset_le_fold_max
      rw [← hcoe, Multiset.mem_coe]
      exact List.mem_cons_self

private lemma dysonRank_eq_rowLen_sub_colLen {n : ℕ} (p : Nat.Partition n) :
    dysonRank p =
      ((YoungDiagram.ofPartition p).rowLen 0 : ℤ) -
        ((YoungDiagram.ofPartition p).colLen 0 : ℤ) := by
  rw [dysonRank_def, fold_max_eq_rowLen_zero, YoungDiagram.colLen_zero_ofPartition]

private lemma dysonRank_conjugate {n : ℕ} (p : Nat.Partition n) :
    dysonRank p.conjugate = -dysonRank p := by
  rw [dysonRank_eq_rowLen_sub_colLen, dysonRank_eq_rowLen_sub_colLen,
    YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_transpose]
  ring

/-- Conjugate symmetry of partition rank counts: $N(-m, n) = N(m, n)$. -/
theorem rankCount_neg (m : ℤ) (n : ℕ) : rankCount (-m) n = rankCount m n := by
  rw [rankCount_def, rankCount_def]
  refine Finset.card_bij (fun p _ => p.conjugate) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [dysonRank_conjugate, hp, neg_neg]
  · intro p₁ _ p₂ _ h
    have := congr_arg Nat.Partition.conjugate h
    simpa only [Nat.Partition.conjugate_conjugate] using this
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨p.conjugate, ?_, Nat.Partition.conjugate_conjugate p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [dysonRank_conjugate, hp]

/-- Conjugate symmetry of modular partition rank counts: $N(-r, m, n) = N(r, m, n)$. -/
theorem rankCountMod_neg (r : ℤ) (m n : ℕ) :
    rankCountMod (-r) m n = rankCountMod r m n := by
  rw [rankCountMod_def, rankCountMod_def]
  refine Finset.card_bij (fun p _ => p.conjugate) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [dysonRank_conjugate]
    simpa only [neg_neg] using hp.neg
  · intro p₁ _ p₂ _ h
    have := congr_arg Nat.Partition.conjugate h
    simpa only [Nat.Partition.conjugate_conjugate] using this
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨p.conjugate, ?_, Nat.Partition.conjugate_conjugate p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [dysonRank_conjugate]
    exact hp.neg

/-- Inversion symmetry of the formal Dyson rank generating series:
$R(z^{-1}; X) = R(z; X)$. -/
theorem rankGenSeries_inv (z : ℂ) : rankGenSeries z⁻¹ = rankGenSeries z := by
  ext n
  rw [coeff_rankGenSeries, coeff_rankGenSeries]
  refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro m₁ _ m₂ _ h
    omega
  · intro m hm
    refine ⟨-m, ?_, neg_neg m⟩
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro m _
    rw [rankCount_neg, inv_zpow, zpow_neg]

/-! ### Section 2: Durfee-square generating function and analytic bridge -/

private noncomputable def restrictedParts (d n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p => ∀ a ∈ p.parts, a ≤ d

private noncomputable def restrictedGen (w : ℂ) (d : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ p ∈ restrictedParts d n, w ^ p.parts.card

private lemma coeff_restrictedGen (w : ℂ) (d n : ℕ) :
    coeff n (restrictedGen w d) = ∑ p ∈ restrictedParts d n, w ^ p.parts.card := by
  rw [restrictedGen, coeff_mk]

private lemma restrictedGen_zero (w : ℂ) : restrictedGen w 0 = 1 := by
  ext n
  rw [coeff_restrictedGen, PowerSeries.coeff_one]
  cases n with
  | zero =>
    simp only [↓reduceIte, restrictedParts]
    have h : (Finset.univ.filter fun p : Nat.Partition 0 =>
        ∀ a ∈ p.parts, a ≤ 0) = Finset.univ := by
      ext p; simp [Nat.Partition.partition_zero_parts]
    rw [h]
    simp [Nat.Partition.partition_zero_parts]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, restrictedParts]
    have h : (Finset.univ.filter fun p : Nat.Partition (n + 1) =>
        ∀ a ∈ p.parts, a ≤ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      have hne : p.parts ≠ 0 := by
        intro h0
        have := p.parts_sum
        rw [h0, Multiset.sum_zero] at this
        omega
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
      have hpos := p.parts_pos ha
      have hle := hp a ha
      omega
    rw [h, Finset.sum_empty]

private lemma restrictedGen_succ_mul (w : ℂ) (d : ℕ) :
    restrictedGen w (d + 1) * (1 - C w * X ^ (d + 1)) = restrictedGen w d := by
  ext n
  rw [mul_sub, mul_one, map_sub,
    show restrictedGen w (d + 1) * (C w * X ^ (d + 1)) =
      C w * (X ^ (d + 1) * restrictedGen w (d + 1)) by ring,
    coeff_C_mul, coeff_X_pow_mul']
  by_cases hle : d + 1 ≤ n
  · simp only [hle, ↓reduceIte, coeff_restrictedGen]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (restrictedParts (d + 1) n)
      (fun p => d + 1 ∈ p.parts) (fun p => w ^ p.parts.card)).symm
    rw [hsplit]
    have hnot : (restrictedParts (d + 1) n).filter (fun p => d + 1 ∉ p.parts) =
        restrictedParts d n := by
      ext p
      simp only [Finset.mem_filter, restrictedParts, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, h2⟩ a ha
        have hle' := h1 a ha
        have hne : a ≠ d + 1 := fun heq => h2 (heq ▸ ha)
        omega
      · intro h1
        refine ⟨fun a ha => le_trans (h1 a ha) (Nat.le_succ d), fun hmem => ?_⟩
        have := h1 (d + 1) hmem
        omega
    have hmem : ∑ p ∈ (restrictedParts (d + 1) n).filter (fun p => d + 1 ∈ p.parts),
        w ^ p.parts.card =
        w * ∑ q ∈ restrictedParts (d + 1) (n - (d + 1)), w ^ q.parts.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun p hp =>
          { parts := p.parts.erase (d + 1)
            parts_pos := fun ha => p.parts_pos (Multiset.mem_of_mem_erase ha)
            parts_sum := by
              have hmem' : d + 1 ∈ p.parts := (Finset.mem_filter.mp hp).2
              have hsum := Multiset.sum_cons (d + 1) (p.parts.erase (d + 1))
              rw [Multiset.cons_erase hmem', p.parts_sum] at hsum
              omega })
        ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, restrictedParts, Finset.mem_univ, true_and] at hp ⊢
        intro a ha
        exact hp.1 a (Multiset.mem_of_mem_erase ha)
      · intro p₁ hp₁ p₂ hp₂ h
        have hm₁ : d + 1 ∈ p₁.parts := (Finset.mem_filter.mp hp₁).2
        have hm₂ : d + 1 ∈ p₂.parts := (Finset.mem_filter.mp hp₂).2
        have heq : p₁.parts.erase (d + 1) = p₂.parts.erase (d + 1) :=
          congr_arg Nat.Partition.parts h
        ext1
        rw [← Multiset.cons_erase hm₁, ← Multiset.cons_erase hm₂, heq]
      · intro q hq
        simp only [restrictedParts, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        let p : Nat.Partition n :=
          { parts := (d + 1) ::ₘ q.parts
            parts_pos := fun ha => by
              rcases Multiset.mem_cons.mp ha with rfl | hqa
              · omega
              · exact q.parts_pos hqa
            parts_sum := by
              rw [Multiset.sum_cons, q.parts_sum]
              omega }
        refine ⟨p, ?_, ?_⟩
        · simp only [Finset.mem_filter, restrictedParts, Finset.mem_univ, true_and, p]
          refine ⟨fun a ha => ?_, Multiset.mem_cons_self (d + 1) q.parts⟩
          rcases Multiset.mem_cons.mp ha with rfl | hqa
          · exact le_rfl
          · exact hq a hqa
        · ext1
          exact Multiset.erase_cons_head (d + 1) q.parts
      · intro p hp
        have hmem' : d + 1 ∈ p.parts := (Finset.mem_filter.mp hp).2
        have hcard : p.parts.card = (p.parts.erase (d + 1)).card + 1 := by
          conv_lhs => rw [← Multiset.cons_erase hmem']
          rw [Multiset.card_cons]
        rw [hcard, pow_succ']
    rw [hnot, hmem]
    ring
  · simp only [hle, ↓reduceIte, mul_zero, sub_zero, coeff_restrictedGen]
    congr 1
    ext p
    simp only [restrictedParts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _ a ha
      have := Nat.Partition.le_of_mem_parts ha
      omega
    · intro h a ha
      exact le_trans (h a ha) (Nat.le_succ d)

private lemma restrictedGen_mul_qPochPS (w : ℂ) (d : ℕ) :
    restrictedGen w d * qPochPS (C w * X) X d = 1 := by
  induction d with
  | zero => rw [restrictedGen_zero, qPochPS_zero, mul_one]
  | succ d ih =>
    rw [qPochPS_succ,
      show C w * X * X ^ d = C w * X ^ (d + 1) by rw [mul_assoc, ← pow_succ'],
      mul_comm (qPochPS (C w * X) X d), ← mul_assoc, restrictedGen_succ_mul, ih]

private lemma restrictedGen_eq_invOfUnit (w : ℂ) (d : ℕ) :
    restrictedGen w d = invOfUnit (qPochPS (C w * X) X d) 1 := by
  have hcc : constantCoeff (qPochPS (C w * X) X d) = 1 :=
    constantCoeff_qPochPS (by simp) d
  calc restrictedGen w d
      = restrictedGen w d *
          (qPochPS (C w * X) X d * invOfUnit (qPochPS (C w * X) X d) 1) := by
        rw [PowerSeries.mul_invOfUnit _ 1 (by simpa using hcc), mul_one]
    _ = (restrictedGen w d * qPochPS (C w * X) X d) *
          invOfUnit (qPochPS (C w * X) X d) 1 := by
        rw [mul_assoc]
    _ = invOfUnit (qPochPS (C w * X) X d) 1 := by
        rw [restrictedGen_mul_qPochPS, one_mul]

private lemma rowLen_zero_ofPartition_le_iff {n d : ℕ} (p : Nat.Partition n) :
    (YoungDiagram.ofPartition p).rowLen 0 ≤ d ↔ ∀ a ∈ p.parts, a ≤ d := by
  rw [← fold_max_eq_rowLen_zero]
  exact ⟨fun h a ha => le_trans (multiset_le_fold_max ha) h, multiset_fold_max_le⟩

private lemma rowLen_zero_ofDurfeeDecomp (d : ℕ) (α β : YoungDiagram)
    (hα : α.rowLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d) :
    (YoungDiagram.ofDurfeeDecomp d α β hα hβ).rowLen 0 = d + α.colLen 0 := by
  cases d with
  | zero =>
    have hα0 : α = ⊥ := by
      ext ⟨i, j⟩
      refine ⟨fun hij => ?_, fun h => absurd h (YoungDiagram.notMem_bot _)⟩
      have h00 : (0, 0) ∈ α := α.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le i, Nat.zero_le j⟩) hij
      have := YoungDiagram.mem_iff_lt_rowLen.mp h00
      omega
    have hμ0 : YoungDiagram.ofDurfeeDecomp 0 α β hα hβ = ⊥ :=
      YoungDiagram.durfee_eq_zero_iff.mp (YoungDiagram.durfee_ofDurfeeDecomp 0 α β hα hβ)
    rw [hμ0, hα0, zero_add]
    simp
  | succ d =>
    have hiff : ∀ j : ℕ,
        j < (YoungDiagram.ofDurfeeDecomp (d + 1) α β hα hβ).rowLen 0 ↔
          j < d + 1 + α.colLen 0 := by
      intro j
      rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_ofDurfeeDecomp]
      simp only [Nat.succ_pos, true_and, Nat.not_le.mpr (Nat.succ_pos d), false_and, or_false,
        YoungDiagram.mem_iff_lt_colLen]
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd ((hiff _).mpr hlt) (lt_irrefl _)
    · exact absurd ((hiff _).mp hgt) (lt_irrefl _)

private lemma colLen_zero_ofDurfeeDecomp (d : ℕ) (α β : YoungDiagram)
    (hα : α.rowLen 0 ≤ d) (hβ : β.rowLen 0 ≤ d) :
    (YoungDiagram.ofDurfeeDecomp d α β hα hβ).colLen 0 = d + β.colLen 0 := by
  cases d with
  | zero =>
    have hβ0 : β = ⊥ := by
      ext ⟨i, j⟩
      refine ⟨fun hij => ?_, fun h => absurd h (YoungDiagram.notMem_bot _)⟩
      have h00 : (0, 0) ∈ β := β.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le i, Nat.zero_le j⟩) hij
      have := YoungDiagram.mem_iff_lt_rowLen.mp h00
      omega
    have hμ0 : YoungDiagram.ofDurfeeDecomp 0 α β hα hβ = ⊥ :=
      YoungDiagram.durfee_eq_zero_iff.mp (YoungDiagram.durfee_ofDurfeeDecomp 0 α β hα hβ)
    rw [hμ0, hβ0, zero_add]
  | succ d =>
    have hiff : ∀ i : ℕ,
        i < (YoungDiagram.ofDurfeeDecomp (d + 1) α β hα hβ).colLen 0 ↔
          i < d + 1 + β.colLen 0 := by
      intro i
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_ofDurfeeDecomp]
      simp only [Nat.succ_pos, and_true, Nat.not_le.mpr (Nat.succ_pos d), false_and, false_or,
        YoungDiagram.mem_iff_lt_colLen]
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd ((hiff _).mpr hlt) (lt_irrefl _)
    · exact absurd ((hiff _).mp hgt) (lt_irrefl _)

private lemma dysonRank_eq_durfee_arms {n : ℕ} (p : Nat.Partition n) :
    dysonRank p =
      (((YoungDiagram.ofPartition p).durfeeRightArm.colLen 0 : ℕ) : ℤ) -
        (((YoungDiagram.ofPartition p).durfeeBottomLeg.colLen 0 : ℕ) : ℤ) := by
  set μ := YoungDiagram.ofPartition p
  have hrec := YoungDiagram.ofDurfeeDecomp_durfee μ
  have hrow : μ.rowLen 0 = μ.durfee + μ.durfeeRightArm.colLen 0 := by
    conv_lhs => rw [← hrec]
    exact rowLen_zero_ofDurfeeDecomp _ _ _ _ _
  have hcol : μ.colLen 0 = μ.durfee + μ.durfeeBottomLeg.colLen 0 := by
    conv_lhs => rw [← hrec]
    exact colLen_zero_ofDurfeeDecomp _ _ _ _ _
  rw [dysonRank_eq_rowLen_sub_colLen, hrow, hcol]
  push_cast
  ring

private lemma coeff_rankGenSeries_eq_sum_partition (z : ℂ) (n : ℕ) :
    coeff n (rankGenSeries z) = ∑ p : Nat.Partition n, z ^ dysonRank p := by
  rw [coeff_rankGenSeries]
  have hpart : (Finset.univ : Finset (Nat.Partition n)) =
      (Finset.Icc (-(n : ℤ)) (n : ℤ)).biUnion
        (fun m => Finset.univ.filter fun p : Nat.Partition n => dysonRank p = m) := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, true_and,
      true_iff]
    exact ⟨dysonRank p, ⟨neg_le_dysonRank p, dysonRank_le p⟩, rfl⟩
  conv_rhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [rankCount_def]
    calc ((Finset.univ.filter fun p : Nat.Partition n => dysonRank p = m).card : ℂ) * z ^ m
        = ∑ _p ∈ Finset.univ.filter (fun p : Nat.Partition n => dysonRank p = m), z ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n => dysonRank p = m),
            z ^ dysonRank p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
  · intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.symm.trans hp₂)

private lemma sum_durfee_eq {z : ℂ} (hz : z ≠ 0) (n k : ℕ) (hk : k ^ 2 ≤ n) :
    (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.durfee = k),
        z ^ dysonRank p) =
      ∑ ab ∈ Finset.antidiagonal (n - k ^ 2),
        (∑ p₁ ∈ restrictedParts k ab.1, z ^ p₁.parts.card) *
          (∑ p₂ ∈ restrictedParts k ab.2, (z⁻¹) ^ p₂.parts.card) := by
  have hrhs :
      (∑ ab ∈ Finset.antidiagonal (n - k ^ 2),
          (∑ p₁ ∈ restrictedParts k ab.1, z ^ p₁.parts.card) *
            (∑ p₂ ∈ restrictedParts k ab.2, (z⁻¹) ^ p₂.parts.card)) =
        ∑ x ∈ (Finset.antidiagonal (n - k ^ 2)).sigma
            (fun ab => restrictedParts k ab.1 ×ˢ restrictedParts k ab.2),
          z ^ x.2.1.parts.card * (z⁻¹) ^ x.2.2.parts.card := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Finset.sum_mul_sum, Finset.sum_product]
  rw [hrhs]
  refine Finset.sum_bij
    (fun p _ =>
      let μ := YoungDiagram.ofPartition p
      ⟨(μ.durfeeRightArm.card, μ.durfeeBottomLeg.card),
        (μ.durfeeRightArm.toPartition rfl, μ.durfeeBottomLeg.toPartition rfl)⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    set μ := YoungDiagram.ofPartition p
    have hdur : μ.durfee = k := by rw [Nat.Partition.durfee_ofPartition, hp]
    have hcard : μ.card = k ^ 2 + μ.durfeeRightArm.card + μ.durfeeBottomLeg.card := by
      rw [← hdur]; exact YoungDiagram.card_eq_durfee_sq_add μ
    have hμn : μ.card = n := YoungDiagram.card_ofPartition p
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, restrictedParts,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by omega, ?_, ?_⟩
    · rw [← rowLen_zero_ofPartition_le_iff, YoungDiagram.ofPartition_toPartition, ← hdur]
      exact μ.durfeeRightArm_rowLen_zero_le
    · rw [← rowLen_zero_ofPartition_le_iff, YoungDiagram.ofPartition_toPartition, ← hdur]
      exact μ.durfeeBottomLeg_rowLen_zero_le
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    set μ₁ := YoungDiagram.ofPartition p₁
    set μ₂ := YoungDiagram.ofPartition p₂
    have hd₁ : μ₁.durfee = k := by rw [Nat.Partition.durfee_ofPartition, hp₁]
    have hd₂ : μ₂.durfee = k := by rw [Nat.Partition.durfee_ofPartition, hp₂]
    have hpair : μ₁.durfeeRightArm = μ₂.durfeeRightArm ∧
        μ₁.durfeeBottomLeg = μ₂.durfeeBottomLeg := by
      have hpair_of_sigma : ∀ {a₁ a₂ b₁ b₂ : ℕ}
          (x₁ : Nat.Partition a₁) (y₁ : Nat.Partition b₁)
          (x₂ : Nat.Partition a₂) (y₂ : Nat.Partition b₂),
          (⟨(a₁, b₁), (x₁, y₁)⟩ : Σ ab : ℕ × ℕ, Nat.Partition ab.1 × Nat.Partition ab.2) =
            ⟨(a₂, b₂), (x₂, y₂)⟩ →
          YoungDiagram.ofPartition x₁ = YoungDiagram.ofPartition x₂ ∧
            YoungDiagram.ofPartition y₁ = YoungDiagram.ofPartition y₂ := by
        rintro a₁ a₂ b₁ b₂ x₁ y₁ x₂ y₂ heq
        have hfst := congr_arg Sigma.fst heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfst
        have hsnd : (x₁, y₁) = (x₂, y₂) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsnd
        exact ⟨rfl, rfl⟩
      have hof := hpair_of_sigma _ _ _ _ h
      simpa only [YoungDiagram.ofPartition_toPartition] using hof
    apply YoungDiagram.ofPartition_injective
    change μ₁ = μ₂
    rw [← YoungDiagram.ofDurfeeDecomp_durfee μ₁, ← YoungDiagram.ofDurfeeDecomp_durfee μ₂]
    have hdecomp : ∀ (d₁ d₂ : ℕ) (α₁ α₂ β₁ β₂ : YoungDiagram) hα₁ hα₂ hβ₁ hβ₂,
        d₁ = d₂ → α₁ = α₂ → β₁ = β₂ →
          YoungDiagram.ofDurfeeDecomp d₁ α₁ β₁ hα₁ hβ₁ =
            YoungDiagram.ofDurfeeDecomp d₂ α₂ β₂ hα₂ hβ₂ := by
      rintro d _ α _ β _ _ _ _ _ rfl rfl rfl; rfl
    exact hdecomp _ _ _ _ _ _ _ _ _ _ (hd₁.trans hd₂.symm) hpair.1 hpair.2
  · intro ⟨⟨a, b⟩, ⟨p₁, p₂⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product, restrictedParts,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hab, hp₁, hp₂⟩
    have hα : (YoungDiagram.ofPartition p₁).rowLen 0 ≤ k :=
      (rowLen_zero_ofPartition_le_iff p₁).mpr hp₁
    have hβ : (YoungDiagram.ofPartition p₂).rowLen 0 ≤ k :=
      (rowLen_zero_ofPartition_le_iff p₂).mpr hp₂
    set μ := YoungDiagram.ofDurfeeDecomp k (YoungDiagram.ofPartition p₁)
      (YoungDiagram.ofPartition p₂) hα hβ
    have hcard : μ.card = n := by
      rw [YoungDiagram.card_ofDurfeeDecomp, YoungDiagram.card_ofPartition,
        YoungDiagram.card_ofPartition]
      omega
    let p : Nat.Partition n := μ.toPartition hcard
    refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.Partition.durfee_def, YoungDiagram.ofPartition_toPartition,
        YoungDiagram.durfee_ofDurfeeDecomp]
    · have hofp : YoungDiagram.ofPartition p = μ := YoungDiagram.ofPartition_toPartition hcard
      have hR : (YoungDiagram.ofPartition p).durfeeRightArm = YoungDiagram.ofPartition p₁ := by
        rw [hofp, YoungDiagram.durfeeRightArm_ofDurfeeDecomp]
      have hB : (YoungDiagram.ofPartition p).durfeeBottomLeg = YoungDiagram.ofPartition p₂ := by
        rw [hofp, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp]
      have hRc : (YoungDiagram.ofPartition p).durfeeRightArm.card = a := by
        rw [hR, YoungDiagram.card_ofPartition]
      have hBc : (YoungDiagram.ofPartition p).durfeeBottomLeg.card = b := by
        rw [hB, YoungDiagram.card_ofPartition]
      have heq_part : ∀ {m₁ m₂ : ℕ} (μ' : YoungDiagram) (q : Nat.Partition m₂)
          (h₁ : μ'.card = m₁) (h₂ : μ' = YoungDiagram.ofPartition q),
          HEq (μ'.toPartition h₁) q := by
        intro m₁ m₂ μ' q h₁ h₂
        subst h₂
        have hm : m₁ = m₂ := h₁.symm.trans (YoungDiagram.card_ofPartition q)
        subst hm
        exact heq_of_eq (YoungDiagram.toPartition_ofPartition)
      have hsigma_eq : ∀ {a₁ a₂ b₁ b₂ : ℕ}
          (x₁ : Nat.Partition a₁) (y₁ : Nat.Partition b₁)
          (x₂ : Nat.Partition a₂) (y₂ : Nat.Partition b₂),
          a₁ = a₂ → b₁ = b₂ → HEq x₁ x₂ → HEq y₁ y₂ →
          (⟨(a₁, b₁), (x₁, y₁)⟩ : Σ ab : ℕ × ℕ, Nat.Partition ab.1 × Nat.Partition ab.2) =
            ⟨(a₂, b₂), (x₂, y₂)⟩ := by
        rintro a₁ a₂ b₁ b₂ x₁ y₁ x₂ y₂ rfl rfl hx hy
        rw [eq_of_heq hx, eq_of_heq hy]
      exact hsigma_eq _ _ _ _ hRc hBc (heq_part _ p₁ rfl hR) (heq_part _ p₂ rfl hB)
  · intro p _
    set μ := YoungDiagram.ofPartition p
    have h1 : (μ.durfeeRightArm.toPartition rfl).parts.card = μ.durfeeRightArm.colLen 0 := by
      rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition]
    have h2 : (μ.durfeeBottomLeg.toPartition rfl).parts.card = μ.durfeeBottomLeg.colLen 0 := by
      rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition]
    rw [dysonRank_eq_durfee_arms, h1, h2, zpow_sub₀ hz, zpow_natCast, zpow_natCast,
      div_eq_mul_inv, ← inv_pow]

private noncomputable def durfeeTermPS (z : ℂ) (k : ℕ) : ℂ⟦X⟧ :=
  X ^ (k ^ 2) * restrictedGen z k * restrictedGen z⁻¹ k

private lemma coeff_durfeeTermPS_eq {z : ℂ} (hz : z ≠ 0) (n k : ℕ) :
    coeff n (durfeeTermPS z k) =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.durfee = k),
        z ^ dysonRank p := by
  rw [durfeeTermPS, mul_assoc, coeff_X_pow_mul']
  by_cases hk : k ^ 2 ≤ n
  · simp only [hk, ↓reduceIte, coeff_mul, coeff_restrictedGen]
    exact (sum_durfee_eq hz n k hk).symm
  · simp only [hk, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    exfalso
    have hdur : p.durfee = k := (Finset.mem_filter.mp hp).2
    have hsq := Nat.Partition.durfee_sq_le p
    rw [hdur] at hsq
    exact hk hsq

private lemma sum_range_coeff_durfeeTermPS {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), coeff n (durfeeTermPS z k) = coeff n (rankGenSeries z) := by
  simp_rw [coeff_durfeeTermPS_eq hz]
  rw [← Finset.sum_biUnion, coeff_rankGenSeries_eq_sum_partition]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    refine ⟨p.durfee, ?_, rfl⟩
    have hsq := Nat.Partition.durfee_sq_le p
    have hle : p.durfee ≤ p.durfee ^ 2 := by nlinarith
    omega
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.symm.trans hp₂)

/-- Durfee-square generating function identity for the formal Dyson rank series
(Eq. `(eq:NRid)`, first equality):
$$R(z; X) = \sum_{k=0}^\infty \frac{X^{k^2}}{(z X; X)_k (z^{-1} X; X)_k}.$$ -/
theorem rankGenSeries_eq_tsum (z : ℂ) (hz : z ≠ 0) :
    rankGenSeries z =
      ∑' k : ℕ,
        X ^ (k ^ 2) * invOfUnit (qPochPS (C z * X) X k) 1 *
          invOfUnit (qPochPS (C z⁻¹ * X) X k) 1 := by
  have hfun : (fun k : ℕ =>
      X ^ (k ^ 2) * invOfUnit (qPochPS (C z * X) X k) 1 *
        invOfUnit (qPochPS (C z⁻¹ * X) X k) 1) = durfeeTermPS z := by
    ext k
    simp [durfeeTermPS, restrictedGen_eq_invOfUnit]
  rw [hfun]
  symm
  refine HasSum.tsum_eq ?_
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [← sum_range_coeff_durfeeTermPS hz n]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [durfeeTermPS, mul_assoc, coeff_X_pow_mul']
  have hgt : ¬ k ^ 2 ≤ n := by nlinarith
  simp [hgt]

/-! ### Analytic convergence and equality with `rankGen` -/

private lemma summable_norm_cauchyProduct {f g : ℕ → ℂ}
    (hf : Summable fun n => ‖f n‖) (hg : Summable fun n => ‖g n‖) :
    (Summable fun n => ‖∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2‖) ∧
      (∑' n : ℕ, ∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2) =
        (∑' n : ℕ, f n) * (∑' n : ℕ, g n) ∧
      (∑' n : ℕ, ‖∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2‖) ≤
        (∑' n : ℕ, ‖f n‖) * (∑' n : ℕ, ‖g n‖) := by
  let e : (Σ n : ℕ, {ab : ℕ × ℕ // ab ∈ Finset.antidiagonal n}) ≃ ℕ × ℕ :=
    { toFun := fun x => x.2.1
      invFun := fun p => ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨n, ⟨⟨a, b⟩, hab⟩⟩ => by
        have h : a + b = n := Finset.mem_antidiagonal.mp hab
        subst h; rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hprod_norm : Summable fun p : ℕ × ℕ => ‖f p.1‖ * ‖g p.2‖ :=
    summable_mul_of_summable_norm (f := fun n => ‖f n‖) (g := fun n => ‖g n‖)
      (by simpa using hf) (by simpa using hg)
  have hsigma_norm : Summable fun x : Σ n : ℕ, {ab // ab ∈ Finset.antidiagonal n} =>
      ‖f x.2.1.1‖ * ‖g x.2.1.2‖ :=
    hprod_norm.comp_injective e.injective
  have houter_norm : Summable fun n : ℕ =>
      ∑' ab : {ab // ab ∈ Finset.antidiagonal n}, ‖f ab.1.1‖ * ‖g ab.1.2‖ :=
    (summable_sigma_of_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)).mp hsigma_norm
      |>.2
  have houter_fin : Summable fun n : ℕ =>
      ∑ ab ∈ Finset.antidiagonal n, ‖f ab.1‖ * ‖g ab.2‖ := by
    refine houter_norm.congr fun n => ?_
    rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal n) (fun ab => ‖f ab.1‖ * ‖g ab.2‖)]
  have hnorm_le : ∀ n : ℕ,
      ‖∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2‖ ≤
        ∑ ab ∈ Finset.antidiagonal n, ‖f ab.1‖ * ‖g ab.2‖ := fun n => by
    calc ‖∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2‖
        ≤ ∑ ab ∈ Finset.antidiagonal n, ‖f ab.1 * g ab.2‖ := norm_sum_le _ _
      _ = ∑ ab ∈ Finset.antidiagonal n, ‖f ab.1‖ * ‖g ab.2‖ := by
          simp_rw [norm_mul]
  have hsum_norm : Summable fun n => ‖∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le houter_fin
  have htsum_norm_eq :
      (∑' n : ℕ, ∑ ab ∈ Finset.antidiagonal n, ‖f ab.1‖ * ‖g ab.2‖) =
        (∑' n : ℕ, ‖f n‖) * (∑' n : ℕ, ‖g n‖) := by
    rw [tsum_mul_tsum_of_summable_norm (by simpa using hf) (by simpa using hg), ← e.tsum_eq]
    simp only [e, Equiv.coe_fn_mk]
    rw [hsigma_norm.tsum_sigma' (fun _ => hasSum_fintype _ |>.summable)]
    congr 1; ext n
    rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal n) (fun ab => ‖f ab.1‖ * ‖g ab.2‖)]
  have hprod : Summable fun p : ℕ × ℕ => f p.1 * g p.2 :=
    summable_mul_of_summable_norm hf hg
  have hsigma : Summable fun x : Σ n : ℕ, {ab // ab ∈ Finset.antidiagonal n} =>
      f x.2.1.1 * g x.2.1.2 :=
    hprod.comp_injective e.injective
  have htsum_eq :
      (∑' n : ℕ, ∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2) =
        (∑' n : ℕ, f n) * (∑' n : ℕ, g n) := by
    rw [tsum_mul_tsum_of_summable_norm hf hg, ← e.tsum_eq]
    simp only [e, Equiv.coe_fn_mk]
    rw [hsigma.tsum_sigma' (fun _ => hasSum_fintype _ |>.summable)]
    congr 1; ext n
    rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal n) (fun ab => f ab.1 * g ab.2)]
  exact ⟨hsum_norm, htsum_eq, by
    rw [← htsum_norm_eq]
    exact Summable.tsum_le_tsum hnorm_le hsum_norm houter_fin⟩

private lemma coeff_invOfUnit_one_sub_C_mul_X_pow (w : ℂ) (k : ℕ) (hk : 0 < k) (m : ℕ) :
    coeff m (invOfUnit (1 - C w * X ^ k) 1) = if k ∣ m then w ^ (m / k) else 0 := by
  let g : ℂ⟦X⟧ := PowerSeries.mk fun m => if k ∣ m then w ^ (m / k) else 0
  have hmul : (1 - C w * X ^ k) * g = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub,
      show C w * X ^ k * g = C w * (X ^ k * g) by ring,
      coeff_C_mul, coeff_X_pow_mul', PowerSeries.coeff_one]
    simp only [g, coeff_mk]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte]
      by_cases hdvd : k ∣ n
      · obtain ⟨j, rfl⟩ := hdvd
        have hj : 1 ≤ j := by
          rcases j with _ | j
          · simp at hkn; omega
          · omega
        have hdvd' : k ∣ k * j - k := by
          refine ⟨j - 1, ?_⟩
          rw [Nat.mul_sub_left_distrib, mul_one]
        have hdiv1 : k * j / k = j := Nat.mul_div_cancel_left j hk
        have hdiv2 : (k * j - k) / k = j - 1 := by
          rw [show k * j - k = k * (j - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
            Nat.mul_div_cancel_left _ hk]
        simp only [dvd_mul_right, ↓reduceIte, hdvd', hdiv1, hdiv2]
        rw [← pow_succ', Nat.sub_add_cancel hj, sub_self]
      · have hndvd : ¬ k ∣ (n - k) := by
          intro h
          obtain ⟨j, hj⟩ := h
          exact hdvd ⟨j + 1, by rw [mul_add, mul_one]; omega⟩
        simp [hdvd, hndvd]
    · simp only [hkn, ↓reduceIte, mul_zero, sub_zero]
      cases n with
      | zero => simp
      | succ n =>
        have hndvd : ¬ k ∣ (n + 1) := fun h =>
          hkn (Nat.le_of_dvd (Nat.succ_pos n) h)
        simp [hndvd]
  have hcc : constantCoeff (1 - C w * X ^ k) = 1 := by
    simp [hk.ne']
  have heq : invOfUnit (1 - C w * X ^ k) 1 = g := by
    calc invOfUnit (1 - C w * X ^ k) 1
        = invOfUnit (1 - C w * X ^ k) 1 * ((1 - C w * X ^ k) * g) := by
          rw [hmul, mul_one]
      _ = (invOfUnit (1 - C w * X ^ k) 1 * (1 - C w * X ^ k)) * g := by
          rw [mul_assoc]
      _ = g := by
          rw [PowerSeries.invOfUnit_mul _ 1 (by simpa using hcc), one_mul]
  rw [heq, coeff_mk]

private lemma eval_invOfUnit_one_sub_C_mul_X_pow {w q : ℂ} {k : ℕ} (hk : 0 < k)
    (hwq : ‖w * q ^ k‖ < 1) :
    (Summable fun m : ℕ => ‖coeff m (invOfUnit (1 - C w * X ^ k) 1) * q ^ m‖) ∧
      (∑' m : ℕ, coeff m (invOfUnit (1 - C w * X ^ k) 1) * q ^ m) = (1 - w * q ^ k)⁻¹ ∧
      (∑' m : ℕ, ‖coeff m (invOfUnit (1 - C w * X ^ k) 1) * q ^ m‖) = (1 - ‖w * q ^ k‖)⁻¹ := by
  have hterm : ∀ m : ℕ, coeff m (invOfUnit (1 - C w * X ^ k) 1) * q ^ m =
      if k ∣ m then (w * q ^ k) ^ (m / k) else 0 := by
    intro m
    rw [coeff_invOfUnit_one_sub_C_mul_X_pow w k hk m]
    split_ifs with hdvd
    · obtain ⟨j, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left j hk, mul_pow, ← pow_mul]
    · simp
  have hterm_norm : ∀ m : ℕ, ‖coeff m (invOfUnit (1 - C w * X ^ k) 1) * q ^ m‖ =
      if k ∣ m then ‖w * q ^ k‖ ^ (m / k) else 0 := by
    intro m
    rw [hterm m]
    split_ifs <;> simp
  have hinj : Function.Injective (fun j : ℕ => k * j) := fun j₁ j₂ h =>
    Nat.eq_of_mul_eq_mul_left hk h
  have hgeom_norm : Summable fun j : ℕ => ‖w * q ^ k‖ ^ j :=
    summable_geometric_of_lt_one (norm_nonneg _) hwq
  have hcomp_norm : Summable fun m : ℕ => if k ∣ m then ‖w * q ^ k‖ ^ (m / k) else 0 := by
    refine (Function.Injective.summable_iff hinj ?_).mp ?_
    · intro m hm
      split_ifs with hdvd
      · exfalso
        obtain ⟨j, rfl⟩ := hdvd
        exact hm ⟨j, rfl⟩
      · rfl
    · refine hgeom_norm.congr fun j => ?_
      change ‖w * q ^ k‖ ^ j = if k ∣ k * j then ‖w * q ^ k‖ ^ (k * j / k) else 0
      rw [ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right k j) h),
        Nat.mul_div_cancel_left j hk]
  have htsum_eq : (∑' m : ℕ, if k ∣ m then (w * q ^ k) ^ (m / k) else 0) =
      (1 - w * q ^ k)⁻¹ := by
    rw [← tsum_geometric_of_norm_lt_one hwq]
    refine tsum_eq_tsum_of_ne_zero_bij (fun j => k * j.1)
      (fun j₁ j₂ h => Subtype.ext (hinj h)) ?_ ?_
    · intro m hm
      simp only [Function.mem_support, ne_eq] at hm
      have hdvd : k ∣ m := by
        by_contra h
        exact hm (ite_eq_right_iff.mpr fun hd => absurd hd h)
      obtain ⟨j, rfl⟩ := hdvd
      refine ⟨⟨j, ?_⟩, rfl⟩
      simp only [Function.mem_support, ne_eq]
      rwa [ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right k j) h),
        Nat.mul_div_cancel_left j hk] at hm
    · intro ⟨j, _⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right k j) h),
        Nat.mul_div_cancel_left j hk]
  have htsum_norm_eq : (∑' m : ℕ, if k ∣ m then ‖w * q ^ k‖ ^ (m / k) else 0) =
      (1 - ‖w * q ^ k‖)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (norm_nonneg _) hwq]
    refine tsum_eq_tsum_of_ne_zero_bij (fun j => k * j.1)
      (fun j₁ j₂ h => Subtype.ext (hinj h)) ?_ ?_
    · intro m hm
      simp only [Function.mem_support, ne_eq] at hm
      have hdvd : k ∣ m := by
        by_contra h
        exact hm (ite_eq_right_iff.mpr fun hd => absurd hd h)
      obtain ⟨j, rfl⟩ := hdvd
      refine ⟨⟨j, ?_⟩, rfl⟩
      simp only [Function.mem_support, ne_eq]
      rwa [ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right k j) h),
        Nat.mul_div_cancel_left j hk] at hm
    · intro ⟨j, _⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right k j) h),
        Nat.mul_div_cancel_left j hk]
  refine ⟨hcomp_norm.congr fun m => (hterm_norm m).symm, ?_, ?_⟩
  · simpa only [hterm] using htsum_eq
  · simpa only [hterm_norm] using htsum_norm_eq

private lemma restrictedGen_eval {w q : ℂ} (hwq : ‖w * q‖ < 1) (hq : ‖q‖ < 1) (d : ℕ) :
    (Summable fun m : ℕ => ‖coeff m (restrictedGen w d) * q ^ m‖) ∧
      (∑' m : ℕ, coeff m (restrictedGen w d) * q ^ m) =
        (TauCeti.qPochhammer (w * q) q d)⁻¹ ∧
      (∑' m : ℕ, ‖coeff m (restrictedGen w d) * q ^ m‖) ≤
        (TauCeti.qPochhammer ‖w * q‖ ‖q‖ d)⁻¹ := by
  induction d with
  | zero =>
    rw [restrictedGen_zero, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_zero, inv_one]
    have h0 : ∀ m : ℕ, coeff m (1 : ℂ⟦X⟧) * q ^ m = if m = 0 then 1 else 0 := by
      intro m; rw [PowerSeries.coeff_one]; split_ifs <;> simp [*]
    have h0n : ∀ m : ℕ, ‖coeff m (1 : ℂ⟦X⟧) * q ^ m‖ = if m = 0 then (1 : ℝ) else 0 := by
      intro m; rw [h0 m]; split_ifs <;> simp
    simp_rw [h0n, h0]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun m hm => by simp_all, ?_, ?_⟩
    · rw [tsum_eq_single 0 (fun m hm => ite_eq_right_iff.mpr fun h => absurd h hm)]; simp
    · rw [tsum_eq_single 0 (fun m hm => ite_eq_right_iff.mpr fun h => absurd h hm)]; simp
  | succ d ih =>
    have hstep : restrictedGen w (d + 1) =
        restrictedGen w d * invOfUnit (1 - C w * X ^ (d + 1)) 1 := by
      calc restrictedGen w (d + 1)
          = restrictedGen w (d + 1) *
              ((1 - C w * X ^ (d + 1)) * invOfUnit (1 - C w * X ^ (d + 1)) 1) := by
            rw [PowerSeries.mul_invOfUnit _ 1 (by simp), mul_one]
        _ = (restrictedGen w (d + 1) * (1 - C w * X ^ (d + 1))) *
              invOfUnit (1 - C w * X ^ (d + 1)) 1 := by
            rw [mul_assoc]
        _ = restrictedGen w d * invOfUnit (1 - C w * X ^ (d + 1)) 1 := by
            rw [restrictedGen_succ_mul]
    have hlt : ‖w * q ^ (d + 1)‖ < 1 := by
      rw [pow_succ', ← mul_assoc, norm_mul, norm_pow]
      calc ‖w * q‖ * ‖q‖ ^ d ≤ ‖w * q‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq.le) (norm_nonneg _)
        _ < 1 := by simpa using hwq
    have hfac := eval_invOfUnit_one_sub_C_mul_X_pow (k := d + 1) (Nat.succ_pos d) hlt
    have hcp := summable_norm_cauchyProduct ih.1 hfac.1
    have hrew : ∀ m : ℕ, coeff m (restrictedGen w (d + 1)) * q ^ m =
        ∑ ab ∈ Finset.antidiagonal m,
          (coeff ab.1 (restrictedGen w d) * q ^ ab.1) *
            (coeff ab.2 (invOfUnit (1 - C w * X ^ (d + 1)) 1) * q ^ ab.2) := by
      intro m
      rw [hstep, coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hadd : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      rw [← hadd, pow_add]; ring
    simp_rw [hrew]
    refine ⟨hcp.1, ?_, ?_⟩
    · rw [hcp.2.1, ih.2.1, hfac.2.1, TauCeti.qPochhammer_succ, mul_inv,
        show w * q * q ^ d = w * q ^ (d + 1) by rw [mul_assoc, ← pow_succ']]
    · have hnorm_rew : ‖w * q ^ (d + 1)‖ = ‖w * q‖ * ‖q‖ ^ d := by
        rw [pow_succ', ← mul_assoc, norm_mul, norm_pow]
      have hpos : 0 ≤ (1 - ‖w * q ^ (d + 1)‖)⁻¹ :=
        inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
      calc (∑' m : ℕ, ‖∑ ab ∈ Finset.antidiagonal m,
              (coeff ab.1 (restrictedGen w d) * q ^ ab.1) *
                (coeff ab.2 (invOfUnit (1 - C w * X ^ (d + 1)) 1) * q ^ ab.2)‖)
          ≤ (∑' m : ℕ, ‖coeff m (restrictedGen w d) * q ^ m‖) *
              (∑' m : ℕ, ‖coeff m (invOfUnit (1 - C w * X ^ (d + 1)) 1) * q ^ m‖) := hcp.2.2
        _ ≤ (TauCeti.qPochhammer ‖w * q‖ ‖q‖ d)⁻¹ * (1 - ‖w * q ^ (d + 1)‖)⁻¹ := by
            rw [hfac.2.2]
            exact mul_le_mul_of_nonneg_right ih.2.2 hpos
        _ = (TauCeti.qPochhammer ‖w * q‖ ‖q‖ (d + 1))⁻¹ := by
            rw [TauCeti.qPochhammer_succ, mul_inv, hnorm_rew]

private lemma inv_qPochhammer_real_le_inv_qPochhammerInf {a ρ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    (TauCeti.qPochhammer a ρ k)⁻¹ ≤ (TauCeti.qPochhammerInf a ρ)⁻¹ := by
  have hanti : Antitone (TauCeti.qPochhammer a ρ) := antitone_nat_of_succ_le fun m => by
    rw [TauCeti.qPochhammer_succ]
    have hpos : 0 < TauCeti.qPochhammer a ρ m :=
      TauCeti.qPochhammer_pos ha1 hρ0 hρ1.le m
    have hle1 : 1 - a * ρ ^ m ≤ 1 :=
      sub_le_self 1 (mul_nonneg ha0 (pow_nonneg hρ0 m))
    exact mul_le_of_le_one_right hpos.le hle1
  have htend : Filter.Tendsto (TauCeti.qPochhammer a ρ) Filter.atTop
      (nhds (TauCeti.qPochhammerInf a ρ)) :=
    TauCeti.tendsto_qPochhammer (by rwa [Real.norm_of_nonneg hρ0]) a
  have hle : TauCeti.qPochhammerInf a ρ ≤ TauCeti.qPochhammer a ρ k :=
    le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨k, fun m hm => hanti hm⟩)
  have hne : TauCeti.qPochhammerInf a ρ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
      (by rwa [Real.norm_of_nonneg hρ0]) (by rwa [Real.norm_of_nonneg ha0])
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf a ρ :=
    ge_of_tendsto' htend fun m => (TauCeti.qPochhammer_pos ha1 hρ0 hρ1.le m).le
  have hpos_inf : 0 < TauCeti.qPochhammerInf a ρ := lt_of_le_of_ne hnonneg hne.symm
  exact inv_anti₀ hpos_inf hle

private lemma durfee_row_eval {z q : ℂ} (hq1 : ‖z * q‖ < 1) (hq2 : ‖z⁻¹ * q‖ < 1)
    (hq : ‖q‖ < 1) (k : ℕ) :
    (Summable fun n : ℕ => ‖coeff n (durfeeTermPS z k) * q ^ n‖) ∧
      (∑' n : ℕ, coeff n (durfeeTermPS z k) * q ^ n) =
        q ^ (k ^ 2) /
          (TauCeti.qPochhammer (z * q) q k * TauCeti.qPochhammer (z⁻¹ * q) q k) ∧
      (∑' n : ℕ, ‖coeff n (durfeeTermPS z k) * q ^ n‖) ≤
        ‖q‖ ^ (k ^ 2) *
          ((TauCeti.qPochhammer ‖z * q‖ ‖q‖ k)⁻¹ *
            (TauCeti.qPochhammer ‖z⁻¹ * q‖ ‖q‖ k)⁻¹) := by
  have h1 := restrictedGen_eval hq1 hq k
  have h2 := restrictedGen_eval hq2 hq k
  have hcp := summable_norm_cauchyProduct h1.1 h2.1
  have hprod_coeff : ∀ m : ℕ,
      coeff m (restrictedGen z k * restrictedGen z⁻¹ k) * q ^ m =
        ∑ ab ∈ Finset.antidiagonal m,
          (coeff ab.1 (restrictedGen z k) * q ^ ab.1) *
            (coeff ab.2 (restrictedGen z⁻¹ k) * q ^ ab.2) := by
    intro m
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [← Finset.mem_antidiagonal.mp hab, pow_add]; ring
  have hterm : ∀ n : ℕ, coeff n (durfeeTermPS z k) * q ^ n =
      if k ^ 2 ≤ n then
        q ^ (k ^ 2) * (coeff (n - k ^ 2) (restrictedGen z k * restrictedGen z⁻¹ k) *
          q ^ (n - k ^ 2))
      else 0 := by
    intro n
    rw [durfeeTermPS, mul_assoc, coeff_X_pow_mul']
    split_ifs with hle
    · rw [← mul_assoc, mul_comm (q ^ (k ^ 2)), mul_assoc, ← pow_add,
        Nat.add_sub_of_le hle]
    · simp
  have hterm_shift : ∀ m : ℕ, coeff (m + k ^ 2) (durfeeTermPS z k) * q ^ (m + k ^ 2) =
      q ^ (k ^ 2) * (coeff m (restrictedGen z k * restrictedGen z⁻¹ k) * q ^ m) := by
    intro m
    rw [hterm (m + k ^ 2), ite_eq_left_iff.mpr (fun h => absurd (Nat.le_add_left (k ^ 2) m) h),
      Nat.add_sub_cancel]
  have hshift_norm : Summable fun n : ℕ => ‖coeff n (durfeeTermPS z k) * q ^ n‖ := by
    have hbase : Summable fun m : ℕ =>
        ‖q ^ (k ^ 2)‖ * ‖coeff m (restrictedGen z k * restrictedGen z⁻¹ k) * q ^ m‖ := by
      simpa only [hprod_coeff] using hcp.1.mul_left ‖q ^ (k ^ 2)‖
    refine (Function.Injective.summable_iff (add_left_injective (k ^ 2)) ?_).mp ?_
    · intro n hn
      have hlt : ¬ k ^ 2 ≤ n := fun hle => hn ⟨n - k ^ 2, Nat.sub_add_cancel hle⟩
      rw [hterm n, ite_eq_right_iff.mpr (fun h => absurd h hlt), norm_zero]
    · refine hbase.congr fun m => ?_
      change ‖q ^ (k ^ 2)‖ * ‖coeff m (restrictedGen z k * restrictedGen z⁻¹ k) * q ^ m‖ =
        ‖coeff (m + k ^ 2) (durfeeTermPS z k) * q ^ (m + k ^ 2)‖
      rw [hterm_shift m]
      exact (norm_mul _ _).symm
  have hshift_tsum : (∑' n : ℕ, coeff n (durfeeTermPS z k) * q ^ n) =
      q ^ (k ^ 2) * ∑' m : ℕ, coeff m (restrictedGen z k * restrictedGen z⁻¹ k) * q ^ m := by
    rw [← tsum_mul_left]
    refine tsum_eq_tsum_of_ne_zero_bij (fun m => m.1 + k ^ 2)
      (fun m₁ m₂ h => Subtype.ext (add_right_cancel h)) ?_ ?_
    · intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      have hle : k ^ 2 ≤ n := by
        by_contra h
        exact hn (by rw [hterm n, ite_eq_right_iff.mpr fun h' => absurd h' h])
      refine ⟨⟨n - k ^ 2, ?_⟩, Nat.sub_add_cancel hle⟩
      simp only [Function.mem_support, ne_eq]
      rwa [hterm n, ite_eq_left_iff.mpr fun h => absurd hle h] at hn
    · intro ⟨m, _⟩
      exact hterm_shift m
  have hshift_tsum_norm : (∑' n : ℕ, ‖coeff n (durfeeTermPS z k) * q ^ n‖) =
      ‖q‖ ^ (k ^ 2) * ∑' m : ℕ, ‖coeff m (restrictedGen z k * restrictedGen z⁻¹ k) * q ^ m‖ := by
    rw [← tsum_mul_left]
    refine tsum_eq_tsum_of_ne_zero_bij (fun m => m.1 + k ^ 2)
      (fun m₁ m₂ h => Subtype.ext (add_right_cancel h)) ?_ ?_
    · intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      have hle : k ^ 2 ≤ n := by
        by_contra h
        exact hn (by rw [hterm n, ite_eq_right_iff.mpr fun h' => absurd h' h, norm_zero])
      refine ⟨⟨n - k ^ 2, ?_⟩, Nat.sub_add_cancel hle⟩
      simp only [Function.mem_support, ne_eq]
      rwa [hterm n, ite_eq_left_iff.mpr fun h => absurd hle h, norm_mul, norm_pow] at hn
    · intro ⟨m, _⟩
      rw [hterm_shift m, norm_mul, norm_pow]
  refine ⟨hshift_norm, ?_, ?_⟩
  · rw [hshift_tsum]
    simp_rw [hprod_coeff]
    rw [hcp.2.1, h1.2.1, h2.2.1, ← mul_inv, div_eq_mul_inv]
  · rw [hshift_tsum_norm]
    simp_rw [hprod_coeff]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
    calc (∑' m : ℕ, ‖∑ ab ∈ Finset.antidiagonal m,
            (coeff ab.1 (restrictedGen z k) * q ^ ab.1) *
              (coeff ab.2 (restrictedGen z⁻¹ k) * q ^ ab.2)‖)
        ≤ (∑' m : ℕ, ‖coeff m (restrictedGen z k) * q ^ m‖) *
            (∑' m : ℕ, ‖coeff m (restrictedGen z⁻¹ k) * q ^ m‖) := hcp.2.2
      _ ≤ (TauCeti.qPochhammer ‖z * q‖ ‖q‖ k)⁻¹ *
            (TauCeti.qPochhammer ‖z⁻¹ * q‖ ‖q‖ k)⁻¹ := by
          refine mul_le_mul h1.2.2 h2.2.2 (tsum_nonneg fun _ => norm_nonneg _) ?_
          exact inv_nonneg.mpr
            (TauCeti.qPochhammer_pos hq1 (norm_nonneg _) hq.le k).le

private lemma durfee_double_summable {z q : ℂ} (hq1 : ‖z * q‖ < 1) (hq2 : ‖z⁻¹ * q‖ < 1)
    (hq : ‖q‖ < 1) :
    (Summable fun p : ℕ × ℕ => coeff p.2 (durfeeTermPS z p.1) * q ^ p.2) ∧
      ∀ k : ℕ, (∑' n : ℕ, coeff n (durfeeTermPS z k) * q ^ n) =
        q ^ (k ^ 2) /
          (TauCeti.qPochhammer (z * q) q k * TauCeti.qPochhammer (z⁻¹ * q) q k) := by
  have hrow := fun k => durfee_row_eval hq1 hq2 hq k
  set M₁ := (TauCeti.qPochhammerInf ‖z * q‖ ‖q‖)⁻¹
  set M₂ := (TauCeti.qPochhammerInf ‖z⁻¹ * q‖ ‖q‖)⁻¹
  have hM_bound : ∀ k : ℕ,
      (∑' n : ℕ, ‖coeff n (durfeeTermPS z k) * q ^ n‖) ≤ (M₁ * M₂) * ‖q‖ ^ k := by
    intro k
    have hb1 := inv_qPochhammer_real_le_inv_qPochhammerInf (norm_nonneg _) hq1 (norm_nonneg _) hq k
    have hb2 := inv_qPochhammer_real_le_inv_qPochhammerInf (norm_nonneg _) hq2 (norm_nonneg _) hq k
    have hM1_nn : 0 ≤ M₁ := le_trans
      (inv_nonneg.mpr (TauCeti.qPochhammer_pos hq1 (norm_nonneg _) hq.le k).le) hb1
    have hprod_le : (TauCeti.qPochhammer ‖z * q‖ ‖q‖ k)⁻¹ *
        (TauCeti.qPochhammer ‖z⁻¹ * q‖ ‖q‖ k)⁻¹ ≤ M₁ * M₂ :=
      mul_le_mul hb1 hb2
        (inv_nonneg.mpr (TauCeti.qPochhammer_pos hq2 (norm_nonneg _) hq.le k).le) hM1_nn
    have hpow : ‖q‖ ^ (k ^ 2) ≤ ‖q‖ ^ k :=
      pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_self_pow (by decide : 2 ≠ 0) k)
    calc (∑' n : ℕ, ‖coeff n (durfeeTermPS z k) * q ^ n‖)
        ≤ ‖q‖ ^ (k ^ 2) *
            ((TauCeti.qPochhammer ‖z * q‖ ‖q‖ k)⁻¹ *
              (TauCeti.qPochhammer ‖z⁻¹ * q‖ ‖q‖ k)⁻¹) := (hrow k).2.2
      _ ≤ ‖q‖ ^ k * (M₁ * M₂) :=
          mul_le_mul hpow hprod_le
            (mul_nonneg
              (inv_nonneg.mpr (TauCeti.qPochhammer_pos hq1 (norm_nonneg _) hq.le k).le)
              (inv_nonneg.mpr (TauCeti.qPochhammer_pos hq2 (norm_nonneg _) hq.le k).le))
            (pow_nonneg (norm_nonneg _) _)
      _ = (M₁ * M₂) * ‖q‖ ^ k := mul_comm _ _
  have houter : Summable fun k : ℕ => ∑' n : ℕ, ‖coeff n (durfeeTermPS z k) * q ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hM_bound
      ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left (M₁ * M₂))
  have hsigma_norm : Summable fun x : Σ _k : ℕ, ℕ =>
      ‖coeff x.2 (durfeeTermPS z x.1) * q ^ x.2‖ :=
    (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun k => (hrow k).1, houter⟩
  have hprod_norm : Summable fun p : ℕ × ℕ => ‖coeff p.2 (durfeeTermPS z p.1) * q ^ p.2‖ :=
    hsigma_norm.comp_injective (i := fun p : ℕ × ℕ => (⟨p.1, p.2⟩ : Σ _ : ℕ, ℕ))
      (by rintro ⟨a, b⟩ ⟨c, d⟩ h; cases h; rfl)
  exact ⟨hprod_norm.of_norm, fun k => (hrow k).2.1⟩

/-- Summability of the evaluated formal Dyson rank generating series on the annulus
$\|zq\| < 1$, $\|z^{-1}q\| < 1$, $\|q\| < 1$. -/
theorem summable_rankGenSeries_eval {z q : ℂ} (hz : z ≠ 0) (hq1 : ‖z * q‖ < 1)
    (hq2 : ‖z⁻¹ * q‖ < 1) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => coeff n (rankGenSeries z) * q ^ n := by
  have hdbl := (durfee_double_summable hq1 hq2 hq).1
  have hcol : Summable fun n : ℕ => ∑' k : ℕ, coeff n (durfeeTermPS z k) * q ^ n :=
    hdbl.prod_symm.prod
  refine hcol.congr fun n => ?_
  rw [tsum_mul_right, ← sum_range_coeff_durfeeTermPS hz n]
  congr 1
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [durfeeTermPS, mul_assoc, coeff_X_pow_mul']
  have hgt : ¬ k ^ 2 ≤ n := by nlinarith
  simp [hgt]

/-- Identification of the evaluated formal Dyson rank generating series with the analytic
Durfee-square series `rankGen z q` (Eq. `(eq:NRid)`, first equality). -/
theorem tsum_coeff_rankGenSeries_eq_rankGen {z q : ℂ} (hz : z ≠ 0) (hq1 : ‖z * q‖ < 1)
    (hq2 : ‖z⁻¹ * q‖ < 1) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, coeff n (rankGenSeries z) * q ^ n) = rankGen z q := by
  obtain ⟨hdbl, hrow_eq⟩ := durfee_double_summable hq1 hq2 hq
  have hcol_eq : ∀ n : ℕ, coeff n (rankGenSeries z) * q ^ n =
      ∑' k : ℕ, coeff n (durfeeTermPS z k) * q ^ n := by
    intro n
    rw [tsum_mul_right, ← sum_range_coeff_durfeeTermPS hz n]
    congr 1
    symm
    refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [durfeeTermPS, mul_assoc, coeff_X_pow_mul']
    have hgt : ¬ k ^ 2 ≤ n := by nlinarith
    simp [hgt]
  simp_rw [hcol_eq]
  rw [Summable.tsum_comm hdbl, rankGen_def]
  congr 1; ext k
  exact hrow_eq k

/-- Specialization $R(1; X) \cdot (X; X)_\infty = 1$ in $\mathbb{C}\llbracket X \rrbracket$. -/
theorem rankGenSeries_one_mul_pentagonal :
    rankGenSeries 1 * PowerSeries.pentagonalSeries ℂ = 1 := by
  have heq : rankGenSeries 1 = Nat.Partition.partitionSeries ℂ := by
    ext n
    rw [coeff_rankGenSeries, Nat.Partition.coeff_partitionSeries]
    simp only [one_zpow, mul_one, ← Nat.cast_sum, sum_rankCount_eq_card_partition]
  rw [heq, Nat.Partition.partitionSeries_mul_pentagonalSeries]

/-! ### Section 3: Mod-5 and mod-7 root-of-unity rank identities -/

private lemma zpow_eq_pow_of_modEq {ζ : ℂ} {t : ℕ} (hζ : ζ ^ t = 1) (hζ0 : ζ ≠ 0)
    {m : ℤ} {r : ℕ} (hm : m ≡ (r : ℤ) [ZMOD (t : ℤ)]) :
    ζ ^ m = ζ ^ r := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm.symm
  have hm_eq : m = (r : ℤ) + (t : ℤ) * k := by omega
  rw [hm_eq, zpow_add₀ hζ0, zpow_natCast, zpow_mul, zpow_natCast, hζ, one_zpow, mul_one]

private lemma coeff_rankGenSeries_root {ζ : ℂ} {t : ℕ} (ht : 0 < t)
    (hζ : ζ ^ t = 1) (hζ0 : ζ ≠ 0) (n : ℕ) :
    coeff n (rankGenSeries ζ) =
      ∑ r ∈ Finset.range t, (rankCountMod (r : ℤ) t n : ℂ) * ζ ^ r := by
  rw [coeff_rankGenSeries]
  have hbi : Finset.Icc (-(n : ℤ)) (n : ℤ) =
      (Finset.range t).biUnion
        (fun r => (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
          (fun m => m ≡ (r : ℤ) [ZMOD (t : ℤ)])) := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hm
      have ht' : (0 : ℤ) < (t : ℤ) := Int.natCast_pos.mpr ht
      have hnn := Int.emod_nonneg m (ne_of_gt ht')
      have hlt := Int.emod_lt_of_pos m ht'
      refine ⟨(m % (t : ℤ)).toNat, by omega, hm, ?_⟩
      rw [Int.toNat_of_nonneg hnn]
      exact (Int.mod_modEq m (t : ℤ)).symm
    · rintro ⟨_, _, hm, _⟩
      exact hm
  conv_lhs => rw [hbi]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [rankCountMod_eq_sum_rankCount, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [zpow_eq_pow_of_modEq hζ hζ0 (Finset.mem_filter.mp hm).2]
  · intro r₁ hr₁ r₂ hr₂ hne
    simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    have h1 := (Finset.mem_filter.mp hm₁).2
    have h2 := (Finset.mem_filter.mp hm₂).2
    have hmod : (r₁ : ℤ) ≡ (r₂ : ℤ) [ZMOD (t : ℤ)] := h1.symm.trans h2
    rw [Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    exact hne (Int.ofNat.inj hmod)

/-- Mod-5 root-of-unity expansion of the $q^n$-coefficient of $R(\zeta_5; X)$
(main.tex:995–1000). -/
theorem coeff_rankGenSeries_zeta5 (n : ℕ) :
    coeff n (rankGenSeries zeta5) =
      ∑ r ∈ Finset.range 5, (rankCountMod (r : ℤ) 5 n : ℂ) * zeta5 ^ r :=
  coeff_rankGenSeries_root (by norm_num) zeta5_pow_five zeta5_ne_zero n

/-- Mod-7 root-of-unity expansion of the $q^n$-coefficient of $R(\zeta_7; X)$
(main.tex:1533–1540). -/
theorem coeff_rankGenSeries_zeta7 (n : ℕ) :
    coeff n (rankGenSeries zeta7) =
      ∑ r ∈ Finset.range 7, (rankCountMod (r : ℤ) 7 n : ℂ) * zeta7 ^ r :=
  coeff_rankGenSeries_root (by norm_num) zeta7_pow_seven zeta7_ne_zero n

private lemma nat_eq_of_sum_primitiveRoot_prime_eq_zero {p : ℕ} (hp : Nat.Prime p)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {c : ℕ → ℕ}
    (h : ∑ r ∈ Finset.range p, (c r : ℂ) * ζ ^ r = 0) :
    ∀ r ∈ Finset.range p, c r = c 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Polynomial ℚ := ∑ r ∈ Finset.range p, Polynomial.C (c r : ℚ) * Polynomial.X ^ r
  have haeval : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_X_pow, map_natCast]
    exact h
  have hdvd : minpoly ℚ ζ ∣ P := minpoly.dvd ℚ ζ haeval
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic p ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hp.pos)).symm
  rw [hmin] at hdvd
  obtain ⟨Q, hPQ⟩ := hdvd
  have hcyc : Polynomial.cyclotomic p ℚ = ∑ r ∈ Finset.range p, Polynomial.X ^ r :=
    Polynomial.cyclotomic_prime ℚ p
  have hdeg_cyc : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hdeg_P : P.natDegree ≤ p - 1 := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun r hr => ?_⟩
    rw [Finset.mem_range] at hr
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
    omega
  have hcoeff_P : ∀ r ∈ Finset.range p, P.coeff r = (c r : ℚ) := by
    intro r hr
    change (Polynomial.lcoeff ℚ r) P = (c r : ℚ)
    simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd hr hnot
  have hQ_const : Q = Polynomial.C (Q.coeff 0) := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hcyc_ne : Polynomial.cyclotomic p ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero p ℚ
      have hdeg_add : (Polynomial.cyclotomic p ℚ).natDegree + Q.natDegree = P.natDegree := by
        rw [hPQ, Polynomial.natDegree_mul hcyc_ne hQ0]
      have hdegQ : Q.natDegree = 0 := by omega
      exact Polynomial.eq_C_of_natDegree_eq_zero hdegQ
  have hcoeff_eq : ∀ r ∈ Finset.range p, (c r : ℚ) = Q.coeff 0 := by
    intro r hr
    rw [← hcoeff_P r hr, hPQ, hQ_const, hcyc, Polynomial.coeff_mul_C]
    have hsum : (∑ x ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ x).coeff r = 1 := by
      change (Polynomial.lcoeff ℚ r)
        (∑ x ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ x) = 1
      simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hne
        simp [hne.symm]
      · intro hnot
        exact absurd hr hnot
    rw [hsum, one_mul, Polynomial.coeff_C_zero]
  intro r hr
  have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  have hq : (c r : ℚ) = (c 0 : ℚ) := (hcoeff_eq r hr).trans (hcoeff_eq 0 h0).symm
  exact Nat.cast_injective hq

/-- Vanishing of $\sum_{r=0}^4 N(r, 5, n) \zeta_5^r$ forces all five rank counts modulo $5$
to be equal (main.tex:1008–1014). -/
theorem rankCountMod_eq_of_sum_zeta5_eq_zero {n : ℕ}
    (h : ∑ r ∈ Finset.range 5, (rankCountMod (r : ℤ) 5 n : ℂ) * zeta5 ^ r = 0) :
    ∀ r ∈ Finset.range 5, rankCountMod (r : ℤ) 5 n = rankCountMod 0 5 n :=
  nat_eq_of_sum_primitiveRoot_prime_eq_zero Nat.prime_five isPrimitiveRoot_zeta5 h

/-- Deduction of Dyson's mod-5 rank conjecture for all $5n + 4$ from the vanishing of the
$(5, 4)$-dissection $U_{5,4}(R(\zeta_5; X)) = 0$ (Eq. `(eq:DRC5a)`). -/
theorem dysonMod5_of_dissect_eq_zero
    (h : PowerSeries.dissect 5 4 (rankGenSeries zeta5) = 0) (n : ℕ) (r : ℕ) (hr : r < 5) :
    rankCountMod (r : ℤ) 5 (5 * n + 4) = rankCountMod 0 5 (5 * n + 4) ∧
      5 * rankCountMod (r : ℤ) 5 (5 * n + 4) = Fintype.card (Nat.Partition (5 * n + 4)) := by
  have hcoeff : coeff n (PowerSeries.dissect 5 4 (rankGenSeries zeta5)) = 0 := by
    rw [h, map_zero]
  rw [PowerSeries.coeff_dissect, coeff_rankGenSeries_zeta5] at hcoeff
  have heq := rankCountMod_eq_of_sum_zeta5_eq_zero hcoeff
  have hr_eq : rankCountMod (r : ℤ) 5 (5 * n + 4) = rankCountMod 0 5 (5 * n + 4) :=
    heq r (Finset.mem_range.mpr hr)
  refine ⟨hr_eq, ?_⟩
  rw [← sum_rankCountMod_eq_card_partition (by norm_num : 0 < 5) (5 * n + 4)]
  calc 5 * rankCountMod (r : ℤ) 5 (5 * n + 4)
      = ∑ _j ∈ Finset.range 5, rankCountMod (r : ℤ) 5 (5 * n + 4) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = ∑ j ∈ Finset.range 5, rankCountMod (j : ℤ) 5 (5 * n + 4) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hr_eq, ← heq j hj]

/-- Equivalence between Eq. `(eq:DRC5a)` and Eq. `(eq:DRC5b)`:
$U_{5,4}(f(X)) = 0 \iff U_{5,3}(f(X^2)) = 0$. -/
theorem dissect_five_four_iff_expand_two (f : ℂ⟦X⟧) :
    PowerSeries.dissect 5 4 f = 0 ↔
      PowerSeries.dissect 5 3 (PowerSeries.expand 2 (by norm_num) f) = 0 := by
  constructor
  · intro h
    ext n
    rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_expand]
    split_ifs with hdvd
    · obtain ⟨m, hm⟩ := hdvd
      have hm_mod : m % 5 = 4 := by omega
      have hdiv : (5 * n + 3) / 2 = 5 * (m / 5) + 4 := by omega
      rw [hdiv]
      have h0 : coeff (m / 5) (PowerSeries.dissect 5 4 f) = 0 := by rw [h, map_zero]
      simpa only [PowerSeries.coeff_dissect] using h0
    · rfl
  · intro h
    ext k
    rw [PowerSeries.coeff_dissect, map_zero]
    have h0 : coeff (2 * k + 1)
        (PowerSeries.dissect 5 3 (PowerSeries.expand 2 (by norm_num) f)) = 0 := by
      rw [h, map_zero]
    rw [PowerSeries.coeff_dissect,
      show 5 * (2 * k + 1) + 3 = 2 * (5 * k + 4) by ring,
      PowerSeries.coeff_expand_mul] at h0
    exact h0

end

end Papers.arxiv_2012_06676
