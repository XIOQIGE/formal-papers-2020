module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noga Alon, Ron Holzman, "Near-sunflowers and focal families", arXiv:2010.05992v1,
https://arxiv.org/abs/2010.05992, DOI: https://doi.org/10.1007/s11856-023-2500-1. Original
paper copyright (c) 2020 the author(s) (published in Israel Journal of Mathematics, 2023),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2010_05992.Defs
public import PaperLib.InformationTheory.Coding.CoveringRate

import PaperLib.InformationTheory.Coding.LinearProgramming
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff

/-!
# Uniform Families, the Near-Sunflower Conjecture, and Pairwise Intersecting Symmetric Differences

Formalization of Section 6 of Alon–Holzman, *Near-sunflowers and focal families*
(`arXiv:2010.05992v1`, `near1.tex`), verified under standard Lean axioms:

1. **Section 6 Remarks**:
   - Arbitrarily large `k`-uniform families of pairwise disjoint sets (`k ≥ 1`) avoiding
     `3`-element `1`-focal set families (`exists_card_eq_sized_not_exists_isSetOneFocal_three`)
     and `3`-element binary focal families on `Fin (M * k)`
     (`exists_card_eq_sized_not_exists_isFocalFamily_three`).
   - Reduction of `k`-uniform near-sunflower-free families to sunflower-free families,
     yielding the Erdős–Rado bound `#ℱ ≤ (r - 1) ^ k * k!`
     (`card_le_erdosRado_of_sized_not_exists_nearSunflower`).
2. **Conjecture 6.1 and unconditional base cases**:
   - Universe-polymorphic predicate `NearSunflowerConjecture.{u}` with `_def`/`_iff` API.
   - Unconditional base cases for `r ≤ 3` (`card_lt_of_le_three`,
     `card_le_three_pow_of_le_three`), `k = 0` (`card_le_one_of_sized_zero`), and `k = 1`
     (`card_le_of_sized_one`).
3. **Theorem 6.2 and optimality bound**:
   - `card_le_rpow_of_sized_pairwise_inter_symmDiff`: any `k`-uniform family over
     `[DecidableEq α]` in which every ordered quadruple of distinct sets satisfies
     `((A ∆ B) ∩ (C ∆ D)).Nonempty` has size at most `2.148 ^ k` for all sufficiently large `k`,
     proved via the paper's truncated projection into
     `(A ∆ B).powerset.filter (fun S ↦ #S ≤ t + 1)`, Hamming ball entropy bound
     `TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase`, and tangent bound
     `Real.rpow_two_qaryEntropyBase_le` at `C₀ = 21479 / 10000`, `z = C₀⁻¹`.
   - `rpow_qaryEntropyBase_div_lt`: `2 ^ (2 * H₂(x) / (1 + 2 * x)) < 2.148` for `x ∈ [0, 1 / 2]`.
4. **Non-vacuity witnesses**:
   - Concrete `2`-uniform 4-set witness `{{0, 1}, {0, 2}, {1, 2}, {0, 3}}` in `Finset ℕ` and its
     `k`-uniform extension for all `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2010_05992

open Finset
open scoped symmDiff

/-! ### Section 6 Remarks: Pairwise Disjoint Focal-Free Families and Erdős–Rado Bound -/

/-- A family of pairwise disjoint nonempty sets contains no `3`-element `1`-focal
subfamily. -/
theorem not_exists_isSetOneFocal_three_of_pairwiseDisjoint {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hne : ∀ A ∈ ℱ, A.Nonempty)
    (hdisj : (ℱ : Set (Finset α)).PairwiseDisjoint id) :
    ¬ ∃ ℋ ⊆ ℱ, #ℋ = 3 ∧ IsSetOneFocalFamily ℋ := by
  rintro ⟨ℋ, hℋℱ, hℋ3, A, hA⟩
  obtain ⟨hAℋ, hA_cov⟩ := isSetOneFocalWithFocus_iff.mp hA
  obtain ⟨a, haA⟩ := hne A (hℋℱ hAℋ)
  have hcard : 1 ≤ #((ℋ.erase A).filter (a ∈ ·)) := by
    simpa [hℋ3] using hA_cov a haA
  obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < #((ℋ.erase A).filter (a ∈ ·)))
  rw [mem_filter, mem_erase] at hB
  exact Finset.disjoint_left.mp
    (hdisj (hℋℱ hAℋ) (hℋℱ hB.1.2) hB.1.1.symm) haA hB.2

/-- For every `k ≥ 1` and `M : ℕ`, there exists a `k`-uniform family of `M` sets in `Finset ℕ`
containing no `3`-element `1`-focal subfamily. -/
theorem exists_card_eq_sized_not_exists_isSetOneFocal_three {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    ∃ ℱ : Finset (Finset ℕ), (ℱ : Set (Finset ℕ)).Sized k ∧ #ℱ = M ∧
      ¬ ∃ ℋ ⊆ ℱ, #ℋ = 3 ∧ IsSetOneFocalFamily ℋ := by
  let block : ℕ → Finset ℕ := fun j ↦ Finset.Ico (j * k) (j * k + k)
  let ℱ : Finset (Finset ℕ) := (Finset.range M).image block
  have hblock_ne : ∀ j : ℕ, (block j).Nonempty := fun j ↦
    ⟨j * k, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hblock_disj : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → Disjoint (block j₁) (block j₂) := by
    intro j₁ j₂ hlt
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_Ico] at hx₁ hx₂
    have hmul : (j₁ + 1) * k ≤ j₂ * k := Nat.mul_le_mul_right k hlt
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hblock_inj : Function.Injective block := by
    intro j₁ j₂ heq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · obtain ⟨x, hx⟩ := hblock_ne j₁
      exact absurd (heq ▸ hx) (Finset.disjoint_left.mp (hblock_disj hlt) hx)
    · rfl
    · obtain ⟨x, hx⟩ := hblock_ne j₂
      exact absurd (heq.symm ▸ hx) (Finset.disjoint_left.mp (hblock_disj hgt) hx)
  refine ⟨ℱ, fun A hA ↦ ?_, ?_, not_exists_isSetOneFocal_three_of_pairwiseDisjoint ?_ ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.mp hA
    simp [block]
  · rw [card_image_of_injective _ hblock_inj, card_range]
  · intro A hA
    obtain ⟨j, -, rfl⟩ := mem_image.mp hA
    exact hblock_ne j
  · intro A hA B hB hAB
    obtain ⟨j₁, -, rfl⟩ := mem_image.mp hA
    obtain ⟨j₂, -, rfl⟩ := mem_image.mp hB
    have hj : j₁ ≠ j₂ := fun h ↦ hAB (congrArg block h)
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact hblock_disj hlt
    · exact (hblock_disj hgt).symm

/-- Any set family whose binary indicator image is focal is `1`-focal as a set family. -/
theorem isSetOneFocalFamily_of_isFocalFamily_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℋ : Finset (Finset ι)} (h : IsFocalFamily (ℋ.image equivZMod2Fun)) :
    IsSetOneFocalFamily ℋ := by
  obtain ⟨x₀, hx₀⟩ := isFocalFamily_iff.mp h
  exact isOneSidedFocalFamily_one_image_equivZMod2Fun.mp
    ⟨x₀, (isFocalWithFocus_zmod2_iff_oneSided.mp hx₀).2⟩

/-- For every `k ≥ 1` and `M : ℕ`, there exists a `k`-uniform family of `M` subsets of
`Fin (M * k)` whose binary indicator image contains no `3`-element focal subfamily. -/
theorem exists_card_eq_sized_not_exists_isFocalFamily_three {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    ∃ ℱ : Finset (Finset (Fin (M * k))), (ℱ : Set (Finset (Fin (M * k)))).Sized k ∧
      #ℱ = M ∧ ¬ ∃ ℋ ⊆ ℱ, #ℋ = 3 ∧ IsFocalFamily (ℋ.image equivZMod2Fun) := by
  let block : Fin M → Finset (Fin (M * k)) := fun j ↦
    (Finset.univ : Finset (Fin k)).image fun i ↦ finProdFinEquiv (j, i)
  let ℱ : Finset (Finset (Fin (M * k))) := (Finset.univ : Finset (Fin M)).image block
  have hblock_ne : ∀ j : Fin M, (block j).Nonempty := fun j ↦
    ⟨finProdFinEquiv (j, ⟨0, hk⟩), mem_image.mpr ⟨⟨0, hk⟩, mem_univ _, rfl⟩⟩
  have hblock_disj : ∀ {j₁ j₂ : Fin M}, j₁ ≠ j₂ → Disjoint (block j₁) (block j₂) := by
    intro j₁ j₂ hj
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i₁, -, rfl⟩ := mem_image.mp hx₁
    obtain ⟨i₂, -, heq⟩ := mem_image.mp hx₂
    exact hj (congrArg Prod.fst (finProdFinEquiv.injective heq)).symm
  have hblock_inj : Function.Injective block := by
    intro j₁ j₂ heq
    by_contra hj
    obtain ⟨x, hx⟩ := hblock_ne j₁
    exact Finset.disjoint_left.mp (hblock_disj hj) hx (heq ▸ hx)
  have hno1 : ¬ ∃ ℋ ⊆ ℱ, #ℋ = 3 ∧ IsSetOneFocalFamily ℋ := by
    refine not_exists_isSetOneFocal_three_of_pairwiseDisjoint ?_ ?_
    · intro A hA
      obtain ⟨j, -, rfl⟩ := mem_image.mp hA
      exact hblock_ne j
    · intro A hA B hB hAB
      obtain ⟨j₁, -, rfl⟩ := mem_image.mp hA
      obtain ⟨j₂, -, rfl⟩ := mem_image.mp hB
      exact hblock_disj fun h ↦ hAB (congrArg block h)
  refine ⟨ℱ, fun A hA ↦ ?_, ?_, fun ⟨ℋ, hℋℱ, hℋ3, hℋfoc⟩ ↦
    hno1 ⟨ℋ, hℋℱ, hℋ3, isSetOneFocalFamily_of_isFocalFamily_image hℋfoc⟩⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.mp hA
    rw [card_image_of_injective _ fun i₁ i₂ h ↦
      congrArg Prod.snd (finProdFinEquiv.injective h), card_univ, Fintype.card_fin]
  · rw [card_image_of_injective _ hblock_inj, card_univ, Fintype.card_fin]

private lemma exists_sunflower_of_card_lt {α : Type*} [DecidableEq α] {k r : ℕ} :
    ∀ {ℱ : Finset (Finset α)}, (∀ A ∈ ℱ, #A ≤ k) → (r - 1) ^ k * k.factorial < #ℱ →
      ∃ 𝒮 ⊆ ℱ, #𝒮 = r ∧ IsSunflower 𝒮 := by
  rcases r with _ | _ | _ | r'
  · intro ℱ _ _
    exact ⟨∅, empty_subset ℱ, card_empty, fun _ ↦ Or.inl (by simp)⟩
  · intro ℱ _ hcard
    obtain ⟨A, hA⟩ := card_pos.mp (Nat.zero_lt_of_lt hcard)
    exact ⟨{A}, singleton_subset_iff.mpr hA, card_singleton A,
      isSunflower_iff_exists_core.mpr ⟨∅, fun X hX Y hY hXY ↦
        absurd ((mem_singleton.mp hX).trans (mem_singleton.mp hY).symm) hXY⟩⟩
  · intro ℱ _ hcard
    have h1 : 1 < #ℱ :=
      Nat.lt_of_le_of_lt (Nat.factorial_pos k) (by simpa using hcard)
    obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp h1
    refine ⟨{A, B}, insert_subset hA (singleton_subset_iff.mpr hB), card_pair hAB,
      isSunflower_iff_exists_core.mpr ⟨A ∩ B, fun X hX Y hY hXY ↦ ?_⟩⟩
    simp only [mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact absurd rfl hXY
    · rfl
    · exact inter_comm X Y
    · exact absurd rfl hXY
  · set p : ℕ := r' + 3
    have hp : 3 ≤ p := by omega
    induction k with
    | zero =>
      intro ℱ hk hcard
      have hsub : ℱ ⊆ {∅} := fun A hA ↦
        mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk A hA)))
      have hle : #ℱ ≤ 1 := (card_le_card hsub).trans (by simp)
      simp only [pow_zero, Nat.factorial_zero, mul_one] at hcard
      omega
    | succ k ih =>
      intro ℱ hk hcard
      by_contra hno
      classical
      let ℱ₁ : Finset (Finset α) := ℱ.erase ∅
      let cands : Finset (Finset (Finset α)) :=
        ℱ₁.powerset.filter fun 𝒟 ↦ (𝒟 : Set (Finset α)).Pairwise Disjoint
      have hcands_ne : cands.Nonempty :=
        ⟨∅, mem_filter.mpr ⟨empty_mem_powerset ℱ₁, by simp⟩⟩
      obtain ⟨𝒟, h𝒟_mem, h𝒟_max⟩ := exists_max_image cands card hcands_ne
      obtain ⟨h𝒟_pow, h𝒟_disj⟩ := mem_filter.mp h𝒟_mem
      have h𝒟 : 𝒟 ⊆ ℱ₁ := mem_powerset.mp h𝒟_pow
      have hdisj_lt : ∀ {ℰ : Finset (Finset α)}, ℰ ⊆ ℱ →
          (ℰ : Set (Finset α)).Pairwise Disjoint → #ℰ < p := by
        intro ℰ hℰℱ hℰ
        by_contra! hpℰ
        obtain ⟨𝒮, h𝒮ℰ, h𝒮p⟩ := exists_subset_card_eq hpℰ
        exact hno ⟨𝒮, h𝒮ℰ.trans hℰℱ, h𝒮p, isSunflower_iff_exists_core.mpr
          ⟨∅, fun A hA B hB hAB ↦ disjoint_iff_inter_eq_empty.mp
            (hℰ (h𝒮ℰ hA) (h𝒮ℰ hB) hAB)⟩⟩
      have hident : (p - 1) * (k + 1) * ((p - 1) ^ k * k.factorial) =
          (p - 1) ^ (k + 1) * (k + 1).factorial := by
        rw [Nat.pow_succ, Nat.factorial_succ]; ac_rfl
      have hbound : #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial) < #ℱ₁ := by
        by_cases hempty : ∅ ∈ ℱ
        · have hnotMem : ∅ ∉ 𝒟 := fun h ↦ (mem_erase.mp (h𝒟 h)).1 rfl
          have hins_sub : insert ∅ 𝒟 ⊆ ℱ :=
            insert_subset_iff.mpr ⟨hempty, h𝒟.trans (erase_subset ∅ ℱ)⟩
          have hins_disj :
              ((insert ∅ 𝒟 : Finset (Finset α)) : Set (Finset α)).Pairwise Disjoint := by
            rw [coe_insert]
            exact Set.pairwise_insert_of_symm.mpr ⟨h𝒟_disj, fun _ _ _ ↦ disjoint_bot_left⟩
          have hlt_ins : #(insert ∅ 𝒟) < p := hdisj_lt hins_sub hins_disj
          rw [card_insert_of_notMem hnotMem] at hlt_ins
          have h𝒟_lt : #𝒟 < p - 1 := by omega
          have hpos : 0 < (k + 1) * ((p - 1) ^ k * k.factorial) :=
            Nat.mul_pos (Nat.succ_pos k)
              (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos k))
          have hstrict : #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial) <
              (p - 1) ^ (k + 1) * (k + 1).factorial := by
            calc #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial)
                = #𝒟 * ((k + 1) * ((p - 1) ^ k * k.factorial)) := Nat.mul_assoc _ _ _
              _ < (p - 1) * ((k + 1) * ((p - 1) ^ k * k.factorial)) :=
                  Nat.mul_lt_mul_of_pos_right h𝒟_lt hpos
              _ = (p - 1) * (k + 1) * ((p - 1) ^ k * k.factorial) := (Nat.mul_assoc _ _ _).symm
              _ = (p - 1) ^ (k + 1) * (k + 1).factorial := hident
          have hcard_er : (p - 1) ^ (k + 1) * (k + 1).factorial ≤ #ℱ₁ := by
            have her : #ℱ₁ + 1 = #ℱ := card_erase_add_one hempty
            omega
          exact hstrict.trans_le hcard_er
        · have hℱ₁_eq : ℱ₁ = ℱ := erase_eq_of_notMem hempty
          rw [hℱ₁_eq]
          have h𝒟_le : #𝒟 ≤ p - 1 := by
            have := hdisj_lt (h𝒟.trans (erase_subset ∅ ℱ)) h𝒟_disj; omega
          calc #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial)
              ≤ (p - 1) * (k + 1) * ((p - 1) ^ k * k.factorial) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h𝒟_le)
            _ = (p - 1) ^ (k + 1) * (k + 1).factorial := hident
            _ < #ℱ := hcard
      let U : Finset α := 𝒟.biUnion id
      have hU_card : #U ≤ #𝒟 * (k + 1) := by
        calc #(𝒟.biUnion id) ≤ ∑ B ∈ 𝒟, #B := card_biUnion_le
          _ ≤ ∑ _B ∈ 𝒟, (k + 1) := sum_le_sum fun B hB ↦ hk B (mem_of_mem_erase (h𝒟 hB))
          _ = #𝒟 * (k + 1) := by simp
      have hhit : ∀ A ∈ ℱ₁, ∃ x ∈ U, x ∈ A := fun A hA ↦ by
        by_cases hA𝒟 : A ∈ 𝒟
        · obtain ⟨x, hxA⟩ := nonempty_iff_ne_empty.mpr (ne_of_mem_erase hA)
          exact ⟨x, mem_biUnion.mpr ⟨A, hA𝒟, hxA⟩, hxA⟩
        · have hnot_all : ¬ ∀ B ∈ 𝒟, Disjoint A B := fun hall ↦ by
            have hins : insert A 𝒟 ∈ cands := mem_filter.mpr
              ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hA, h𝒟⟩), by
                rw [coe_insert]
                exact Set.pairwise_insert_of_symm.mpr ⟨h𝒟_disj, fun B hB _ ↦ hall B hB⟩⟩
            have hle := h𝒟_max (insert A 𝒟) hins
            rw [card_insert_of_notMem hA𝒟] at hle; omega
          push Not at hnot_all
          obtain ⟨B, hB, hAB⟩ := hnot_all
          obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.mp hAB
          exact ⟨x, mem_biUnion.mpr ⟨B, hB, hxB⟩, hxA⟩
      have hcov : ℱ₁ ⊆ U.biUnion fun x ↦ ℱ₁.filter (x ∈ ·) := fun A hA ↦ by
        obtain ⟨x, hxU, hxA⟩ := hhit A hA
        exact mem_biUnion.mpr ⟨x, hxU, mem_filter.mpr ⟨hA, hxA⟩⟩
      have hex_x : ∃ x₀ ∈ U, (p - 1) ^ k * k.factorial < #(ℱ₁.filter (x₀ ∈ ·)) := by
        by_contra! hall
        have hsum_le : ∑ x ∈ U, #(ℱ₁.filter (x ∈ ·)) ≤ #U * ((p - 1) ^ k * k.factorial) := by
          calc ∑ x ∈ U, #(ℱ₁.filter (x ∈ ·))
              ≤ ∑ _x ∈ U, ((p - 1) ^ k * k.factorial) := sum_le_sum hall
            _ = #U * ((p - 1) ^ k * k.factorial) := by simp
        have hlt : #U * ((p - 1) ^ k * k.factorial) < ∑ x ∈ U, #(ℱ₁.filter (x ∈ ·)) := by
          calc #U * ((p - 1) ^ k * k.factorial)
              ≤ #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial) := Nat.mul_le_mul_right _ hU_card
            _ < #ℱ₁ := hbound
            _ ≤ #(U.biUnion fun x ↦ ℱ₁.filter (x ∈ ·)) := card_le_card hcov
            _ ≤ ∑ x ∈ U, #(ℱ₁.filter (x ∈ ·)) := card_biUnion_le
        omega
      obtain ⟨x₀, -, hx₀_lt⟩ := hex_x
      let 𝒢 : Finset (Finset α) := ℱ₁.filter (x₀ ∈ ·)
      let ℱ' : Finset (Finset α) := 𝒢.image (·.erase x₀)
      have h𝒢_inj : Set.InjOn (fun A : Finset α ↦ A.erase x₀) 𝒢 := by
        intro A₁ hA₁ A₂ hA₂ her
        change A₁.erase x₀ = A₂.erase x₀ at her
        rw [← insert_erase (mem_filter.mp (mem_coe.mp hA₁)).2, her,
          insert_erase (mem_filter.mp (mem_coe.mp hA₂)).2]
      have hℱ'_card : (p - 1) ^ k * k.factorial < #ℱ' := by
        rwa [card_image_of_injOn h𝒢_inj]
      have hℱ'_le : ∀ B ∈ ℱ', #B ≤ k := fun B hB ↦ by
        obtain ⟨A, hA𝒢, rfl⟩ := mem_image.mp hB
        obtain ⟨hAℱ₁, hx₀A⟩ := mem_filter.mp hA𝒢
        have hAle := hk A (mem_of_mem_erase hAℱ₁)
        rw [card_erase_of_mem hx₀A]; omega
      obtain ⟨𝒮', h𝒮'ℱ', h𝒮'_card, h𝒮'_sun⟩ := ih hℱ'_le hℱ'_card
      obtain ⟨C, hC⟩ := isSunflower_iff_exists_core.mp h𝒮'_sun
      have hx₀_not : ∀ B ∈ 𝒮', x₀ ∉ B := fun B hB ↦ by
        obtain ⟨A, -, rfl⟩ := mem_image.mp (h𝒮'ℱ' hB)
        exact notMem_erase x₀ A
      have h𝒮_sub : 𝒮'.image (insert x₀) ⊆ ℱ := fun S hS ↦ by
        obtain ⟨B, hB𝒮', rfl⟩ := mem_image.mp hS
        obtain ⟨A, hA𝒢, rfl⟩ := mem_image.mp (h𝒮'ℱ' hB𝒮')
        obtain ⟨hAℱ₁, hx₀A⟩ := mem_filter.mp hA𝒢
        rw [insert_erase hx₀A]
        exact mem_of_mem_erase hAℱ₁
      have hins_inj : Set.InjOn (insert x₀) (𝒮' : Set (Finset α)) := fun B₁ hB₁ B₂ hB₂ heq ↦ by
        rw [← erase_insert (hx₀_not B₁ (mem_coe.mp hB₁)), heq,
          erase_insert (hx₀_not B₂ (mem_coe.mp hB₂))]
      have h𝒮_sun : IsSunflower (𝒮'.image (insert x₀)) := by
        refine isSunflower_iff_exists_core.mpr ⟨insert x₀ C, fun S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩
        obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp hS₁
        obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp hS₂
        have hB₁₂ : B₁ ≠ B₂ := fun h ↦ hne (congrArg (insert x₀) h)
        rw [← insert_inter_distrib, hC hB₁ hB₂ hB₁₂]
      exact hno ⟨𝒮'.image (insert x₀), h𝒮_sub,
        (card_image_of_injOn hins_inj).trans h𝒮'_card, h𝒮_sun⟩

/-- Any upper bound on the cardinality of `k`-uniform sunflower-free families applies to
near-sunflower-free families; in particular, the Erdős–Rado bound holds. -/
theorem card_le_erdosRado_of_sized_not_exists_nearSunflower {α : Type*} [DecidableEq α]
    {k r : ℕ} {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hno : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsNearSunflower ℋ) :
    #ℱ ≤ (r - 1) ^ k * k.factorial := by
  by_contra! hlt
  obtain ⟨𝒮, h𝒮ℱ, h𝒮r, h𝒮sun⟩ := exists_sunflower_of_card_lt (fun _ hA ↦ (hℱ hA).le) hlt
  exact hno ⟨𝒮, h𝒮ℱ, h𝒮r, IsNearSunflower.of_isSunflower h𝒮sun⟩

/-! ### Conjecture 6.1 and Unconditional Base Cases -/

/-- The `k`-uniform near-sunflower conjecture: for every `r ≥ 4`, there exists `C > 0` such that
every `k`-uniform family avoiding `r`-element near-sunflowers has size at most `C ^ k`. -/
def NearSunflowerConjecture.{u} : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ {α : Type u} [DecidableEq α] (k : ℕ)
    (ℱ : Finset (Finset α)), (ℱ : Set (Finset α)).Sized k →
    (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsNearSunflower ℋ) → (#ℱ : ℝ) ≤ C ^ k

/-- Definitional equality unfolding `NearSunflowerConjecture`. -/
theorem nearSunflowerConjecture_def.{u} :
    NearSunflowerConjecture.{u} =
      (∀ r : ℕ, 4 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ {α : Type u} [DecidableEq α] (k : ℕ)
        (ℱ : Finset (Finset α)), (ℱ : Set (Finset α)).Sized k →
        (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsNearSunflower ℋ) → (#ℱ : ℝ) ≤ C ^ k) := by
  rfl

/-- Equivalence unfolding `NearSunflowerConjecture`. -/
@[simp, grind =]
theorem nearSunflowerConjecture_iff.{u} :
    NearSunflowerConjecture.{u} ↔
      ∀ r : ℕ, 4 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ {α : Type u} [DecidableEq α] (k : ℕ)
        (ℱ : Finset (Finset α)), (ℱ : Set (Finset α)).Sized k →
        (¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsNearSunflower ℋ) → (#ℱ : ℝ) ≤ C ^ k := by
  exact Iff.rfl

/-- Any family avoiding an `r`-element near-sunflower with `r ≤ 3` has fewer than `r` sets. -/
theorem card_lt_of_le_three {α : Type*} [DecidableEq α] {r : ℕ} (hr : r ≤ 3)
    {ℱ : Finset (Finset α)} (hno : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsNearSunflower ℋ) :
    #ℱ < r := by
  by_contra! hle
  obtain ⟨ℋ, hℋℱ, hℋr⟩ := Finset.exists_subset_card_eq hle
  exact hno ⟨ℋ, hℋℱ, hℋr, isNearSunflower_of_card_le_three (hℋr.symm ▸ hr)⟩

/-- For `k ≥ 1` and `r ≤ 3`, any family avoiding `r`-element near-sunflowers has size at most
`3 ^ k`. -/
theorem card_le_three_pow_of_le_three {α : Type*} [DecidableEq α] {k r : ℕ}
    (hk : 1 ≤ k) (hr : r ≤ 3) {ℱ : Finset (Finset α)}
    (hno : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsNearSunflower ℋ) :
    #ℱ ≤ 3 ^ k := by
  have hlt := card_lt_of_le_three hr hno
  have hkpow : 3 ≤ 3 ^ k := Nat.le_self_pow (by omega) 3
  omega

/-- Every `0`-uniform family of finite sets has cardinality at most `1`. -/
theorem card_le_one_of_sized_zero {α : Type*} {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized 0) : #ℱ ≤ 1 :=
  Finset.card_le_one.mpr fun _ hA _ hB ↦ hℱ.subsingleton hA hB

/-- Every `1`-uniform family of finite sets is a sunflower with empty core. -/
theorem isSunflower_of_sized_one {α : Type*} [DecidableEq α] {ℋ : Finset (Finset α)}
    (hℋ : (ℋ : Set (Finset α)).Sized 1) : IsSunflower ℋ := by
  refine isSunflower_iff_exists_core.mpr ⟨∅, fun A hA B hB hAB ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hℋ hA)
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hℋ hB)
  have hab : a ≠ b := fun h ↦ hAB (congrArg singleton h)
  simp [hab]

/-- Every `1`-uniform family of finite sets is a near-sunflower. -/
theorem isNearSunflower_of_sized_one {α : Type*} [DecidableEq α] {ℋ : Finset (Finset α)}
    (hℋ : (ℋ : Set (Finset α)).Sized 1) : IsNearSunflower ℋ :=
  IsNearSunflower.of_isSunflower (isSunflower_of_sized_one hℋ)

/-- A `1`-uniform family avoiding `r`-element near-sunflowers has size at most `(r - 1) ^ 1`. -/
theorem card_le_of_sized_one {α : Type*} [DecidableEq α] {r : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized 1)
    (hno : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsNearSunflower ℋ) :
    #ℱ ≤ (r - 1) ^ 1 := by
  rw [pow_one]
  by_contra! hgt
  have hle : r ≤ #ℱ := by omega
  obtain ⟨ℋ, hℋℱ, hℋr⟩ := Finset.exists_subset_card_eq hle
  exact hno ⟨ℋ, hℋℱ, hℋr, isNearSunflower_of_sized_one (hℱ.mono hℋℱ)⟩

/-- Real-valued cardinality bound for a `1`-uniform family avoiding `r`-element near-sunflowers
when `1 ≤ r`. -/
theorem card_le_real_of_sized_one {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized 1)
    (hno : ¬ ∃ ℋ ⊆ ℱ, #ℋ = r ∧ IsNearSunflower ℋ) :
    (#ℱ : ℝ) ≤ ((r : ℝ) - 1) ^ (1 : ℕ) := by
  have h := card_le_of_sized_one hℱ hno
  rw [pow_one] at h ⊢
  have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  exact hsub ▸ Nat.cast_le.mpr h

/-! ### Entropy Tangent Bound and Optimality Estimate -/

private lemma rpow_two_qaryEntropyBase_le_cZero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (2 : ℝ) ^ Real.qaryEntropyBase 2 x ≤ (21479 / 10000 : ℝ) ^ ((1 / 2 : ℝ) + x) := by
  have hC₀_pos : (0 : ℝ) < 21479 / 10000 := by norm_num
  have hC₀_ge : (1 : ℝ) ≤ 21479 / 10000 := by norm_num
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp only [Real.qaryEntropyBase_zero, Real.rpow_zero, add_zero]
    exact Real.one_le_rpow hC₀_ge (by norm_num)
  · have hx_lt : x < 1 := by linarith
    let z : ℝ := (21479 / 10000 : ℝ)⁻¹
    have hz_pos : 0 < z := by norm_num [z]
    have h1 : (2 : ℝ) ^ Real.qaryEntropyBase 2 x ≤ (1 + z) * z ^ (-x) :=
      Real.rpow_two_qaryEntropyBase_le hx_pos hx_lt hz_pos
    have hsq : (1 + z) ^ 2 ≤ (21479 / 10000 : ℝ) := by norm_num [z]
    have h1z_le : 1 + z ≤ (21479 / 10000 : ℝ) ^ (1 / 2 : ℝ) := by
      have h1z_nn : 0 ≤ 1 + z := by linarith
      calc
        1 + z = ((1 + z) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (1 + z) 2, ← Real.rpow_mul h1z_nn]
          norm_num
        _ ≤ (21479 / 10000 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    have hz_rpow : z ^ (-x) = (21479 / 10000 : ℝ) ^ x := by
      rw [show z = (21479 / 10000 : ℝ)⁻¹ from rfl, Real.inv_rpow hC₀_pos.le,
        Real.rpow_neg hC₀_pos.le, inv_inv]
    calc
      (2 : ℝ) ^ Real.qaryEntropyBase 2 x ≤ (1 + z) * z ^ (-x) := h1
      _ ≤ (21479 / 10000 : ℝ) ^ (1 / 2 : ℝ) * z ^ (-x) :=
        mul_le_mul_of_nonneg_right h1z_le (Real.rpow_nonneg hz_pos.le _)
      _ = (21479 / 10000 : ℝ) ^ (1 / 2 : ℝ) * (21479 / 10000 : ℝ) ^ x := by rw [hz_rpow]
      _ = (21479 / 10000 : ℝ) ^ ((1 / 2 : ℝ) + x) := (Real.rpow_add hC₀_pos _ _).symm

/-- For every `x ∈ [0, 1 / 2]`, `2 ^ (2 * H₂(x) / (1 + 2 * x)) < 2148 / 1000`. -/
theorem rpow_qaryEntropyBase_div_lt {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (2 : ℝ) ^ (2 * Real.qaryEntropyBase 2 x / (1 + 2 * x)) < (2148 / 1000 : ℝ) := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 / 2 := hx.2
  have hden : 0 < 1 + 2 * x := by linarith
  have hC₀ : (21479 / 10000 : ℝ) < 2148 / 1000 := by norm_num
  have hbase := rpow_two_qaryEntropyBase_le_cZero hx0 hx1
  have hexp : ((2 : ℝ) ^ Real.qaryEntropyBase 2 x) ^ (2 / (1 + 2 * x)) ≤
      ((21479 / 10000 : ℝ) ^ ((1 / 2 : ℝ) + x)) ^ (2 / (1 + 2 * x)) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hbase (by positivity)
  have hlhs : ((2 : ℝ) ^ Real.qaryEntropyBase 2 x) ^ (2 / (1 + 2 * x)) =
      (2 : ℝ) ^ (2 * Real.qaryEntropyBase 2 x / (1 + 2 * x)) := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hrhs : ((21479 / 10000 : ℝ) ^ ((1 / 2 : ℝ) + x)) ^ (2 / (1 + 2 * x)) =
      (21479 / 10000 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]
    have hmul : ((1 / 2 : ℝ) + x) * (2 / (1 + 2 * x)) = 1 := by
      field_simp [hden.ne']
    rw [hmul, Real.rpow_one]
  rw [hlhs, hrhs] at hexp
  exact hexp.trans_lt hC₀

/-! ### Theorem 6.2: Families with Pairwise Intersecting Symmetric Differences -/

private lemma card_sub_two_le_sum_choose {α : Type*} [DecidableEq α]
    {k : ℕ} {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hinter : ∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ, ∀ D ∈ ℱ,
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
      ((A ∆ B) ∩ (C ∆ D)).Nonempty)
    (hcard : 3 ≤ #ℱ) :
    ∃ t < k, #ℱ - 2 ≤ ∑ j ∈ Finset.range (t + 2), (2 * (k - t)).choose j := by
  classical
  let P : Finset (Finset α × Finset α) := (ℱ ×ˢ ℱ).filter fun p ↦ p.1 ≠ p.2
  have hP_ne : P.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #ℱ)
    exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
  obtain ⟨⟨A, B⟩, hAB_P, hmax⟩ := Finset.exists_mem_eq_sup P hP_ne fun p ↦ #(p.1 ∩ p.2)
  obtain ⟨hAB_prod, hAB⟩ := mem_filter.mp hAB_P
  obtain ⟨hA, hB⟩ := mem_product.mp hAB_prod
  change A ≠ B at hAB
  have hmax_le : ∀ C ∈ ℱ, ∀ D ∈ ℱ, C ≠ D → #(C ∩ D) ≤ #(A ∩ B) := fun C hC D hD hCD ↦ by
    have hmem : (C, D) ∈ P := mem_filter.mpr ⟨mem_product.mpr ⟨hC, hD⟩, hCD⟩
    simpa [hmax] using Finset.le_sup (f := fun p : Finset α × Finset α ↦ #(p.1 ∩ p.2)) hmem
  let t : ℕ := #(A ∩ B)
  have ht_lt : t < k := by
    have hle : t ≤ k := (card_le_card inter_subset_left).trans_eq (hℱ hA)
    by_contra! hge
    have hteq : #(A ∩ B) = #A := by rw [hℱ hA]; omega
    have hinter_eq : A ∩ B = A := Finset.eq_of_subset_of_card_le inter_subset_left hteq.ge
    have hsub : A ⊆ B := hinter_eq ▸ inter_subset_right
    exact hAB (Finset.eq_of_subset_of_card_le hsub (by rw [hℱ hA, hℱ hB]))
  have hsymm_card : #(A ∆ B) = 2 * (k - t) := by
    rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
    have h1 : #(A \ B) + #(A ∩ B) = #A := card_sdiff_add_card_inter A B
    have h2 : #(B \ A) + #(B ∩ A) = #B := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h2
    rw [hℱ hA] at h1; rw [hℱ hB] at h2
    change #(A \ B) + t = k at h1; change #(B \ A) + t = k at h2
    omega
  let trunc : Finset α → Finset α := fun E ↦
    if h : #E ≤ t then E else (Finset.exists_subset_card_eq (by omega : t + 1 ≤ #E)).choose
  let f : Finset α → Finset α := fun C ↦ trunc (C ∩ (A ∆ B))
  have hf_sub : ∀ C : Finset α, f C ⊆ C ∩ (A ∆ B) := fun C ↦ by
    dsimp [f, trunc]; split_ifs with h
    · exact Subset.rfl
    · exact (Finset.exists_subset_card_eq (by omega : t + 1 ≤ #(C ∩ (A ∆ B)))).choose_spec.1
  have hf_card_le : ∀ C : Finset α, #(f C) ≤ t + 1 := fun C ↦ by
    dsimp [f, trunc]; split_ifs with h
    · omega
    · rw [(Finset.exists_subset_card_eq (by omega : t + 1 ≤ #(C ∩ (A ∆ B)))).choose_spec.2]
  have hf_mem : ∀ C ∈ ℱ \ {A, B}, f C ∈ (A ∆ B).powerset.filter (fun S ↦ #S ≤ t + 1) :=
    fun C _ ↦ mem_filter.mpr
      ⟨mem_powerset.mpr ((hf_sub C).trans inter_subset_right), hf_card_le C⟩
  have hf_inj : Set.InjOn f (ℱ \ {A, B} : Finset (Finset α)) := by
    intro C hC D hD hfg
    by_contra hCD
    rw [mem_coe, mem_sdiff, mem_insert, mem_singleton, not_or] at hC hD
    obtain ⟨hCℱ, hCA, hCB⟩ := hC
    obtain ⟨hDℱ, hDA, hDB⟩ := hD
    have hcard_eq : #(f C) = #(f D) := congrArg Finset.card hfg
    by_cases hCt : #(C ∩ (A ∆ B)) ≤ t <;> by_cases hDt : #(D ∩ (A ∆ B)) ≤ t
    · have heq : C ∩ (A ∆ B) = D ∩ (A ∆ B) := by
        simpa [f, trunc, hCt, hDt] using hfg
      obtain ⟨x, hx⟩ := hinter A hA B hB C hCℱ D hDℱ hAB
        (Ne.symm hCA) (Ne.symm hDA) (Ne.symm hCB) (Ne.symm hDB) hCD
      rw [mem_inter] at hx
      have hxAB : x ∈ A ∆ B := hx.1
      rcases mem_symmDiff.mp hx.2 with ⟨hxC, hxD⟩ | ⟨hxD, hxC⟩
      · have hx' : x ∈ D ∩ (A ∆ B) := heq ▸ mem_inter.mpr ⟨hxC, hxAB⟩
        exact hxD (mem_inter.mp hx').1
      · have hx' : x ∈ C ∩ (A ∆ B) := heq.symm ▸ mem_inter.mpr ⟨hxD, hxAB⟩
        exact hxC (mem_inter.mp hx').1
    · have h1 : #(f C) ≤ t := by simp [f, trunc, hCt]
      have h2 : #(f D) = t + 1 := by
        dsimp [f, trunc]; split_ifs
        exact (Finset.exists_subset_card_eq (by omega : t + 1 ≤ #(D ∩ (A ∆ B)))).choose_spec.2
      omega
    · have h1 : #(f C) = t + 1 := by
        dsimp [f, trunc]; split_ifs
        exact (Finset.exists_subset_card_eq (by omega : t + 1 ≤ #(C ∩ (A ∆ B)))).choose_spec.2
      have h2 : #(f D) ≤ t := by simp [f, trunc, hDt]
      omega
    · have h1 : #(f C) = t + 1 := by
        dsimp [f, trunc]; split_ifs
        exact (Finset.exists_subset_card_eq (by omega : t + 1 ≤ #(C ∩ (A ∆ B)))).choose_spec.2
      have hsubC : f C ⊆ C := (hf_sub C).trans inter_subset_left
      have hsubD : f C ⊆ D := hfg ▸ (hf_sub D).trans inter_subset_left
      have hsubCD : f C ⊆ C ∩ D := subset_inter hsubC hsubD
      have hle_max : #(C ∩ D) ≤ t := hmax_le C hCℱ D hDℱ hCD
      have hle_card : #(f C) ≤ #(C ∩ D) := card_le_card hsubCD
      omega
  have hcard_le : #(ℱ \ {A, B}) ≤ #((A ∆ B).powerset.filter (fun S ↦ #S ≤ t + 1)) :=
    Finset.card_le_card_of_injOn f (fun C hC ↦ hf_mem C hC) hf_inj
  have hsdiff_card : #(ℱ \ {A, B}) = #ℱ - 2 := by
    have hsub : ({A, B} : Finset (Finset α)) ⊆ ℱ :=
      insert_subset_iff.mpr ⟨hA, singleton_subset_iff.mpr hB⟩
    have hsum := card_sdiff_add_card_eq_card hsub
    rw [card_pair hAB] at hsum
    omega
  have htarget_eq : ((A ∆ B).powerset.filter (fun S ↦ #S ≤ t + 1)) =
      (Finset.range (t + 2)).biUnion fun j ↦ (A ∆ B).powersetCard j := by
    ext S
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hS, hSc⟩
      exact ⟨#S, by omega, hS, rfl⟩
    · rintro ⟨j, hj, hS, rfl⟩
      exact ⟨hS, by omega⟩
  have hpow_disj : (Finset.range (t + 2) : Set ℕ).PairwiseDisjoint
      fun j ↦ (A ∆ B).powersetCard j := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    rw [mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)
  have htarget_card : #((A ∆ B).powerset.filter (fun S ↦ #S ≤ t + 1)) =
      ∑ j ∈ Finset.range (t + 2), (2 * (k - t)).choose j := by
    rw [htarget_eq, card_biUnion hpow_disj]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [card_powersetCard, hsymm_card]
  exact ⟨t, ht_lt, hsdiff_card ▸ htarget_card ▸ hcard_le⟩

private lemma sum_choose_eq_hammingBallVolume (m r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), m.choose j = TauCeti.hammingBallVolume 2 m r := by
  rw [TauCeti.hammingBallVolume_def]
  simp

private lemma two_pow_add_two_le_rpow {k : ℕ} (hk : 4 ≤ k) :
    (2 : ℝ) ^ k + 2 ≤ (2148 / 1000 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hnn : (0 : ℝ) ≤ (2148 / 1000 : ℝ) ^ k := by positivity
    have hstep : (2 : ℝ) ^ (k + 1) + 2 = 2 * ((2 : ℝ) ^ k + 2) - 2 := by
      rw [pow_succ]; ring
    rw [hstep, pow_succ]
    nlinarith

private lemma sum_choose_bound_of_lt {k t : ℕ} (ht_lt : t < k) (hk2t : 2 * t < k) :
    (∑ j ∈ Finset.range (t + 2), (2 * (k - t)).choose j : ℝ) ≤
      (21479 / 10000 : ℝ) ^ (k + 1) := by
  let m : ℕ := 2 * (k - t)
  have hm_pos : 1 ≤ m := by omega
  have h2t1 : 2 * (t + 1) ≤ m := by omega
  have hm_real_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hr_le : ((t + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 - 1 / (2 : ℝ) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_le_div_iff₀ hm_real_pos (by norm_num)]
    have hcastR : ((2 * (t + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2t1
    push_cast at hcastR ⊢
    linarith
  have hvol : (∑ j ∈ Finset.range (t + 2), (m.choose j : ℝ)) ≤
      (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 (((t + 1 : ℕ) : ℝ) / (m : ℝ))) := by
    have hsum_eq : ∑ j ∈ Finset.range (t + 2), m.choose j =
        TauCeti.hammingBallVolume 2 m (t + 1) := sum_choose_eq_hammingBallVolume m (t + 1)
    rw [← Nat.cast_sum, hsum_eq]
    simpa using TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase (q := 2) (n := m) (r := t + 1)
      (by decide) hm_pos hr_le
  have hx0 : 0 ≤ ((t + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
  have hx1 : ((t + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 / 2 := by linarith
  have hbase := rpow_two_qaryEntropyBase_le_cZero hx0 hx1
  have hmul_pow : (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 (((t + 1 : ℕ) : ℝ) / (m : ℝ))) ≤
      (21479 / 10000 : ℝ) ^ (k + 1) := by
    have hm_exp : (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 (((t + 1 : ℕ) : ℝ) / (m : ℝ))) =
        ((2 : ℝ) ^ Real.qaryEntropyBase 2 (((t + 1 : ℕ) : ℝ) / (m : ℝ))) ^ (m : ℝ) := by
      rw [← Real.rpow_mul (by norm_num), mul_comm]
    have hle_m := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hbase hm_real_pos.le
    have hrhs_exp : ((21479 / 10000 : ℝ) ^
          ((1 / 2 : ℝ) + ((t + 1 : ℕ) : ℝ) / (m : ℝ))) ^ (m : ℝ) =
        (21479 / 10000 : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_mul (by norm_num)]
      have hmR : (m : ℝ) = 2 * ((k : ℝ) - (t : ℝ)) := by
        have hsub : ((k - t : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) := Nat.cast_sub ht_lt.le
        simp [m, hsub]
      have hexp_eq :
          ((1 / 2 : ℝ) + ((t + 1 : ℕ) : ℝ) / (m : ℝ)) * (m : ℝ) = ((k + 1 : ℕ) : ℝ) := by
        have h1 : ((1 / 2 : ℝ) + ((t + 1 : ℕ) : ℝ) / (m : ℝ)) * (m : ℝ) =
            (m : ℝ) / 2 + ((t + 1 : ℕ) : ℝ) := by
          field_simp [hm_real_pos.ne']
        rw [h1, hmR]
        push_cast
        ring
      rw [hexp_eq, Real.rpow_natCast]
    rw [hm_exp]
    exact hle_m.trans_eq hrhs_exp
  exact hvol.trans hmul_pow

/-- Any `k`-uniform family over an arbitrary ground set in which every ordered quadruple of
distinct sets satisfies `((A ∆ B) ∩ (C ∆ D)).Nonempty` has cardinality at most `2.148 ^ k` for all
sufficiently large `k`. -/
theorem card_le_rpow_of_sized_pairwise_inter_symmDiff :
    ∃ K₀ : ℕ, ∀ {α : Type*} [DecidableEq α] {k : ℕ}, K₀ ≤ k →
      ∀ ℱ : Finset (Finset α), (ℱ : Set (Finset α)).Sized k →
        (∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ, ∀ D ∈ ℱ,
          A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
          ((A ∆ B) ∩ (C ∆ D)).Nonempty) →
        (#ℱ : ℝ) ≤ (2148 / 1000 : ℝ) ^ k := by
  let C₀ : ℝ := 21479 / 10000
  let R : ℝ := 2148 / 1000
  have hC₀_lt : C₀ < R := by norm_num [C₀, R]
  have hR_gt : 1 < R := by norm_num [R]
  have htend1 : Filter.Tendsto (fun k : ℕ ↦ (C₀ / R) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by rw [div_lt_one (by positivity)]; exact hC₀_lt)
  have htend2 : Filter.Tendsto (fun k : ℕ ↦ (1 / R) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by rw [div_lt_one (by positivity)]; exact hR_gt)
  have htend : Filter.Tendsto (fun k : ℕ ↦ C₀ * (C₀ / R) ^ k + 2 * (1 / R) ^ k)
      Filter.atTop (nhds 0) := by
    simpa using (htend1.const_mul C₀).add (htend2.const_mul 2)
  obtain ⟨K₁, hK₁⟩ :=
    Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max 4 K₁, fun {α} _ {k} hk ℱ hℱ hinter ↦ ?_⟩
  have hk4 : 4 ≤ k := (le_max_left 4 K₁).trans hk
  have hkK₁ : K₁ ≤ k := (le_max_right 4 K₁).trans hk
  by_cases hcard : #ℱ ≤ 2
  · have h2R : (2 : ℝ) ≤ R := by norm_num [R]
    have hpow : R ≤ R ^ k := le_self_pow₀ hR_gt.le (by omega)
    have hF : (#ℱ : ℝ) ≤ 2 := by exact_mod_cast hcard
    exact hF.trans (h2R.trans hpow)
  · have h3 : 3 ≤ #ℱ := by omega
    obtain ⟨t, ht_lt, hsum⟩ := card_sub_two_le_sum_choose hℱ hinter h3
    have hF_real : (#ℱ : ℝ) ≤
        (∑ j ∈ Finset.range (t + 2), (2 * (k - t)).choose j : ℝ) + 2 := by
      have hsub : ((#ℱ - 2 : ℕ) : ℝ) = (#ℱ : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ #ℱ)
      have hle :
          ((#ℱ - 2 : ℕ) : ℝ) ≤ (∑ j ∈ Finset.range (t + 2), (2 * (k - t)).choose j : ℝ) := by
        exact_mod_cast hsum
      linarith
    by_cases hk2t : k ≤ 2 * t
    · have hm_le : 2 * (k - t) ≤ k := by omega
      have hvol_le : (∑ j ∈ Finset.range (t + 2), (2 * (k - t)).choose j : ℝ) ≤ (2 : ℝ) ^ k := by
        have hnat : ∑ j ∈ Finset.range (t + 2), (2 * (k - t)).choose j ≤ 2 ^ k := by
          rw [sum_choose_eq_hammingBallVolume]
          exact (TauCeti.hammingBallVolume_le_pow (by decide : 1 ≤ 2) (2 * (k - t)) (t + 1)).trans
            (Nat.pow_le_pow_right (by norm_num) hm_le)
        exact_mod_cast hnat
      linarith [two_pow_add_two_le_rpow hk4]
    · have h2t_lt : 2 * t < k := by omega
      have hsum_le := sum_choose_bound_of_lt ht_lt h2t_lt
      have hR_pos : 0 < R ^ k := by positivity
      have hbound : C₀ ^ (k + 1) + 2 ≤ R ^ k := by
        have hmul : C₀ * (C₀ / R) ^ k + 2 * (1 / R) ^ k < 1 := hK₁ k hkK₁
        have hmulR : R ^ k * (C₀ * (C₀ / R) ^ k + 2 * (1 / R) ^ k) ≤ R ^ k * 1 :=
          mul_le_mul_of_nonneg_left hmul.le hR_pos.le
        have hident : R ^ k * (C₀ * (C₀ / R) ^ k + 2 * (1 / R) ^ k) = C₀ ^ (k + 1) + 2 := by
          calc
            R ^ k * (C₀ * (C₀ / R) ^ k + 2 * (1 / R) ^ k)
                = C₀ * (R * (C₀ / R)) ^ k + 2 * (R * (1 / R)) ^ k := by
              rw [mul_add, ← mul_assoc, mul_comm (R ^ k) C₀, mul_assoc, ← mul_pow,
                mul_comm (R ^ k) (2 * (1 / R) ^ k), mul_assoc, mul_comm ((1 / R) ^ k), ← mul_pow]
            _ = C₀ ^ (k + 1) + 2 := by
              have hR0 : R ≠ 0 := by norm_num [R]
              rw [mul_div_cancel₀ _ hR0, mul_one_div_cancel hR0, one_pow, mul_one, ← pow_succ']
        rw [hident, mul_one] at hmulR
        exact hmulR
      dsimp [C₀, R] at hbound
      linarith

/-! ### Concrete Non-Vacuity Witnesses (`Finset ℕ`) -/

/-- Concrete `2`-uniform family of four sets in `Finset ℕ` satisfying the pairwise intersecting
symmetric-difference hypothesis. -/
theorem exists_sized_two_card_four_pairwise_inter_symmDiff :
    ∃ ℱ : Finset (Finset ℕ), (ℱ : Set (Finset ℕ)).Sized 2 ∧ #ℱ = 4 ∧
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ, ∀ D ∈ ℱ,
        A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
        ((A ∆ B) ∩ (C ∆ D)).Nonempty := by
  let ℱ : Finset (Finset ℕ) := {{0, 1}, {0, 2}, {1, 2}, {0, 3}}
  refine ⟨ℱ, fun A hA ↦ (by decide : ∀ S ∈ ℱ, #S = 2) A hA, by decide, by decide⟩

/-- For every `k ≥ 2`, there exists a `k`-uniform family of four sets in `Finset ℕ` satisfying the
pairwise intersecting symmetric-difference hypothesis. -/
theorem exists_sized_card_four_pairwise_inter_symmDiff {k : ℕ} (hk : 2 ≤ k) :
    ∃ ℱ : Finset (Finset ℕ), (ℱ : Set (Finset ℕ)).Sized k ∧ #ℱ = 4 ∧
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ, ∀ D ∈ ℱ,
        A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
        ((A ∆ B) ∩ (C ∆ D)).Nonempty := by
  let ℱ₀ : Finset (Finset ℕ) := {{0, 1}, {0, 2}, {1, 2}, {0, 3}}
  let E : Finset ℕ := Finset.Ico 4 (k + 2)
  let pad : Finset ℕ → Finset ℕ := fun S ↦ S ∪ E
  have hsub4 : ∀ S ∈ ℱ₀, ∀ x ∈ S, x < 4 := by decide
  have hsz₀ : (ℱ₀ : Set (Finset ℕ)).Sized 2 := fun S hS ↦ (by decide : ∀ A ∈ ℱ₀, #A = 2) S hS
  have hcard₀ : #ℱ₀ = 4 := by decide
  have hinter₀ : ∀ A ∈ ℱ₀, ∀ B ∈ ℱ₀, ∀ C ∈ ℱ₀, ∀ D ∈ ℱ₀,
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → ((A ∆ B) ∩ (C ∆ D)).Nonempty := by
    decide
  have hdisj : ∀ S ∈ ℱ₀, Disjoint S E := fun S hS ↦
    Finset.disjoint_left.mpr fun x hxS hxE ↦ by
      have hx4 := hsub4 S hS x hxS
      rw [mem_Ico] at hxE
      omega
  have hsymm_eq : ∀ S₁ ∈ ℱ₀, ∀ S₂ ∈ ℱ₀, pad S₁ ∆ pad S₂ = S₁ ∆ S₂ := by
    intro S₁ hS₁ S₂ hS₂
    have hd₁ := Finset.disjoint_left.mp (hdisj S₁ hS₁)
    have hd₂ := Finset.disjoint_left.mp (hdisj S₂ hS₂)
    ext x
    simp only [pad, mem_symmDiff, mem_union]
    by_cases hxE : x ∈ E
    · have hx₁ : x ∉ S₁ := fun h ↦ hd₁ h hxE
      have hx₂ : x ∉ S₂ := fun h ↦ hd₂ h hxE
      simp [hxE, hx₁, hx₂]
    · simp [hxE]
  have hinj : Set.InjOn pad ℱ₀ := fun S₁ hS₁ S₂ hS₂ heq ↦ by
    have h0 : S₁ ∆ S₂ = ∅ := by rw [← hsymm_eq S₁ hS₁ S₂ hS₂, heq, symmDiff_self]; rfl
    exact symmDiff_eq_bot.mp h0
  refine ⟨ℱ₀.image pad, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    change #(S ∪ E) = k
    rw [card_union_of_disjoint (hdisj S hS), hsz₀ hS]
    simp [E]; omega
  · rw [card_image_of_injOn hinj, hcard₀]
  · intro A hA B hB C hC D hD hAB hAC hAD hBC hBD hCD
    obtain ⟨S₁, hS₁, rfl⟩ := mem_image.mp hA
    obtain ⟨S₂, hS₂, rfl⟩ := mem_image.mp hB
    obtain ⟨S₃, hS₃, rfl⟩ := mem_image.mp hC
    obtain ⟨S₄, hS₄, rfl⟩ := mem_image.mp hD
    rw [hsymm_eq S₁ hS₁ S₂ hS₂, hsymm_eq S₃ hS₃ S₄ hS₄]
    exact hinter₀ S₁ hS₁ S₂ hS₂ S₃ hS₃ S₄ hS₄
      (fun h ↦ hAB (congrArg pad h)) (fun h ↦ hAC (congrArg pad h))
      (fun h ↦ hAD (congrArg pad h)) (fun h ↦ hBC (congrArg pad h))
      (fun h ↦ hBD (congrArg pad h)) (fun h ↦ hCD (congrArg pad h))

end Papers.arxiv_2010_05992
end
