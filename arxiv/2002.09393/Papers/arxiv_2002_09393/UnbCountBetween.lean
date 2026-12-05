module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Edon Kelmendi, Rafał
   Stefański, Georg Zetzsche, "Extensions of $\omega$-Regular Languages", arXiv:2002.09393,
   https://arxiv.org/abs/2002.09393. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09393.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Semantic Dichotomy for Unbounded Counts Between Separators

Establishes the semantic equivalence `hasUnbCountBetween_iff_phi0_or_psi0`: for an infinite
separator set `B ⊆ ℕ` and any set `A ⊆ ℕ`, the open intervals `(x, y)` between consecutive
elements of `B` contain unboundedly many elements of `A` (`HasUnbCountBetween A B`) if and only
if either:

1. `Phi0Sem A B`: there is a `B`-disjoint set `Z` with unbounded contiguous blocks (`HasUnbBlocks`)
   whose gaps outside `A` have bounded length; or
2. `Psi0Sem A B`: there is a `B`-separated family `C` of `A`-separated blocks whose first blocks
   are bounded, last blocks are unbounded, and block-successor maps preserve `HasUnbBlocks` on all
   valid selectors.

This semantic dichotomy is the combinatorial core behind expressing `langU'` and `MSO+U` inside
`MSO+langU` (`arXiv:2002.09393`, Examples 1.2 & 1.5; Corollary 4.3).

## Main definitions

* `HasUnbBlocks`: unbounded contiguous blocks in `ℕ`.
* `ConsecIn`, `HasUnbCountBetween`: consecutive elements of `B` and unbounded `A`-counts in gaps.
* `SameGap`, `SameBlock`, `NextBlock`, `IsFirstBlock`, `IsLastBlock`, `IsValidBlockSelector`:
  block-structure predicates for `B`-separated sets.
* `Phi0Sem`, `Psi0Sem`: the two branches of the semantic dichotomy.

## Main results

* `not_hasUnbBlocks_iff`: uniform length-bound characterization of `¬ HasUnbBlocks`.
* `hasUnbCountBetween_iff_Ico`: `Ico`/`Ioo` equivalence for `HasUnbCountBetween`.
* `hasUnbCountBetween_iff_phi0_or_psi0`: main dichotomy theorem.
-/

public section

namespace Papers.arxiv_2002_09393

/-! ### Unbounded contiguous blocks -/

/-- A subset `S ⊆ ℕ` has unbounded contiguous blocks. -/
def HasUnbBlocks (S : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ j < n, k + j ∈ S

/-- Semantic unfolding of `HasUnbBlocks`. -/
theorem hasUnbBlocks_iff (S : Set ℕ) :
    HasUnbBlocks S ↔ ∀ n : ℕ, ∃ k : ℕ, ∀ j < n, k + j ∈ S := by rfl

/-- Monotonicity of `HasUnbBlocks`. -/
theorem HasUnbBlocks.mono {S T : Set ℕ} (hS : HasUnbBlocks S) (hST : S ⊆ T) :
    HasUnbBlocks T := fun n ↦ by
  obtain ⟨k, hk⟩ := hS n
  exact ⟨k, fun j hj ↦ hST (hk j hj)⟩

/-- Characterization of `¬ HasUnbBlocks S` by a uniform length bound on contiguous blocks. -/
theorem not_hasUnbBlocks_iff (S : Set ℕ) :
    ¬ HasUnbBlocks S ↔ ∃ D : ℕ, ∀ k n : ℕ, (∀ j < n, k + j ∈ S) → n ≤ D := by
  constructor
  · intro h
    rw [hasUnbBlocks_iff] at h
    push Not at h
    obtain ⟨D, hD⟩ := h
    refine ⟨D, fun k n hkn ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨j, hjD, hjnot⟩ := hD k
    exact hjnot (hkn j (lt_trans hjD hgt))
  · rintro ⟨D, hD⟩ h
    obtain ⟨k, hk⟩ := h (D + 1)
    have := hD k (D + 1) hk
    omega

/-! ### Consecutive elements and unbounded counts in gaps -/

/-- `x` and `y` are consecutive elements of `B`. -/
def ConsecIn (B : Set ℕ) (x y : ℕ) : Prop :=
  x ∈ B ∧ y ∈ B ∧ x < y ∧ ∀ z, x < z → z < y → z ∉ B

/-- Semantic unfolding of `ConsecIn`. -/
theorem consecIn_iff (B : Set ℕ) (x y : ℕ) :
    ConsecIn B x y ↔ x ∈ B ∧ y ∈ B ∧ x < y ∧ ∀ z, x < z → z < y → z ∉ B := by rfl

/-- `B` is infinite and `A` has unboundedly many elements in open intervals `(x, y)` between
consecutive elements of `B`. -/
def HasUnbCountBetween (A B : Set ℕ) : Prop :=
  B.Infinite ∧ ∀ n : ℕ, ∃ x y, ConsecIn B x y ∧
    n ≤ ((Finset.Ioo x y).filter (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))).card

/-- Semantic unfolding of `HasUnbCountBetween`. -/
theorem hasUnbCountBetween_iff (A B : Set ℕ) :
    HasUnbCountBetween A B ↔ B.Infinite ∧ ∀ n : ℕ, ∃ x y, ConsecIn B x y ∧
      n ≤ ((Finset.Ioo x y).filter (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))).card := by
  rfl

/-- Equivalent `Ico` form of `HasUnbCountBetween`. -/
theorem hasUnbCountBetween_iff_Ico (A B : Set ℕ) :
    HasUnbCountBetween A B ↔ B.Infinite ∧ ∀ n : ℕ, ∃ x y, ConsecIn B x y ∧
      n ≤ ((Finset.Ico x y).filter (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))).card := by
  classical
  refine and_congr_right fun _ ↦ ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨x, y, hxy, hcard⟩ := h n
    refine ⟨x, y, hxy, le_trans hcard (Finset.card_le_card fun z hz ↦ ?_)⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico] at hz ⊢
    exact ⟨⟨le_of_lt hz.1.1, hz.1.2⟩, hz.2⟩
  · obtain ⟨x, y, hxy, hcard⟩ := h (n + 1)
    refine ⟨x, y, hxy, ?_⟩
    have hsub : (Finset.Ico x y).filter (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _)) ⊆
        insert x ((Finset.Ioo x y).filter
          (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo] at hz ⊢
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr ⟨⟨lt_of_le_of_ne hz.1.1 (Ne.symm hzx), hz.1.2⟩, hz.2⟩
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    omega

/-- In an infinite set `B`, every `c ∉ B` above some element of `B` lies in a unique consecutive
open interval `(x, y)` of `B`. -/
theorem exists_consecIn_of_notMem {B : Set ℕ} (hB : B.Infinite) {c : ℕ}
    (hc : c ∉ B) (hbelow : ∃ b ∈ B, b < c) :
    ∃ x y, ConsecIn B x y ∧ x < c ∧ c < y := by
  classical
  let sLeft : Finset ℕ := (Finset.range c).filter (· ∈ B)
  have hsLeft : sLeft.Nonempty := by
    obtain ⟨b, hbB, hbc⟩ := hbelow
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_range.2 hbc, hbB⟩⟩
  let x := sLeft.max' hsLeft
  have hxmem := Finset.max'_mem sLeft hsLeft
  have hxB : x ∈ B := (Finset.mem_filter.1 hxmem).2
  have hxc : x < c := Finset.mem_range.1 (Finset.mem_filter.1 hxmem).1
  have habove : ∃ b : ℕ, b ∈ B ∧ c < b := by
    obtain ⟨b, hbB, hbc⟩ := hB.exists_gt c
    exact ⟨b, hbB, hbc⟩
  let y := Nat.find habove
  have hySpec : y ∈ B ∧ c < y := Nat.find_spec habove
  refine ⟨x, y, ⟨hxB, hySpec.1, lt_trans hxc hySpec.2, fun z hxz hzy hzB ↦ ?_⟩, hxc, hySpec.2⟩
  rcases lt_trichotomy z c with hzc | rfl | hcz
  · have hzmem : z ∈ sLeft := Finset.mem_filter.2 ⟨Finset.mem_range.2 hzc, hzB⟩
    have hle := Finset.le_max' sLeft z hzmem
    omega
  · exact hc hzB
  · exact Nat.find_min habove hzy ⟨hzB, hcz⟩

/-- Uniqueness of the consecutive `B`-interval containing `c`. -/
theorem consecIn_unique {B : Set ℕ} {x₁ y₁ x₂ y₂ c : ℕ}
    (h₁ : ConsecIn B x₁ y₁) (h₂ : ConsecIn B x₂ y₂)
    (hc₁ : x₁ < c ∧ c < y₁) (hc₂ : x₂ < c ∧ c < y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h₁.2.2.2 x₂ hlt (lt_trans hc₂.1 hc₁.2) h₂.1
    · exact h₂.2.2.2 x₁ hgt (lt_trans hc₁.1 hc₂.2) h₁.1
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h₂.2.2.2 y₁ (lt_trans hc₂.1 hc₁.2) hlt h₁.2.1
    · exact h₁.2.2.2 y₂ (lt_trans hc₁.1 hc₂.2) hgt h₂.2.1

private theorem interval_subset_consecIn {B : Set ℕ} (hB : B.Infinite) {k n : ℕ}
    (hn : 0 < n) (hdisj : ∀ j < n, k + j ∉ B) (hbelow : ∃ b ∈ B, b < k) :
    ∃ x y, ConsecIn B x y ∧ ∀ j < n, x < k + j ∧ k + j < y := by
  obtain ⟨x, y, hxy, hxk, hky⟩ :=
    exists_consecIn_of_notMem hB (by simpa using hdisj 0 hn) hbelow
  refine ⟨x, y, hxy, fun j hj ↦ ⟨by omega, ?_⟩⟩
  by_contra hge
  push Not at hge
  have hy_lt : y - k < n := by omega
  have hy_eq : k + (y - k) = y := by omega
  exact hdisj (y - k) hy_lt (by rw [hy_eq]; exact hxy.2.1)

/-! ### Block-structure predicates and the dichotomy `Phi0Sem ∨ Psi0Sem` -/

/-- No element of `B` lies strictly between `u` and `v`. -/
def SameGap (B : Set ℕ) (u v : ℕ) : Prop :=
  ∀ b ∈ B, ¬ (u < b ∧ b < v)

/-- `u` and `v` lie in the same contiguous block of `C` (symmetric form). -/
def SameBlock (C : Set ℕ) (u v : ℕ) : Prop :=
  u ∈ C ∧ v ∈ C ∧ ∀ z, min u v ≤ z → z ≤ max u v → z ∈ C

/-- `u` lies in a maximal block of `C` immediately preceding the maximal block of `v` inside the
same gap of `B`. -/
def NextBlock (C B : Set ℕ) (u v : ℕ) : Prop :=
  u ∈ C ∧ v ∈ C ∧ u < v ∧ SameGap B u v ∧ ¬ SameBlock C u v ∧
    ∀ w ∈ C, u < w → w < v → SameBlock C u w ∨ SameBlock C w v

/-- `x` belongs to the first maximal block of `C` inside its gap of `B`. -/
def IsFirstBlock (C B : Set ℕ) (x : ℕ) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, y < x → SameGap B y x → SameBlock C y x

/-- `x` belongs to the last maximal block of `C` inside its gap of `B`. -/
def IsLastBlock (C B : Set ℕ) (x : ℕ) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, x < y → SameGap B x y → SameBlock C x y

/-- `S` selects at most one non-last maximal block of `C` from each gap of `B`. -/
def IsValidBlockSelector (C B S : Set ℕ) : Prop :=
  (∀ x ∈ S, x ∈ C) ∧
  (∀ x y, x ∈ C → y ∈ C → x < y → (∀ z, x ≤ z → z ≤ y → z ∈ C) → (x ∈ S ↔ y ∈ S)) ∧
  (∀ x ∈ S, ¬ IsLastBlock C B x) ∧
  (∀ x ∈ S, ∀ y ∈ S, x < y → SameGap B x y → SameBlock C x y)

/-- Case 1 of the dichotomy: unbounded `B`-disjoint blocks with bounded gaps outside `A`. -/
def Phi0Sem (A B : Set ℕ) : Prop :=
  ∃ Z : Set ℕ, (∀ z ∈ Z, z ∉ B) ∧ HasUnbBlocks Z ∧ ¬ HasUnbBlocks (Z \ A)

/-- Case 2 of the dichotomy: a `B`-separated family `C` of `A`-separated blocks whose first blocks
are bounded, last blocks are unbounded, and adjacent blocks preserve `HasUnbBlocks` under all
valid block selectors. -/
def Psi0Sem (A B : Set ℕ) : Prop :=
  ∃ C : Set ℕ,
    (∀ c ∈ C, c ∉ B) ∧
    (∀ c ∈ C, ∃ b ∈ B, b < c) ∧
    (∀ x ∈ C, ∀ y ∈ C, x < y → SameGap B x y → ¬ SameBlock C x y → ∃ a ∈ A, x < a ∧ a < y) ∧
    ¬ HasUnbBlocks {x | IsFirstBlock C B x} ∧
    HasUnbBlocks {x | IsLastBlock C B x} ∧
    ∀ S : Set ℕ, IsValidBlockSelector C B S →
      (HasUnbBlocks S ↔ HasUnbBlocks {x | ∃ y ∈ S, NextBlock C B y x})

/-- Semantic unfolding of `SameGap`. -/
theorem sameGap_iff (B : Set ℕ) (u v : ℕ) :
    SameGap B u v ↔ ∀ b ∈ B, ¬ (u < b ∧ b < v) := by rfl
/-- Semantic unfolding of `SameBlock`. -/
theorem sameBlock_iff (C : Set ℕ) (u v : ℕ) :
    SameBlock C u v ↔ u ∈ C ∧ v ∈ C ∧ ∀ z, min u v ≤ z → z ≤ max u v → z ∈ C := by rfl
/-- Semantic unfolding of `NextBlock`. -/
theorem nextBlock_iff (C B : Set ℕ) (u v : ℕ) :
    NextBlock C B u v ↔ u ∈ C ∧ v ∈ C ∧ u < v ∧ SameGap B u v ∧ ¬ SameBlock C u v ∧
      ∀ w ∈ C, u < w → w < v → SameBlock C u w ∨ SameBlock C w v := by rfl
/-- Semantic unfolding of `IsFirstBlock`. -/
theorem isFirstBlock_iff (C B : Set ℕ) (x : ℕ) :
    IsFirstBlock C B x ↔ x ∈ C ∧ ∀ y ∈ C, y < x → SameGap B y x → SameBlock C y x := by rfl
/-- Semantic unfolding of `IsLastBlock`. -/
theorem isLastBlock_iff (C B : Set ℕ) (x : ℕ) :
    IsLastBlock C B x ↔ x ∈ C ∧ ∀ y ∈ C, x < y → SameGap B x y → SameBlock C x y := by rfl
/-- Semantic unfolding of `IsValidBlockSelector`. -/
theorem isValidBlockSelector_iff (C B S : Set ℕ) :
    IsValidBlockSelector C B S ↔
      (∀ x ∈ S, x ∈ C) ∧
      (∀ x y, x ∈ C → y ∈ C → x < y → (∀ z, x ≤ z → z ≤ y → z ∈ C) → (x ∈ S ↔ y ∈ S)) ∧
      (∀ x ∈ S, ¬ IsLastBlock C B x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → SameGap B x y → SameBlock C x y) := by rfl
/-- Semantic unfolding of `Phi0Sem`. -/
theorem phi0Sem_iff (A B : Set ℕ) :
    Phi0Sem A B ↔ ∃ Z : Set ℕ, (∀ z ∈ Z, z ∉ B) ∧ HasUnbBlocks Z ∧ ¬ HasUnbBlocks (Z \ A) := by rfl
/-- Semantic unfolding of `Psi0Sem`. -/
theorem psi0Sem_iff (A B : Set ℕ) :
    Psi0Sem A B ↔ ∃ C : Set ℕ,
      (∀ c ∈ C, c ∉ B) ∧ (∀ c ∈ C, ∃ b ∈ B, b < c) ∧
      (∀ x ∈ C, ∀ y ∈ C, x < y → SameGap B x y → ¬ SameBlock C x y → ∃ a ∈ A, x < a ∧ a < y) ∧
      ¬ HasUnbBlocks {x | IsFirstBlock C B x} ∧ HasUnbBlocks {x | IsLastBlock C B x} ∧
      ∀ S : Set ℕ, IsValidBlockSelector C B S →
        (HasUnbBlocks S ↔ HasUnbBlocks {x | ∃ y ∈ S, NextBlock C B y x}) := by rfl

/-! ### Soundness direction (`Phi0Sem ∨ Psi0Sem → HasUnbCountBetween`) -/

private theorem block_len_le_of_card_le :
    ∀ (M D k n : ℕ) (S : Finset ℕ),
      S ⊆ Finset.Ico k (k + n) → S.card ≤ M →
      (∀ k' m : ℕ, k ≤ k' → k' + m ≤ k + n → (∀ j < m, k' + j ∉ S) → m ≤ D) →
      n ≤ M + (M + 1) * D
  | 0, D, k, n, S, _, hcard, hgap => by
    have hS : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    have hle := hgap k n le_rfl le_rfl (fun j _ ↦ by simp [hS])
    omega
  | M + 1, D, k, n, S, hsub, hcard, hgap => by
    by_cases hne : S.Nonempty
    · let a := S.min' hne
      have haS : a ∈ S := Finset.min'_mem S hne
      have haIco : k ≤ a ∧ a < k + n := Finset.mem_Ico.1 (hsub haS)
      have hleft : a - k ≤ D := by
        apply hgap k (a - k) le_rfl (by omega)
        intro j hj hmem
        have hle := Finset.min'_le S (k + j) hmem
        omega
      let S' := S.erase a
      have hS'sub : S' ⊆ Finset.Ico (a + 1) ((a + 1) + (k + n - (a + 1))) := by
        intro z hz
        have hza : z ≠ a := (Finset.mem_erase.1 hz).1
        have hzS : z ∈ S := (Finset.mem_erase.1 hz).2
        have hmin : a ≤ z := Finset.min'_le S z hzS
        have hzIco := Finset.mem_Ico.1 (hsub hzS)
        exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      have hS'card_eq : S'.card = S.card - 1 := Finset.card_erase_of_mem haS
      have hS'card : S'.card ≤ M := by omega
      have hright := block_len_le_of_card_le M D (a + 1) (k + n - (a + 1)) S' hS'sub hS'card
        (fun k' m hk' hkm hdisj ↦ hgap k' m (by omega) (by omega) (fun j hj hm ↦ by
          have hne_a : k' + j ≠ a := by omega
          exact hdisj j hj (Finset.mem_erase.2 ⟨hne_a, hm⟩)))
      have hsum : n = (a - k) + 1 + (k + n - (a + 1)) := by omega
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hle := hgap k n le_rfl le_rfl (fun j _ ↦ by simp [hne])
      nlinarith

private theorem not_phi0Sem_of_bounded {A B : Set ℕ} (hB : B.Infinite) {M : ℕ}
    (hM : ∀ x y, ConsecIn B x y →
      ((Finset.Ioo x y).filter
        (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))).card ≤ M) :
    ¬ Phi0Sem A B := by
  classical
  rintro ⟨Z, hZB, hZU, hZAnU⟩
  rw [not_hasUnbBlocks_iff] at hZAnU
  obtain ⟨D, hD⟩ := hZAnU
  obtain ⟨b₀, hb₀⟩ := hB.nonempty
  obtain ⟨k, hk⟩ := hZU (max (b₀ + 1) (M + (M + 1) * D + 1))
  set N := max (b₀ + 1) (M + (M + 1) * D + 1)
  have hNpos : 0 < N := by omega
  by_cases hkb : k ≤ b₀
  · have hstep : k + (b₀ - k) = b₀ := by omega
    have hlt : b₀ - k < N := by omega
    exact hZB b₀ (by rw [← hstep]; exact hk (b₀ - k) hlt) hb₀
  · push Not at hkb
    obtain ⟨x, y, hxy, hsub⟩ :=
      interval_subset_consecIn hB hNpos (fun j hj ↦ hZB _ (hk j hj)) ⟨b₀, hb₀, hkb⟩
    let S := (Finset.Ico k (k + N)).filter (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))
    have hSsub : S ⊆ Finset.Ico k (k + N) := Finset.filter_subset _ _
    have hScard : S.card ≤ M := by
      refine le_trans (Finset.card_le_card fun z hz ↦ ?_) (hM x y hxy)
      simp only [S, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioo] at hz ⊢
      have hj : z - k < N := by omega
      have hzk : k + (z - k) = z := by omega
      have hbd := hsub (z - k) hj
      rw [hzk] at hbd
      exact ⟨hbd, hz.2⟩
    have hgap : ∀ k' m : ℕ, k ≤ k' → k' + m ≤ k + N → (∀ j < m, k' + j ∉ S) → m ≤ D := by
      intro k' m hk' hkm hdisj
      apply hD k' m
      intro j hj
      have hjN : (k' - k) + j < N := by omega
      have heq : k + ((k' - k) + j) = k' + j := by omega
      refine ⟨by rw [← heq]; exact hk _ hjN, fun hA ↦ hdisj j hj ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_Ico, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, hA⟩
    have hle := block_len_le_of_card_le M D k N S hSsub hScard hgap
    omega

private theorem card_starts_le_of_sep {A : Set ℕ} {x y : ℕ}
    (S : Finset ℕ) (hS : ∀ u ∈ S, x < u ∧ u < y)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u < v → ∃ a ∈ A, u < a ∧ a < v) :
    S.card ≤
      ((Finset.Ioo x y).filter
        (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))).card + 1 := by
  classical
  have hgen : ∀ (k y' : ℕ) (T : Finset ℕ), T.card = k →
      (∀ u ∈ T, x < u ∧ u < y') →
      (∀ u ∈ T, ∀ v ∈ T, u < v → ∃ a ∈ A, u < a ∧ a < v) →
      k ≤ ((Finset.Ioo x y').filter
        (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))).card + 1 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; omega
    | succ k ih =>
      intro y' T hcard hT hTsep
      cases k with
      | zero => omega
      | succ k' =>
        have hne : T.Nonempty := Finset.card_pos.1 (by omega)
        let m := T.max' hne
        have hmT : m ∈ T := Finset.max'_mem T hne
        let T' := T.erase m
        have hT'card_eq : T'.card = T.card - 1 := Finset.card_erase_of_mem hmT
        have hT'card : T'.card = k' + 1 := by omega
        have hT'ne : T'.Nonempty := Finset.card_pos.1 (by omega)
        let m' := T'.max' hT'ne
        have hm'T' : m' ∈ T' := Finset.max'_mem T' hT'ne
        have hm'T : m' ∈ T := (Finset.mem_erase.1 hm'T').2
        have hm'lt : m' < m :=
          lt_of_le_of_ne (Finset.le_max' T m' hm'T) (Finset.mem_erase.1 hm'T').1
        obtain ⟨a, haA, hm'a, ham⟩ := hTsep m' hm'T m hmT hm'lt
        have hrec := ih (m' + 1) T' hT'card
          (fun u hu ↦ ⟨(hT u (Finset.mem_erase.1 hu).2).1,
            Nat.lt_succ_of_le (Finset.le_max' T' u hu)⟩)
          (fun u hu v hv ↦ hTsep u (Finset.mem_erase.1 hu).2 v (Finset.mem_erase.1 hv).2)
        have ha_mem : a ∈ (Finset.Ioo x y').filter
            (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _)) := by
          simp only [Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq]
          exact ⟨⟨lt_trans (hT m' hm'T).1 hm'a, lt_trans ham (hT m hmT).2⟩, haA⟩
        have hsub : (Finset.Ioo x (m' + 1)).filter
            (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _)) ⊆
            ((Finset.Ioo x y').filter
              (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))).erase a := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_erase,
            decide_eq_true_eq] at hz ⊢
          exact ⟨by omega, ⟨hz.1.1, lt_trans hz.1.2 (lt_of_le_of_lt hm'lt (hT m hmT).2)⟩, hz.2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ha_mem] at hle
        have hpos : 0 < ((Finset.Ioo x y').filter
            (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))).card :=
          Finset.card_pos.2 ⟨a, ha_mem⟩
        omega
  exact hgen S.card y S rfl hS hsep

private theorem sameBlock_symm {C : Set ℕ} {u v : ℕ} (h : SameBlock C u v) : SameBlock C v u :=
  ⟨h.2.1, h.1, fun z hz1 hz2 ↦ h.2.2 z (by rwa [min_comm]) (by rwa [max_comm])⟩

private theorem sameBlock_trans {C : Set ℕ} {u v w : ℕ}
    (h₁ : SameBlock C u v) (h₂ : SameBlock C v w) : SameBlock C u w := by
  refine ⟨h₁.1, h₂.2.1, fun z hz1 hz2 ↦ ?_⟩
  rcases min_le_iff.1 hz1 with huz | hwz <;> rcases le_max_iff.1 hz2 with hzu | hzw
  · have : z = u := by omega
    rw [this]; exact h₁.1
  · by_cases hzv : z ≤ v
    · exact h₁.2.2 z (min_le_of_left_le huz) (le_max_of_le_right hzv)
    · exact h₂.2.2 z (min_le_of_left_le (by omega)) (le_max_of_le_right hzw)
  · by_cases hzv : z ≤ v
    · exact h₂.2.2 z (min_le_of_right_le hwz) (le_max_of_le_left hzv)
    · exact h₁.2.2 z (min_le_of_right_le (by omega)) (le_max_of_le_left hzu)
  · have : z = w := by omega
    rw [this]; exact h₂.2.1

/-- Left endpoints of maximal blocks of `C` strictly inside `(x, y)`. -/
private noncomputable def blockStarts (C : Set ℕ) (x y : ℕ) : Finset ℕ :=
  (Finset.Ioo x y).filter (fun u ↦
    @decide (u ∈ C ∧ (u = 0 ∨ u - 1 ∉ C)) (Classical.propDecidable _))

private theorem mem_blockStarts_iff {C : Set ℕ} {x y u : ℕ} :
    u ∈ blockStarts C x y ↔ (x < u ∧ u < y) ∧ u ∈ C ∧ (u = 0 ∨ u - 1 ∉ C) := by
  simp only [blockStarts, Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq]

/-- The left endpoint of the maximal block of `C` containing `c` inside `(x, y)`. -/
private noncomputable def blockStartOf (C : Set ℕ) (x y c : ℕ) : ℕ :=
  let s := (blockStarts C x y).filter (· ≤ c)
  @dite _ s.Nonempty (Classical.propDecidable _) (fun h ↦ s.max' h) (fun _ ↦ 0)

private theorem blockStartOf_spec {C B : Set ℕ} (hCB : ∀ c ∈ C, c ∉ B)
    {x y c : ℕ} (hxy : ConsecIn B x y) (hcC : c ∈ C) (hxc : x < c) (hcy : c < y) :
    blockStartOf C x y c ∈ blockStarts C x y ∧
      blockStartOf C x y c ≤ c ∧
      SameBlock C (blockStartOf C x y c) c := by
  classical
  have hex : ∃ u ∈ blockStarts C x y, u ≤ c ∧ SameBlock C u c := by
    let T := (Finset.Ioo x (c + 1)).filter (fun u ↦
      @decide (u ∈ C ∧ ∀ z, u ≤ z → z ≤ c → z ∈ C) (Classical.propDecidable _))
    have hTne : T.Nonempty := ⟨c, by
      refine Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨hxc, Nat.lt_succ_self c⟩, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨hcC, fun z hz1 hz2 ↦ by
        have hzc : z = c := by omega
        rwa [hzc]⟩⟩
    set u := T.min' hTne
    have huT_mem : u ∈ T := Finset.min'_mem T hTne
    have huIoo : x < u ∧ u < c + 1 := Finset.mem_Ioo.1 (Finset.mem_filter.1 huT_mem).1
    have huProp : u ∈ C ∧ ∀ z, u ≤ z → z ≤ c → z ∈ C :=
      @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.1 huT_mem).2
    have hu_not : u = 0 ∨ u - 1 ∉ C := by
      by_cases hu0 : u = 0
      · exact Or.inl hu0
      · right
        intro hmem
        have hux : x < u - 1 := by
          by_contra hle
          push Not at hle
          have : u - 1 = x := by omega
          rw [this] at hmem
          exact hCB x hmem hxy.1
        have hmemT : u - 1 ∈ T := by
          refine Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨hux, by omega⟩, ?_⟩
          simp only [decide_eq_true_eq]
          refine ⟨hmem, fun z hz1 hz2 ↦ ?_⟩
          by_cases hzu : z = u - 1
          · rwa [hzu]
          · exact huProp.2 z (by omega) hz2
        have hmin : u ≤ u - 1 := Finset.min'_le T (u - 1) hmemT
        omega
    refine ⟨u, ?_, by omega, huProp.1, hcC, fun z hz1 hz2 ↦ huProp.2 z (by omega) (by omega)⟩
    exact mem_blockStarts_iff.2 ⟨⟨huIoo.1, by omega⟩, huProp.1, hu_not⟩
  obtain ⟨u, huS, huc, husb⟩ := hex
  set s := (blockStarts C x y).filter (· ≤ c)
  have hsne : s.Nonempty := ⟨u, Finset.mem_filter.2 ⟨huS, huc⟩⟩
  have hdef : blockStartOf C x y c = s.max' hsne := by
    unfold blockStartOf
    simp only [s, hsne, ↓reduceDIte]
  rw [hdef]
  have hmax := Finset.max'_mem s hsne
  have hmaxS : s.max' hsne ∈ blockStarts C x y := (Finset.mem_filter.1 hmax).1
  have hmaxle : s.max' hsne ≤ c := (Finset.mem_filter.1 hmax).2
  have hule : u ≤ s.max' hsne := Finset.le_max' s u (Finset.mem_filter.2 ⟨huS, huc⟩)
  refine ⟨hmaxS, hmaxle, ?_⟩
  have hmaxProp := (mem_blockStarts_iff.1 hmaxS).2
  refine ⟨hmaxProp.1, hcC, fun z hz1 hz2 ↦ husb.2.2 z (by omega) (by omega)⟩

private theorem blockStartOf_eq_iff_sameBlock {C B : Set ℕ} (hCB : ∀ c ∈ C, c ∉ B)
    {x y u v : ℕ} (hxy : ConsecIn B x y)
    (huC : u ∈ C) (hvC : v ∈ C) (hu : x < u ∧ u < y) (hv : x < v ∧ v < y) :
    blockStartOf C x y u = blockStartOf C x y v ↔ SameBlock C u v := by
  have hsu := blockStartOf_spec hCB hxy huC hu.1 hu.2
  have hsv := blockStartOf_spec hCB hxy hvC hv.1 hv.2
  constructor
  · intro heq
    rw [heq] at hsu
    exact sameBlock_trans (sameBlock_symm hsu.2.2) hsv.2.2
  · intro hsb
    have hsb' : SameBlock C (blockStartOf C x y u) (blockStartOf C x y v) :=
      sameBlock_trans (sameBlock_trans hsu.2.2 hsb) (sameBlock_symm hsv.2.2)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hprop := (mem_blockStarts_iff.1 hsv.1).2
      rcases hprop.2 with h0 | hnot
      · omega
      · exact hnot (hsb'.2.2 (blockStartOf C x y v - 1) (by omega) (by omega))
    · have hprop := (mem_blockStarts_iff.1 hsu.1).2
      rcases hprop.2 with h0 | hnot
      · omega
      · exact hnot (hsb'.2.2 (blockStartOf C x y u - 1) (by omega) (by omega))

private theorem blockStartOf_of_mem_starts {C B : Set ℕ} (hCB : ∀ c ∈ C, c ∉ B)
    {x y u : ℕ} (hxy : ConsecIn B x y) (huS : u ∈ blockStarts C x y) :
    blockStartOf C x y u = u := by
  have ⟨huIoo, huProp⟩ := mem_blockStarts_iff.1 huS
  have hsu := blockStartOf_spec hCB hxy huProp.1 huIoo.1 huIoo.2
  by_contra hne
  have hlt : blockStartOf C x y u < u := lt_of_le_of_ne hsu.2.1 hne
  rcases huProp.2 with h0 | hnot
  · omega
  · exact hnot (hsu.2.2.2.2 (u - 1) (by omega) (by omega))

private noncomputable def gapPair {C B : Set ℕ} (hB : B.Infinite)
    (hCB : ∀ c ∈ C, c ∉ B) (hCbelow : ∀ c ∈ C, ∃ b ∈ B, b < c) (c : ℕ) : ℕ × ℕ :=
  @dite _ (c ∈ C) (Classical.propDecidable _) (fun hc ↦
    let hgap := exists_consecIn_of_notMem hB (hCB c hc) (hCbelow c hc)
    (Classical.choose hgap, Classical.choose (Classical.choose_spec hgap))) (fun _ ↦ (0, 0))

private theorem gapPair_eq {C B : Set ℕ} (hB : B.Infinite)
    (hCB : ∀ c ∈ C, c ∉ B) (hCbelow : ∀ c ∈ C, ∃ b ∈ B, b < c)
    {x y c : ℕ} (hxy : ConsecIn B x y) (hc : c ∈ C) (hxc : x < c) (hcy : c < y) :
    gapPair hB hCB hCbelow c = (x, y) := by
  unfold gapPair
  simp only [hc, ↓reduceDIte]
  have hgap := exists_consecIn_of_notMem hB (hCB c hc) (hCbelow c hc)
  have hspec := Classical.choose_spec (Classical.choose_spec hgap)
  have huniq := consecIn_unique hspec.1 hxy hspec.2 ⟨hxc, hcy⟩
  exact Prod.ext huniq.1 huniq.2

private theorem not_psi0Sem_of_bounded {A B : Set ℕ} (hB : B.Infinite) {M : ℕ}
    (hM : ∀ x y, ConsecIn B x y →
      ((Finset.Ioo x y).filter
        (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))).card ≤ M) :
    ¬ Psi0Sem A B := by
  classical
  rintro ⟨C, hCB, hCbelow, hCsep, hFirst, hLast, hStep⟩
  let rank : ℕ → ℕ := fun c ↦
    let p := gapPair hB hCB hCbelow c
    ((blockStarts C p.1 p.2).filter (· < blockStartOf C p.1 p.2 c)).card
  have hrank_eq : ∀ {x y c : ℕ}, ConsecIn B x y → c ∈ C → x < c → c < y →
      rank c = ((blockStarts C x y).filter (· < blockStartOf C x y c)).card := by
    intro x y c hxy hc hxc hcy
    change ((blockStarts C (gapPair hB hCB hCbelow c).1 (gapPair hB hCB hCbelow c).2).filter
      (· < blockStartOf C (gapPair hB hCB hCbelow c).1 (gapPair hB hCB hCbelow c).2 c)).card = _
    rw [gapPair_eq hB hCB hCbelow hxy hc hxc hcy]
  have hrank_le : ∀ {c : ℕ}, c ∈ C → rank c ≤ M := by
    intro c hc
    obtain ⟨x, y, hxy, hxc, hcy⟩ := exists_consecIn_of_notMem hB (hCB c hc) (hCbelow c hc)
    rw [hrank_eq hxy hc hxc hcy]
    have hstarts_le : (blockStarts C x y).card ≤ M + 1 := by
      refine le_trans (card_starts_le_of_sep (blockStarts C x y) ?_ ?_)
        (Nat.add_le_add_right (hM x y hxy) 1)
      · intro u hu
        exact Finset.mem_Ioo.1 (Finset.mem_filter.1 hu).1
      · intro u hu v hv huv
        have ⟨huIoo, huProp⟩ := mem_blockStarts_iff.1 hu
        have ⟨hvIoo, hvProp⟩ := mem_blockStarts_iff.1 hv
        refine hCsep u huProp.1 v hvProp.1 huv ?_ ?_
        · intro b hbB ⟨hub, hbv⟩
          exact hxy.2.2.2 b (lt_trans huIoo.1 hub) (lt_trans hbv hvIoo.2) hbB
        · intro hsb
          rcases hvProp.2 with h0 | hnot
          · omega
          · exact hnot (hsb.2.2 (v - 1) (by omega) (by omega))
    have hbs := blockStartOf_spec hCB hxy hc hxc hcy
    have hsub : (blockStarts C x y).filter (· < blockStartOf C x y c) ⊆
        (blockStarts C x y).erase (blockStartOf C x y c) := by
      intro u hu
      exact Finset.mem_erase.2 ⟨ne_of_lt (Finset.mem_filter.1 hu).2, (Finset.mem_filter.1 hu).1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hbs.1] at hle
    omega
  have hrank_sameBlock : ∀ {u v : ℕ}, SameBlock C u v → rank u = rank v := by
    intro u v hsb
    obtain ⟨x, y, hxy, hxu, huy⟩ := exists_consecIn_of_notMem hB (hCB u hsb.1) (hCbelow u hsb.1)
    have hvy : x < v ∧ v < y := by
      constructor
      · by_contra hle; push Not at hle
        exact hCB x (hsb.2.2 x (by omega) (by omega)) hxy.1
      · by_contra hge; push Not at hge
        exact hCB y (hsb.2.2 y (by omega) (by omega)) hxy.2.1
    rw [hrank_eq hxy hsb.1 hxu huy, hrank_eq hxy hsb.2.1 hvy.1 hvy.2,
      (blockStartOf_eq_iff_sameBlock hCB hxy hsb.1 hsb.2.1 ⟨hxu, huy⟩ hvy).2 hsb]
  have hlevel0 : {c | c ∈ C ∧ rank c = 0} = {c | IsFirstBlock C B c} := by
    ext c
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hc, hr0⟩
      obtain ⟨x, y, hxy, hxc, hcy⟩ := exists_consecIn_of_notMem hB (hCB c hc) (hCbelow c hc)
      rw [hrank_eq hxy hc hxc hcy, Finset.card_eq_zero] at hr0
      refine ⟨hc, fun u hu huc hgap ↦ ?_⟩
      have hux : x < u := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hCB u hu hxy.1
        · exact hgap x hxy.1 ⟨hlt, hxc⟩
      have hsu := blockStartOf_spec hCB hxy hu hux (lt_trans huc hcy)
      have hsc := blockStartOf_spec hCB hxy hc hxc hcy
      have hnotlt : ¬ blockStartOf C x y u < blockStartOf C x y c := by
        intro hlt
        have hmem : blockStartOf C x y u ∈
            (blockStarts C x y).filter (· < blockStartOf C x y c) :=
          Finset.mem_filter.2 ⟨hsu.1, hlt⟩
        rw [hr0] at hmem
        exact Finset.notMem_empty _ hmem
      have hnotgt : ¬ blockStartOf C x y c < blockStartOf C x y u := by
        intro hgt
        have hprop := (mem_blockStarts_iff.1 hsu.1).2
        rcases hprop.2 with h0 | hnot
        · omega
        · exact hnot (hsc.2.2.2.2 (blockStartOf C x y u - 1) (by omega)
            (by have := hsu.2.1; omega))
      exact (blockStartOf_eq_iff_sameBlock hCB hxy hu hc ⟨hux, lt_trans huc hcy⟩ ⟨hxc, hcy⟩).1
        (by omega)
    · rintro ⟨hc, hfirst⟩
      obtain ⟨x, y, hxy, hxc, hcy⟩ := exists_consecIn_of_notMem hB (hCB c hc) (hCbelow c hc)
      refine ⟨hc, ?_⟩
      rw [hrank_eq hxy hc hxc hcy, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hlt
      have ⟨huIoo, huProp⟩ := mem_blockStarts_iff.1 hu
      have hsc := blockStartOf_spec hCB hxy hc hxc hcy
      have huc : u < c := lt_of_lt_of_le hlt hsc.2.1
      have hsb := hfirst u huProp.1 huc (fun b hbB ⟨hub, hbc⟩ ↦
        hxy.2.2.2 b (lt_trans huIoo.1 hub) (lt_trans hbc hcy) hbB)
      have heq := (blockStartOf_eq_iff_sameBlock hCB hxy huProp.1 hc huIoo ⟨hxc, hcy⟩).2 hsb
      have hu_eq := blockStartOf_of_mem_starts hCB hxy hu
      omega
  have hnext_level : ∀ t : ℕ,
      {c | ∃ y ∈ {u | u ∈ C ∧ rank u = t ∧ ¬ IsLastBlock C B u}, NextBlock C B y c} =
      {c | c ∈ C ∧ rank c = t + 1} := by
    intro t
    ext c
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hyC, hyr, _⟩, hnb⟩
      have hcC : c ∈ C := hnb.2.1
      obtain ⟨x, z, hxz, hxc, hcz⟩ := exists_consecIn_of_notMem hB (hCB c hcC) (hCbelow c hcC)
      have hyxz : x < y ∧ y < z := by
        refine ⟨?_, lt_trans hnb.2.2.1 hcz⟩
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hCB y hyC hxz.1
        · exact hnb.2.2.2.1 x hxz.1 ⟨hlt, hxc⟩
      have hsy := blockStartOf_spec hCB hxz hyC hyxz.1 hyxz.2
      have hsc := blockStartOf_spec hCB hxz hcC hxc hcz
      have hlt_s : blockStartOf C x z y < blockStartOf C x z c := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · exact hnb.2.2.2.2.1
            ((blockStartOf_eq_iff_sameBlock hCB hxz hyC hcC hyxz ⟨hxc, hcz⟩).1 heq.symm)
        · have hprop := (mem_blockStarts_iff.1 hsy.1).2
          rcases hprop.2 with h0 | hnot
          · omega
          · exact hnot (hsc.2.2.2.2 (blockStartOf C x z y - 1) (by omega)
              (by have := hnb.2.2.1; have := hsy.2.1; omega))
      have hfilter_eq : (blockStarts C x z).filter (· < blockStartOf C x z c) =
          insert (blockStartOf C x z y)
            ((blockStarts C x z).filter (· < blockStartOf C x z y)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨huS, hult⟩
          by_cases huy : u < blockStartOf C x z y
          · exact Or.inr ⟨huS, huy⟩
          · push Not at huy
            rcases eq_or_lt_of_le huy with rfl | hgt
            · exact Or.inl rfl
            · exfalso
              have ⟨huIoo, huProp⟩ := mem_blockStarts_iff.1 huS
              have huy_lt : y < u := by
                by_contra hle; push Not at hle
                rcases huProp.2 with h0 | hnot
                · omega
                · exact hnot (hsy.2.2.2.2 (u - 1) (by omega) (by omega))
              have huc_lt : u < c := lt_of_lt_of_le hult hsc.2.1
              have hu_eq := blockStartOf_of_mem_starts hCB hxz huS
              rcases hnb.2.2.2.2.2 u huProp.1 huy_lt huc_lt with hsb1 | hsb2
              · have := (blockStartOf_eq_iff_sameBlock hCB hxz hyC huProp.1 hyxz huIoo).2 hsb1
                omega
              · have := (blockStartOf_eq_iff_sameBlock hCB hxz huProp.1 hcC huIoo ⟨hxc, hcz⟩).2 hsb2
                omega
        · rintro (rfl | ⟨huS, hult⟩)
          · exact ⟨hsy.1, hlt_s⟩
          · exact ⟨huS, lt_trans hult hlt_s⟩
      refine ⟨hcC, ?_⟩
      rw [hrank_eq hxz hcC hxc hcz, hfilter_eq, Finset.card_insert_of_notMem (by simp),
        ← hrank_eq hxz hyC hyxz.1 hyxz.2, hyr]
    · rintro ⟨hcC, hrc⟩
      obtain ⟨x, z, hxz, hxc, hcz⟩ := exists_consecIn_of_notMem hB (hCB c hcC) (hCbelow c hcC)
      rw [hrank_eq hxz hcC hxc hcz] at hrc
      let predSet := (blockStarts C x z).filter (· < blockStartOf C x z c)
      have hpred_card : predSet.card = t + 1 := hrc
      have hne : predSet.Nonempty := Finset.card_pos.1 (by omega)
      let y := predSet.max' hne
      have hymem := Finset.max'_mem predSet hne
      have hyS : y ∈ blockStarts C x z := (Finset.mem_filter.1 hymem).1
      have hylt : y < blockStartOf C x z c := (Finset.mem_filter.1 hymem).2
      have ⟨hyIoo, hyProp⟩ := mem_blockStarts_iff.1 hyS
      have hsc := blockStartOf_spec hCB hxz hcC hxc hcz
      have hy_eq := blockStartOf_of_mem_starts hCB hxz hyS
      have hyc : y < c := lt_of_lt_of_le hylt hsc.2.1
      have hgap : SameGap B y c := fun b hbB ⟨hyb, hbc⟩ ↦
        hxz.2.2.2 b (lt_trans hyIoo.1 hyb) (lt_trans hbc hcz) hbB
      have hnsb : ¬ SameBlock C y c := by
        intro hsb
        have := (blockStartOf_eq_iff_sameBlock hCB hxz hyProp.1 hcC hyIoo ⟨hxc, hcz⟩).2 hsb
        omega
      have hyrank : rank y = t := by
        rw [hrank_eq hxz hyProp.1 hyIoo.1 hyIoo.2, hy_eq]
        have heq : (blockStarts C x z).filter (· < y) = predSet.erase y := by
          ext u
          simp only [predSet, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨huS, huy⟩
            exact ⟨ne_of_lt huy, huS, lt_trans huy hylt⟩
          · rintro ⟨hne', huS, hult⟩
            have hle := Finset.le_max' predSet u (Finset.mem_filter.2 ⟨huS, hult⟩)
            exact ⟨huS, lt_of_le_of_ne hle hne'⟩
        rw [heq, Finset.card_erase_of_mem hymem, hpred_card]
        omega
      refine ⟨y, ⟨hyProp.1, hyrank, fun hlast ↦ hnsb (hlast.2 c hcC hyc hgap)⟩,
        hyProp.1, hcC, hyc, hgap, hnsb, fun w hwC hyw hwc ↦ ?_⟩
      have hwIoo : x < w ∧ w < z := ⟨lt_trans hyIoo.1 hyw, lt_trans hwc hcz⟩
      have hsw := blockStartOf_spec hCB hxz hwC hwIoo.1 hwIoo.2
      by_cases hlt' : blockStartOf C x z w < blockStartOf C x z c
      · have hle := Finset.le_max' predSet (blockStartOf C x z w)
          (Finset.mem_filter.2 ⟨hsw.1, hlt'⟩)
        have hge : y ≤ blockStartOf C x z w := by
          by_contra hlt''; push Not at hlt''
          rcases hyProp.2 with h0 | hnot
          · omega
          · exact hnot (hsw.2.2.2.2 (y - 1) (by omega) (by omega))
        left
        exact (blockStartOf_eq_iff_sameBlock hCB hxz hyProp.1 hwC hyIoo hwIoo).1
          (by rw [hy_eq]; omega)
      · push Not at hlt'
        have hle' : blockStartOf C x z w ≤ blockStartOf C x z c := by
          by_contra hgt'; push Not at hgt'
          have hprop := (mem_blockStarts_iff.1 hsw.1).2
          rcases hprop.2 with h0 | hnot
          · omega
          · exact hnot (hsc.2.2.2.2 (blockStartOf C x z w - 1) (by omega)
              (by have := hsw.2.1; omega))
        right
        exact (blockStartOf_eq_iff_sameBlock hCB hxz hwC hcC hwIoo ⟨hxc, hcz⟩).1 (by omega)
  have hno_unb : ∀ t : ℕ, ¬ HasUnbBlocks {c | c ∈ C ∧ rank c = t} := by
    intro t
    induction t with
    | zero => rw [hlevel0]; exact hFirst
    | succ t ih =>
      let S := {u | u ∈ C ∧ rank u = t ∧ ¬ IsLastBlock C B u}
      have hvalid : IsValidBlockSelector C B S := by
        refine ⟨fun _ hx ↦ hx.1, ?_, fun _ hx ↦ hx.2.2, ?_⟩
        · intro u v huC hvC huv hconn
          have hsb : SameBlock C u v :=
            ⟨huC, hvC, fun z hz1 hz2 ↦ hconn z (by omega) (by omega)⟩
          have hr := hrank_sameBlock hsb
          have hlast_iff : IsLastBlock C B u ↔ IsLastBlock C B v := by
            constructor
            · intro hu
              refine ⟨hvC, fun w hw hvw hgap ↦ sameBlock_trans (sameBlock_symm hsb)
                (hu.2 w hw (lt_trans huv hvw) (fun b hbB ⟨hub, hbw⟩ ↦ ?_))⟩
              by_cases hbv : b ≤ v
              · exact hCB b (hconn b (le_of_lt hub) hbv) hbB
              · exact hgap b hbB ⟨by omega, hbw⟩
            · intro hv
              refine ⟨huC, fun w hw huw hgap ↦ ?_⟩
              by_cases hvw : w ≤ v
              · exact ⟨huC, hw, fun z hz1 hz2 ↦ hconn z (by omega) (by omega)⟩
              · exact sameBlock_trans hsb (hv.2 w hw (by omega) (fun b hbB ⟨hvb, hbw⟩ ↦
                  hgap b hbB ⟨lt_trans huv hvb, hbw⟩))
          simp only [S, Set.mem_ofPred_eq, huC, hvC, true_and, hr, hlast_iff]
        · intro u hu v hv huv hgap
          obtain ⟨x, z, hxz, hxu, huz⟩ :=
            exists_consecIn_of_notMem hB (hCB u hu.1) (hCbelow u hu.1)
          have hvz : x < v ∧ v < z := by
            refine ⟨lt_trans hxu huv, ?_⟩
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hlt
            · exact hCB z hv.1 hxz.2.1
            · exact hgap z hxz.2.1 ⟨huz, hlt⟩
          have hr_eq : ((blockStarts C x z).filter (· < blockStartOf C x z u)).card =
              ((blockStarts C x z).filter (· < blockStartOf C x z v)).card := by
            rw [← hrank_eq hxz hu.1 hxu huz, ← hrank_eq hxz hv.1 hvz.1 hvz.2, hu.2.1, hv.2.1]
          have hsu := blockStartOf_spec hCB hxz hu.1 hxu huz
          have hsv := blockStartOf_spec hCB hxz hv.1 hvz.1 hvz.2
          have heq : blockStartOf C x z u = blockStartOf C x z v := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hss : (blockStarts C x z).filter (· < blockStartOf C x z u) ⊂
                  (blockStarts C x z).filter (· < blockStartOf C x z v) := by
                rw [Finset.ssubset_iff_of_subset (fun w hw ↦ by
                  simp only [Finset.mem_filter] at hw ⊢
                  exact ⟨hw.1, lt_trans hw.2 hlt⟩)]
                exact ⟨blockStartOf C x z u, Finset.mem_filter.2 ⟨hsu.1, hlt⟩, by simp⟩
              have := Finset.card_lt_card hss
              omega
            · have hss : (blockStarts C x z).filter (· < blockStartOf C x z v) ⊂
                  (blockStarts C x z).filter (· < blockStartOf C x z u) := by
                rw [Finset.ssubset_iff_of_subset (fun w hw ↦ by
                  simp only [Finset.mem_filter] at hw ⊢
                  exact ⟨hw.1, lt_trans hw.2 hgt⟩)]
                exact ⟨blockStartOf C x z v, Finset.mem_filter.2 ⟨hsv.1, hgt⟩, by simp⟩
              have := Finset.card_lt_card hss
              omega
          exact (blockStartOf_eq_iff_sameBlock hCB hxz hu.1 hv.1 ⟨hxu, huz⟩ hvz).1 heq
      have hS_not : ¬ HasUnbBlocks S := fun hU ↦ ih (hU.mono fun _ hx ↦ ⟨hx.1, hx.2.1⟩)
      rw [← hnext_level t]
      exact fun hU ↦ hS_not ((hStep S hvalid).2 hU)
  have hbounds : ∀ t : Fin (M + 1), ∃ D : ℕ, ∀ k n : ℕ,
      (∀ j < n, k + j ∈ {c | c ∈ C ∧ rank c = t.1}) → n ≤ D := fun t ↦
    (not_hasUnbBlocks_iff _).1 (hno_unb t.1)
  choose D hD using hbounds
  let Dmax := Finset.univ.sup D
  obtain ⟨k, hk⟩ := hLast (Dmax + 1)
  have hk0 : k ∈ C := (hk 0 (by omega)).1
  have hrk : rank k ≤ M := hrank_le hk0
  have hall : ∀ j < Dmax + 1, k + j ∈ {c | c ∈ C ∧ rank c = rank k} := by
    intro j hj
    have hkj : k + j ∈ C := (hk j hj).1
    refine ⟨hkj, (hrank_sameBlock ⟨hk0, hkj, fun z hz1 hz2 ↦ ?_⟩).symm⟩
    have hz' : z - k < Dmax + 1 := by omega
    have heq : k + (z - k) = z := by omega
    rw [← heq]
    exact (hk (z - k) hz').1
  have hle := hD ⟨rank k, Nat.lt_succ_of_le hrk⟩ k (Dmax + 1) hall
  have hle_max : D ⟨rank k, Nat.lt_succ_of_le hrk⟩ ≤ Dmax :=
    Finset.le_sup (f := D) (Finset.mem_univ _)
  omega

/-! ### Completeness direction (`HasUnbCountBetween → Phi0Sem ∨ Psi0Sem`) -/

/-- No contiguous gap of length `D` outside `A` inside `[u, v]`. -/
private def NoBigGap (A : Set ℕ) (D u v : ℕ) : Prop :=
  ∀ k : ℕ, u ≤ k → k + D ≤ v + 1 → ∃ j < D, k + j ∈ A

private theorem bounded_span_of_not_phi0Sem {A B : Set ℕ} (hnot : ¬ Phi0Sem A B) (D : ℕ) :
    ∃ L : ℕ, ∀ x y u v, ConsecIn B x y → x < u → u ≤ v → v < y → NoBigGap A D u v → v - u < L := by
  classical
  by_contra hall
  push Not at hall
  have hex : ∀ m n : ℕ, ∃ x y u v, ConsecIn B x y ∧ m ≤ x ∧ x < u ∧ u ≤ v ∧ v < y ∧
      NoBigGap A D u v ∧ n ≤ v - u := by
    intro m n
    by_cases hexB : ∃ b ∈ B, m ≤ b
    · let y₀ := Nat.find hexB
      have hy₀B : y₀ ∈ B := (Nat.find_spec hexB).1
      have hmy₀ : m ≤ y₀ := (Nat.find_spec hexB).2
      obtain ⟨x, y, u, v, hxy, hxu, huv, hvy, hnbg, hlen⟩ := hall (max n (y₀ + 1))
      have hge : y₀ ≤ x := by
        by_contra hlt; push Not at hlt
        have hy_le : y ≤ y₀ := by
          by_contra hgt; push Not at hgt
          exact hxy.2.2.2 y₀ hlt hgt hy₀B
        omega
      exact ⟨x, y, u, v, hxy, le_trans hmy₀ hge, hxu, huv, hvy, hnbg,
        le_trans (le_max_left _ _) hlen⟩
    · push Not at hexB
      obtain ⟨x, y, u, v, hxy, _, _, _, _, _⟩ := hall (max n (m + 1))
      have := hexB y hxy.2.1
      omega
  choose fx fy fu fv hspec using hex
  let seq : ℕ → ℕ × ℕ × ℕ × ℕ :=
    Nat.rec (fx 0 0, fy 0 0, fu 0 0, fv 0 0)
      (fun r prev ↦ (fx prev.2.1 (r + 1), fy prev.2.1 (r + 1),
        fu prev.2.1 (r + 1), fv prev.2.1 (r + 1)))
  have hseq_spec : ∀ r, ConsecIn B (seq r).1 (seq r).2.1 ∧
      (seq r).1 < (seq r).2.2.1 ∧ (seq r).2.2.1 ≤ (seq r).2.2.2 ∧
      (seq r).2.2.2 < (seq r).2.1 ∧ NoBigGap A D (seq r).2.2.1 (seq r).2.2.2 ∧
      r ≤ (seq r).2.2.2 - (seq r).2.2.1 := by
    intro r
    cases r with
    | zero =>
      have h := hspec 0 0
      exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
    | succ r =>
      have h := hspec (seq r).2.1 (r + 1)
      exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hseq_mono : ∀ r, (seq r).2.1 ≤ (seq (r + 1)).1 := fun r ↦ (hspec (seq r).2.1 (r + 1)).2.1
  have hseq_lt : ∀ r₁ r₂, r₁ < r₂ → (seq r₁).2.1 ≤ (seq r₂).1 := by
    intro r₁ r₂ hlt
    induction r₂ with
    | zero => omega
    | succ r₂ ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hlt'
      · exact hseq_mono r₁
      · exact le_trans (ih hlt') (le_trans (le_of_lt (hseq_spec r₂).1.2.2.1) (hseq_mono r₂))
  let Z : Set ℕ := {z | ∃ r, (seq r).2.2.1 ≤ z ∧ z ≤ (seq r).2.2.2}
  apply hnot
  refine ⟨Z, ?_, ?_, ?_⟩
  · rintro z ⟨r, h1, h2⟩ hzB
    have hs := hseq_spec r
    exact hs.1.2.2.2 z (lt_of_lt_of_le hs.2.1 h1) (lt_of_le_of_lt h2 hs.2.2.2.1) hzB
  · intro n
    refine ⟨(seq n).2.2.1, fun j hj ↦ ⟨n, by omega, ?_⟩⟩
    have hs := hseq_spec n
    omega
  · rw [not_hasUnbBlocks_iff]
    refine ⟨D, fun k m hkm ↦ ?_⟩
    by_contra hgt; push Not at hgt
    obtain ⟨r, hr1, hr2⟩ := (hkm 0 (by omega)).1
    have hs := hseq_spec r
    have hkm_le : k + D ≤ (seq r).2.2.2 + 1 := by
      by_contra hgt'; push Not at hgt'
      have hlt_v : (seq r).2.2.2 + 1 - k < m := by omega
      have heq_v : k + ((seq r).2.2.2 + 1 - k) = (seq r).2.2.2 + 1 := by omega
      obtain ⟨r', hr'1, hr'2⟩ := (hkm ((seq r).2.2.2 + 1 - k) hlt_v).1
      rw [heq_v] at hr'1 hr'2
      rcases lt_trichotomy r' r with hlt' | rfl | hgt''
      · have h1 := hseq_lt r' r hlt'
        have hs' := hseq_spec r'
        omega
      · omega
      · have h1 := hseq_lt r r' hgt''
        have hs' := hseq_spec r'
        omega
    obtain ⟨j, hjD, hjA⟩ := hs.2.2.2.2.1 k hr1 hkm_le
    exact (hkm j (lt_trans hjD hgt)).2 hjA

private theorem exists_separated_points {A B : Set ℕ} (hcount : HasUnbCountBetween A B)
    (hnot : ¬ Phi0Sem A B) (D N : ℕ) :
    ∃ (x y : ℕ) (f : Fin (N + 1) → ℕ), ConsecIn B x y ∧
      (∀ i, f i ∈ A ∧ x < f i ∧ f i < y) ∧
      (∀ (i : Fin N), f i.castSucc + D < f i.succ) := by
  classical
  obtain ⟨L, hL⟩ := bounded_span_of_not_phi0Sem hnot (D + 1)
  have hLpos : 0 < L + 1 := by omega
  obtain ⟨x, y, hxy, hcard⟩ := hcount.2 ((N + 1) * (L + 1))
  let S₀ := (Finset.Ioo x y).filter (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))
  have hS₀_card : (N + 1) * (L + 1) ≤ S₀.card := hcard
  have hex_chain : ∀ k : ℕ, k ≤ N →
      ∃ f : Fin (k + 1) → ℕ,
        (∀ i, f i ∈ S₀) ∧
        (∀ (i : Fin k), f i.castSucc + D < f i.succ) ∧
        (N + 1 - k) * (L + 1) ≤ (S₀.filter (f (Fin.last k) ≤ ·)).card := by
    intro k
    induction k with
    | zero =>
      intro _
      have hne : S₀.Nonempty := Finset.card_pos.1 (by nlinarith)
      let a₀ := S₀.min' hne
      have ha₀ : a₀ ∈ S₀ := Finset.min'_mem S₀ hne
      refine ⟨fun _ ↦ a₀, fun _ ↦ ha₀, fun i ↦ Fin.elim0 i, ?_⟩
      have hfilt : S₀.filter (a₀ ≤ ·) = S₀ :=
        Finset.filter_true_of_mem fun z hz ↦ Finset.min'_le S₀ z hz
      rw [hfilt, Nat.sub_zero]
      exact hS₀_card
    | succ k ih =>
      intro hkN
      obtain ⟨f, hfS, hfsep, hfc⟩ := ih (Nat.le_of_succ_le hkN)
      set a := f (Fin.last k)
      have haS : a ∈ S₀ := hfS (Fin.last k)
      have haIoo : x < a ∧ a < y := Finset.mem_Ioo.1 (Finset.mem_filter.1 haS).1
      have haA : a ∈ A := of_decide_eq_true (Finset.mem_filter.1 haS).2
      let T := S₀.filter (a ≤ ·)
      have hTcard : (N + 1 - k) * (L + 1) ≤ T.card := hfc
      let Ccomp := T.filter (fun m ↦ @decide (NoBigGap A (D + 1) a m) (Classical.propDecidable _))
      have haC : a ∈ Ccomp := by
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨haS, le_rfl⟩, ?_⟩
        simp only [decide_eq_true_eq]
        intro j hj1 hj2
        exact ⟨0, by omega, by simpa [show j = a by omega] using haA⟩
      set m := Ccomp.max' ⟨a, haC⟩
      have hmC_mem : m ∈ Ccomp := Finset.max'_mem Ccomp ⟨a, haC⟩
      have hmT : m ∈ T := (Finset.mem_filter.1 hmC_mem).1
      have hmS : m ∈ S₀ := (Finset.mem_filter.1 hmT).1
      have ham : a ≤ m := (Finset.mem_filter.1 hmT).2
      have hmNbg : NoBigGap A (D + 1) a m := of_decide_eq_true (Finset.mem_filter.1 hmC_mem).2
      have hmIoo : x < m ∧ m < y := Finset.mem_Ioo.1 (Finset.mem_filter.1 hmS).1
      have hmA : m ∈ A := of_decide_eq_true (Finset.mem_filter.1 hmS).2
      have hspan : m - a < L := hL x y a m hxy haIoo.1 ham hmIoo.2 hmNbg
      let Tgt := T.filter (m < ·)
      have hTgt_card : (N + 1 - (k + 1)) * (L + 1) ≤ Tgt.card := by
        have hpart : T.card ≤ (T.filter (· ≤ m)).card + Tgt.card := by
          have hsub : T ⊆ T.filter (· ≤ m) ∪ Tgt := by
            intro z hz
            simp only [Tgt, Finset.mem_union, Finset.mem_filter]
            by_cases hzm : z ≤ m
            · exact Or.inl ⟨hz, hzm⟩
            · exact Or.inr ⟨hz, by omega⟩
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hsmall : (T.filter (· ≤ m)).card ≤ L + 1 := by
          have hsub : T.filter (· ≤ m) ⊆ Finset.Ico a (a + (L + 1)) := by
            intro z hz
            simp only [T, Finset.mem_filter, Finset.mem_Ico] at hz ⊢
            omega
          exact le_trans (Finset.card_le_card hsub) (by simp)
        have hmul : (N + 1 - k) * (L + 1) = (N + 1 - (k + 1)) * (L + 1) + (L + 1) := by
          have : N + 1 - k = (N + 1 - (k + 1)) + 1 := by omega
          rw [this, Nat.add_mul, one_mul]
        omega
      have hTgt_pos : 0 < Tgt.card :=
        lt_of_lt_of_le (Nat.mul_pos (by omega) hLpos) hTgt_card
      have hTgt_ne : Tgt.Nonempty := Finset.card_pos.1 hTgt_pos
      set p := Tgt.min' hTgt_ne
      have hpTgt : p ∈ Tgt := Finset.min'_mem Tgt hTgt_ne
      have hpS : p ∈ S₀ := (Finset.mem_filter.1 (Finset.mem_filter.1 hpTgt).1).1
      have hmp : m < p := (Finset.mem_filter.1 hpTgt).2
      have hpA : p ∈ A := of_decide_eq_true (Finset.mem_filter.1 hpS).2
      have hp_far : m + D < p := by
        by_contra hle; push Not at hle
        have hnbg_p : NoBigGap A (D + 1) a p := by
          intro j hj1 hj2
          by_cases hjm : j + (D + 1) ≤ m + 1
          · exact hmNbg j hj1 hjm
          · by_cases hjm' : j ≤ m
            · exact ⟨m - j, by omega, by simpa [show j + (m - j) = m by omega] using hmA⟩
            · exact ⟨p - j, by omega, by simpa [show j + (p - j) = p by omega] using hpA⟩
        have hpC : p ∈ Ccomp := by
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hpS, le_trans ham (le_of_lt hmp)⟩, ?_⟩
          simp only [decide_eq_true_eq]
          exact hnbg_p
        have hle_m : p ≤ m := Finset.le_max' Ccomp p hpC
        omega
      let f' : Fin (k + 2) → ℕ := Fin.snoc f p
      refine ⟨f', ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [f', hpS]
        · intro j; simp [f', hfS j]
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · have h1 : f' (Fin.last k).castSucc = f (Fin.last k) := by simp [f']
          have h2 : f' (Fin.last k).succ = p := by
            have hs : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
            rw [hs]; simp [f']
          rw [h1, h2]
          omega
        · intro j
          have h1 : f' j.castSucc.castSucc = f j.castSucc := by simp [f']
          have h2 : f' j.castSucc.succ = f j.succ := by
            have hs : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
            rw [hs]
            exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) p f j.succ
          rw [h1, h2]
          exact hfsep j
      · have hfilt_eq : S₀.filter (f' (Fin.last (k + 1)) ≤ ·) = Tgt := by
          ext z
          simp only [f', Fin.snoc_last, Tgt, T, Finset.mem_filter]
          constructor
          · rintro ⟨hzS, hpz⟩
            exact ⟨⟨hzS, le_trans ham (lt_of_lt_of_le hmp hpz).le⟩, lt_of_lt_of_le hmp hpz⟩
          · rintro ⟨⟨hzS, haz⟩, hmz⟩
            exact ⟨hzS, Finset.min'_le Tgt z
              (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hzS, haz⟩, hmz⟩)⟩
        rw [hfilt_eq]
        exact hTgt_card
  obtain ⟨f, hfS, hfsep, _⟩ := hex_chain N le_rfl
  refine ⟨x, y, f, hxy, fun i ↦ ?_, hfsep⟩
  have hiIoo := Finset.mem_Ioo.1 (Finset.mem_filter.1 (hfS i)).1
  have hiA := of_decide_eq_true (Finset.mem_filter.1 (hfS i)).2
  exact ⟨hiA, hiIoo.1, hiIoo.2⟩

private theorem exists_separated_points_above {A B : Set ℕ} (hcount : HasUnbCountBetween A B)
    (hnot : ¬ Phi0Sem A B) (m D N : ℕ) :
    ∃ (x y : ℕ) (f : Fin (N + 1) → ℕ), ConsecIn B x y ∧ m ≤ x ∧
      (∀ i, f i ∈ A ∧ x < f i ∧ f i < y) ∧
      (∀ (i : Fin N), f i.castSucc + D < f i.succ) := by
  classical
  obtain ⟨y₀, hy₀B, hmy₀⟩ := hcount.1.exists_gt m
  obtain ⟨x, y, f, hxy, hfA, hfsep⟩ := exists_separated_points hcount hnot D (N + y₀ + 1)
  have hge : y₀ ≤ x := by
    by_contra hlt; push Not at hlt
    have hyle : y ≤ y₀ := by
      by_contra hgt; push Not at hgt
      exact hxy.2.2.2 y₀ hlt hgt hy₀B
    have hlt_y : f ⟨N + y₀ + 1, by omega⟩ < y₀ :=
      lt_of_lt_of_le (hfA ⟨N + y₀ + 1, by omega⟩).2.2 hyle
    have hmono : ∀ r : ℕ, (hr : r < N + y₀ + 2) → r ≤ f ⟨r, hr⟩ := by
      intro r
      induction r with
      | zero => intro _; omega
      | succ r ih =>
        intro hr
        have hstep := hfsep ⟨r, by omega⟩
        have hih := ih (by omega)
        have h1 : (⟨r, by omega⟩ : Fin (N + y₀ + 1)).castSucc = ⟨r, by omega⟩ := rfl
        have h2 : (⟨r, by omega⟩ : Fin (N + y₀ + 1)).succ = ⟨r + 1, hr⟩ := rfl
        rw [h1, h2] at hstep
        omega
    have := hmono (N + y₀ + 1) (by omega)
    omega
  refine ⟨x, y, fun i ↦ f ⟨i.1, by omega⟩, hxy, le_trans (le_of_lt hmy₀) hge,
    fun i ↦ hfA ⟨i.1, by omega⟩, fun i ↦ hfsep ⟨i.1, by omega⟩⟩

private theorem psi0Sem_of_unbCountBetween_not_phi0Sem {A B : Set ℕ}
    (hcount : HasUnbCountBetween A B) (hnot : ¬ Phi0Sem A B) : Psi0Sem A B := by
  classical
  choose fx fy ff hspec using fun m n ↦
    exists_separated_points_above hcount hnot m (n + 2) (n + 1)
  let seq : ℕ → Σ n : ℕ, ℕ × ℕ × (Fin (n + 2) → ℕ) :=
    Nat.rec ⟨0, fx 0 0, fy 0 0, ff 0 0⟩
      (fun r prev ↦ ⟨r + 1, fx prev.2.2.1 (r + 1), fy prev.2.2.1 (r + 1),
        ff prev.2.2.1 (r + 1)⟩)
  have hseq_fst : ∀ r, (seq r).1 = r := fun r ↦ by cases r <;> rfl
  let X : ℕ → ℕ := fun r ↦ (seq r).2.1
  let Y : ℕ → ℕ := fun r ↦ (seq r).2.2.1
  let F : (r : ℕ) → Fin (r + 2) → ℕ := fun r ↦ hseq_fst r ▸ (seq r).2.2.2
  have hXY : ∀ r, ConsecIn B (X r) (Y r) := fun r ↦ by
    cases r with
    | zero => exact (hspec 0 0).1
    | succ r => exact (hspec (Y r) (r + 1)).1
  have hmono : ∀ r, Y r ≤ X (r + 1) := fun r ↦ (hspec (Y r) (r + 1)).2.1
  have hFA : ∀ r (i : Fin (r + 2)), F r i ∈ A ∧ X r < F r i ∧ F r i < Y r := fun r i ↦ by
    cases r with
    | zero => exact (hspec 0 0).2.2.1 i
    | succ r => exact (hspec (Y r) (r + 1)).2.2.1 i
  have hFsep : ∀ r (i : Fin (r + 1)), F r i.castSucc + (r + 2) < F r i.succ := fun r i ↦ by
    cases r with
    | zero => exact (hspec 0 0).2.2.2 i
    | succ r => exact (hspec (Y r) (r + 1)).2.2.2 i
  have hXY_strict : ∀ r₁ r₂, r₁ < r₂ → Y r₁ ≤ X r₂ := by
    intro r₁ r₂ hlt
    induction r₂ with
    | zero => omega
    | succ r₂ ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hlt'
      · exact hmono r₁
      · exact le_trans (ih hlt') (le_trans (le_of_lt (hXY r₂).2.2.1) (hmono r₂))
  have hF_le : ∀ r (a b : Fin (r + 2)), a.1 ≤ b.1 → F r a ≤ F r b := by
    intro r a b hab
    have haux : ∀ d : ℕ, ∀ (u v : Fin (r + 2)), v.1 = u.1 + d → F r u ≤ F r v := by
      intro d
      induction d with
      | zero =>
        intro u v huv
        have : u = v := Fin.ext (by omega)
        rw [this]
      | succ d ih =>
        intro u v huv
        let mid : Fin (r + 2) := ⟨u.1 + d, by omega⟩
        have h1 : F r u ≤ F r mid := ih u mid rfl
        have h2 := hFsep r ⟨u.1 + d, by omega⟩
        have hmid : (⟨u.1 + d, by omega⟩ : Fin (r + 1)).castSucc = mid := Fin.ext rfl
        have hv : (⟨u.1 + d, by omega⟩ : Fin (r + 1)).succ = v := Fin.ext (by simp; omega)
        rw [hmid, hv] at h2
        omega
    exact haux (b.1 - a.1) a b (by omega)
  let inBlk (r : ℕ) (j : Fin (r + 1)) (z : ℕ) : Prop :=
    F r j.castSucc + 1 ≤ z ∧ z ≤ F r j.castSucc + j.1 + 1
  let C : Set ℕ := {z | ∃ (r : ℕ) (j : Fin (r + 1)), inBlk r j z}
  have hinBlk_bounds : ∀ r (j : Fin (r + 1)) z, inBlk r j z →
      F r j.castSucc < z ∧ z < F r j.succ ∧ X r < z ∧ z < Y r := by
    intro r j z ⟨h1, h2⟩
    have hsep := hFsep r j
    have hA1 := hFA r j.castSucc
    have hA2 := hFA r j.succ
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hdisj_ord : ∀ r (j₁ j₂ : Fin (r + 1)) u v,
      inBlk r j₁ u → inBlk r j₂ v → j₁.1 < j₂.1 →
      u < F r j₁.succ ∧ F r j₁.succ ≤ F r j₂.castSucc ∧ F r j₂.castSucc < v := by
    intro r j₁ j₂ u v hu hv hlt
    have hbu := hinBlk_bounds r j₁ u hu
    have hbv := hinBlk_bounds r j₂ v hv
    have hle := hF_le r j₁.succ j₂.castSucc (by simp; omega)
    exact ⟨hbu.2.1, hle, hbv.1⟩
  have hF_notMem_C : ∀ r (i : Fin (r + 2)), F r i ∉ C := by
    rintro r i ⟨r', j', h'⟩
    have hb' := hinBlk_bounds r' j' (F r i) h'
    have hr : r' = r := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hXY_strict r' r hlt; have := (hFA r i).2.1; omega
      · have := hXY_strict r r' hgt; have := (hFA r i).2.2; omega
    subst r'
    by_cases hij : j'.1 < i.1
    · have := hF_le r j'.succ i (by simp; omega)
      omega
    · have := hF_le r i j'.castSucc (by simp; omega)
      omega
  have hsameBlock_iff : ∀ r₁ r₂ (j₁ : Fin (r₁ + 1)) (j₂ : Fin (r₂ + 1)) u v,
      inBlk r₁ j₁ u → inBlk r₂ j₂ v →
      (SameBlock C u v ↔ r₁ = r₂ ∧ j₁.1 = j₂.1) := by
    intro r₁ r₂ j₁ j₂ u v hu hv
    constructor
    · intro hsb
      have hbu := hinBlk_bounds r₁ j₁ u hu
      have hbv := hinBlk_bounds r₂ j₂ v hv
      have hr : r₁ = r₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle := hXY_strict r₁ r₂ hlt
          obtain ⟨r', j', h'⟩ := hsb.2.2 (Y r₁) (by omega) (by omega)
          have hb' := hinBlk_bounds r' j' (Y r₁) h'
          exact (hXY r').2.2.2 (Y r₁) hb'.2.2.1 hb'.2.2.2 (hXY r₁).2.1
        · have hle := hXY_strict r₂ r₁ hgt
          obtain ⟨r', j', h'⟩ := hsb.2.2 (Y r₂) (by omega) (by omega)
          have hb' := hinBlk_bounds r' j' (Y r₂) h'
          exact (hXY r').2.2.2 (Y r₂) hb'.2.2.1 hb'.2.2.2 (hXY r₂).2.1
      subst r₂
      refine ⟨rfl, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ⟨h1, h2, h3⟩ := hdisj_ord r₁ j₁ j₂ u v hu hv hlt
        exact hF_notMem_C r₁ j₁.succ (hsb.2.2 (F r₁ j₁.succ) (by omega) (by omega))
      · have ⟨h1, h2, h3⟩ := hdisj_ord r₁ j₂ j₁ v u hv hu hgt
        exact hF_notMem_C r₁ j₂.succ (hsb.2.2 (F r₁ j₂.succ) (by omega) (by omega))
    · rintro ⟨rfl, hj⟩
      have hjeq : j₁ = j₂ := Fin.ext hj
      subst j₂
      exact ⟨⟨r₁, j₁, hu⟩, ⟨r₁, j₁, hv⟩, fun z hz1 hz2 ↦ ⟨r₁, j₁, by omega, by omega⟩⟩
  have hr_of_gap : ∀ {r₁ r₂} {j₁ : Fin (r₁ + 1)} {j₂ : Fin (r₂ + 1)} {u v},
      inBlk r₁ j₁ u → inBlk r₂ j₂ v → u < v → SameGap B u v → r₁ = r₂ := by
    intro r₁ r₂ j₁ j₂ u v hu hv huv hgap
    have hbu := hinBlk_bounds r₁ j₁ u hu
    have hbv := hinBlk_bounds r₂ j₂ v hv
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hgap (Y r₁) (hXY r₁).2.1 ⟨hbu.2.2.2, lt_of_le_of_lt (hXY_strict r₁ r₂ hlt) hbv.2.2.1⟩
    · have := hXY_strict r₂ r₁ hgt; omega
  have hfirst_iff : ∀ z, IsFirstBlock C B z ↔ ∃ r, inBlk r ⟨0, by omega⟩ z := by
    intro z
    constructor
    · rintro ⟨⟨r, j, hz⟩, hfirst⟩
      refine ⟨r, ?_⟩
      have hj0 : j.1 = 0 := by
        by_contra hne
        let j0 : Fin (r + 1) := ⟨0, by omega⟩
        let u := F r j0.castSucc + 1
        have hu : inBlk r j0 u := ⟨le_rfl, by simp [u, j0]⟩
        have hbu := hinBlk_bounds r j0 u hu
        have hbz := hinBlk_bounds r j z hz
        have ⟨h1, h2, h3⟩ := hdisj_ord r j0 j u z hu hz (by change 0 < j.1; omega)
        have hgap : SameGap B u z := fun b hbB ⟨hub, hbz'⟩ ↦
          (hXY r).2.2.2 b (lt_trans hbu.2.2.1 hub) (lt_trans hbz' hbz.2.2.2) hbB
        have hsb := hfirst u ⟨r, j0, hu⟩ (by omega) hgap
        have := (hsameBlock_iff r r j0 j u z hu hz).1 hsb
        simp [j0] at this; omega
      have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rwa [← hjeq]
    · rintro ⟨r, hz⟩
      let j0 : Fin (r + 1) := ⟨0, by omega⟩
      refine ⟨⟨r, j0, hz⟩, fun u ⟨r', j', hu⟩ huz hgap ↦ ?_⟩
      have hr : r' = r := hr_of_gap hu hz huz hgap
      subst r'
      have hj0 : j'.1 = 0 := by
        by_contra hne
        have ⟨h1, h2, h3⟩ := hdisj_ord r j0 j' z u hz hu (by change 0 < j'.1; omega)
        omega
      exact (hsameBlock_iff r r j' j0 u z hu hz).2 ⟨rfl, hj0⟩
  have hlast_iff : ∀ z, IsLastBlock C B z ↔ ∃ r, inBlk r (Fin.last r) z := by
    intro z
    constructor
    · rintro ⟨⟨r, j, hz⟩, hlast⟩
      refine ⟨r, ?_⟩
      have hjr : j.1 = r := by
        by_contra hne
        let v := F r (Fin.last r).castSucc + 1
        have hv : inBlk r (Fin.last r) v := ⟨le_rfl, by simp [v]⟩
        have hbv := hinBlk_bounds r (Fin.last r) v hv
        have hbz := hinBlk_bounds r j z hz
        have ⟨h1, h2, h3⟩ := hdisj_ord r j (Fin.last r) z v hz hv (by simp [Fin.last]; omega)
        have hgap : SameGap B z v := fun b hbB ⟨hzb, hbv'⟩ ↦
          (hXY r).2.2.2 b (lt_trans hbz.2.2.1 hzb) (lt_trans hbv' hbv.2.2.2) hbB
        have hsb := hlast v ⟨r, Fin.last r, hv⟩ (by omega) hgap
        have := (hsameBlock_iff r r j (Fin.last r) z v hz hv).1 hsb
        simp [Fin.last] at this; omega
      have hjeq : j = Fin.last r := Fin.ext hjr
      rwa [← hjeq]
    · rintro ⟨r, hz⟩
      refine ⟨⟨r, Fin.last r, hz⟩, fun v ⟨r', j', hv⟩ hzv hgap ↦ ?_⟩
      have hr : r = r' := hr_of_gap hz hv hzv hgap
      subst r'
      have hjr : j'.1 = r := by
        by_contra hne
        have ⟨h1, h2, h3⟩ := hdisj_ord r j' (Fin.last r) v z hv hz (by simp [Fin.last]; omega)
        omega
      exact (hsameBlock_iff r r (Fin.last r) j' z v hz hv).2 ⟨rfl, hjr.symm⟩
  have hnext_iff : ∀ u v, NextBlock C B u v ↔
      ∃ (r : ℕ) (j : Fin r), inBlk r j.castSucc u ∧ inBlk r j.succ v := by
    intro u v
    constructor
    · rintro ⟨⟨r₁, j₁, hu⟩, ⟨r₂, j₂, hv⟩, huv, hgap, hnsb, hbetw⟩
      have hr : r₁ = r₂ := hr_of_gap hu hv huv hgap
      subst r₂
      have hjlt : j₁.1 < j₂.1 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · exact hnsb ((hsameBlock_iff r₁ r₁ j₁ j₂ u v hu hv).2 ⟨rfl, heq.symm⟩)
        · have ⟨h1, h2, h3⟩ := hdisj_ord r₁ j₂ j₁ v u hv hu hgt
          omega
      have hjsucc : j₂.1 = j₁.1 + 1 := by
        by_contra hne
        let mid : Fin (r₁ + 1) := ⟨j₁.1 + 1, by omega⟩
        let w := F r₁ mid.castSucc + 1
        have hw : inBlk r₁ mid w := ⟨le_rfl, by simp [w]⟩
        have ⟨h1, h2, h3⟩ := hdisj_ord r₁ j₁ mid u w hu hw (by simp [mid])
        have ⟨h4, h5, h6⟩ := hdisj_ord r₁ mid j₂ w v hw hv (by simp [mid]; omega)
        rcases hbetw w ⟨r₁, mid, hw⟩ (by omega) (by omega) with hsb1 | hsb2
        · have := (hsameBlock_iff r₁ r₁ j₁ mid u w hu hw).1 hsb1; simp [mid] at this
        · have := (hsameBlock_iff r₁ r₁ mid j₂ w v hw hv).1 hsb2; simp [mid] at this; omega
      refine ⟨r₁, ⟨j₁.1, by omega⟩, hu, ?_⟩
      have hjeq : j₂ = (⟨j₁.1, by omega⟩ : Fin r₁).succ := Fin.ext (by simp [hjsucc])
      rwa [← hjeq]
    · rintro ⟨r, j, hu, hv⟩
      have hbu := hinBlk_bounds r j.castSucc u hu
      have hbv := hinBlk_bounds r j.succ v hv
      have ⟨h1, h2, h3⟩ := hdisj_ord r j.castSucc j.succ u v hu hv (by simp)
      refine ⟨⟨r, j.castSucc, hu⟩, ⟨r, j.succ, hv⟩, by omega,
        fun b hbB ⟨hub, hbv'⟩ ↦
          (hXY r).2.2.2 b (lt_trans hbu.2.2.1 hub) (lt_trans hbv' hbv.2.2.2) hbB,
        fun hsb ↦ by
          have := (hsameBlock_iff r r j.castSucc j.succ u v hu hv).1 hsb
          simp at this,
        fun w ⟨r', j', hw⟩ huw hwv ↦ ?_⟩
      have hbw := hinBlk_bounds r' j' w hw
      have hr : r' = r := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hXY_strict r' r hlt; omega
        · have := hXY_strict r r' hgt; omega
      subst r'
      have hj_cases : j'.1 = j.1 ∨ j'.1 = j.1 + 1 := by
        by_contra hneither; push Not at hneither
        by_cases hlt : j'.1 < j.1
        · have ⟨a1, a2, a3⟩ := hdisj_ord r j' j.castSucc w u hw hu (by simp; omega)
          omega
        · have ⟨a1, a2, a3⟩ := hdisj_ord r j.succ j' v w hv hw (by simp; omega)
          omega
      rcases hj_cases with h1' | h2'
      · left; exact (hsameBlock_iff r r j.castSucc j' u w hu hw).2 ⟨rfl, h1'.symm⟩
      · right; exact (hsameBlock_iff r r j' j.succ w v hw hv).2 ⟨rfl, h2'⟩
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨r, j, hz⟩ hzB
    have hb := hinBlk_bounds r j z hz
    exact (hXY r).2.2.2 z hb.2.2.1 hb.2.2.2 hzB
  · rintro z ⟨r, j, hz⟩
    exact ⟨X r, (hXY r).1, (hinBlk_bounds r j z hz).2.2.1⟩
  · rintro u ⟨r₁, j₁, hu⟩ v ⟨r₂, j₂, hv⟩ huv hgap hnsb
    have hr : r₁ = r₂ := hr_of_gap hu hv huv hgap
    subst r₂
    have hjlt : j₁.1 < j₂.1 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact hnsb ((hsameBlock_iff r₁ r₁ j₁ j₂ u v hu hv).2 ⟨rfl, heq.symm⟩)
      · have ⟨a1, a2, a3⟩ := hdisj_ord r₁ j₂ j₁ v u hv hu hgt
        omega
    have ⟨a1, a2, a3⟩ := hdisj_ord r₁ j₁ j₂ u v hu hv hjlt
    exact ⟨F r₁ j₁.succ, (hFA r₁ j₁.succ).1, a1, lt_of_le_of_lt a2 a3⟩
  · rw [not_hasUnbBlocks_iff]
    refine ⟨1, fun k n hkn ↦ ?_⟩
    by_contra hgt; push Not at hgt
    obtain ⟨r₀, h0⟩ := (hfirst_iff k).1 (by simpa using hkn 0 (by omega))
    obtain ⟨r₁, h1⟩ := (hfirst_iff (k + 1)).1 (hkn 1 (by omega))
    have h0eq : k = F r₀ (⟨0, by omega⟩ : Fin (r₀ + 1)).castSucc + 1 := by
      have h0a := h0.1
      have h0b : k ≤ F r₀ (⟨0, by omega⟩ : Fin (r₀ + 1)).castSucc + 1 := by
        simpa only [Nat.add_zero] using h0.2
      omega
    have h1eq : k + 1 = F r₁ (⟨0, by omega⟩ : Fin (r₁ + 1)).castSucc + 1 := by
      have h1a := h1.1
      have h1b : k + 1 ≤ F r₁ (⟨0, by omega⟩ : Fin (r₁ + 1)).castSucc + 1 := by
        simpa only [Nat.add_zero] using h1.2
      omega
    have hr : r₀ = r₁ := by
      by_contra hne
      have hb0 := hinBlk_bounds r₀ ⟨0, by omega⟩ k h0
      have hb1 := hinBlk_bounds r₁ ⟨0, by omega⟩ (k + 1) h1
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have := hXY_strict r₀ r₁ hlt; omega
      · have := hXY_strict r₁ r₀ hgt'; omega
    subst r₁; omega
  · intro n
    refine ⟨F n (Fin.last n).castSucc + 1, fun j hj ↦ ?_⟩
    rw [Set.mem_ofPred_eq, hlast_iff]
    exact ⟨n, by omega, by simp [Fin.last]; omega⟩
  · intro S hS
    let S' : Set ℕ := {x | ∃ y ∈ S, NextBlock C B y x}
    have hblock_mem : ∀ r (j : Fin (r + 1)) u v,
        inBlk r j u → inBlk r j v → (u ∈ S ↔ v ∈ S) := by
      intro r j u v hu hv
      rcases lt_trichotomy u v with huv | rfl | hvu
      · exact hS.2.1 u v ⟨r, j, hu⟩ ⟨r, j, hv⟩ huv (fun z hz1 hz2 ↦ ⟨r, j, by omega, by omega⟩)
      · rfl
      · exact (hS.2.1 v u ⟨r, j, hv⟩ ⟨r, j, hu⟩ hvu
          (fun z hz1 hz2 ↦ ⟨r, j, by omega, by omega⟩)).symm
    have hS'_iff : ∀ z, z ∈ S' ↔
        ∃ (r : ℕ) (j : Fin r), (F r j.castSucc.castSucc + 1 ∈ S) ∧ inBlk r j.succ z := by
      intro z
      constructor
      · rintro ⟨y, hyS, hnb⟩
        obtain ⟨r, j, hy, hz⟩ := (hnext_iff y z).1 hnb
        exact ⟨r, j, (hblock_mem r j.castSucc y _ hy ⟨le_rfl, by simp⟩).1 hyS, hz⟩
      · rintro ⟨r, j, hmem, hz⟩
        exact ⟨F r j.castSucc.castSucc + 1, hmem, (hnext_iff _ z).2 ⟨r, j, ⟨le_rfl, by simp⟩, hz⟩⟩
    constructor
    · intro hU n
      obtain ⟨k, hk⟩ := hU (n + 1)
      obtain ⟨r, j, hk0⟩ := hS.1 k (by simpa using hk 0 (by omega))
      have hjn : n ≤ j.1 := by
        obtain ⟨r', j', hkn'⟩ := hS.1 (k + n) (hk n (by omega))
        have hsb : SameBlock C k (k + n) :=
          ⟨⟨r, j, hk0⟩, ⟨r', j', hkn'⟩, fun z hz1 hz2 ↦ hS.1 z (by
            have hzk : k + (z - k) = z := by omega
            rw [← hzk]
            exact hk (z - k) (by omega))⟩
        have ⟨hr, hj⟩ := (hsameBlock_iff r r' j j' k (k + n) hk0 hkn').1 hsb
        subst r'
        have hjeq : j = j' := Fin.ext hj
        subst j'
        have h1 := hk0.1
        have h2 := hkn'.2
        omega
      have hjlt : j.1 < r := by
        by_contra hge
        have hjr : j = Fin.last r := Fin.ext (by simp [Fin.last]; omega)
        rw [hjr] at hk0
        exact hS.2.2.1 k (by simpa using hk 0 (by omega)) ((hlast_iff k).2 ⟨r, hk0⟩)
      let j' : Fin r := ⟨j.1, hjlt⟩
      have hstart : F r j'.castSucc.castSucc + 1 ∈ S :=
        (hblock_mem r j k _ hk0 ⟨le_rfl, by simp⟩).1 (by simpa using hk 0 (by omega))
      refine ⟨F r j'.succ.castSucc + 1, fun i hi ↦ (hS'_iff _).2 ⟨r, j', hstart, ?_⟩⟩
      simp only [inBlk, j', Fin.val_succ]
      omega
    · intro hU n
      obtain ⟨k, hk⟩ := hU (n + 2)
      have hk0_mem : k ∈ S' := by simpa only [add_zero] using hk 0 (by omega)
      obtain ⟨r, j, hstart, hk0⟩ := (hS'_iff k).1 hk0_mem
      have hjn : n ≤ j.1 := by
        obtain ⟨r', j', _, hkn'⟩ := (hS'_iff (k + (n + 1))).1 (hk (n + 1) (by omega))
        have hsb : SameBlock C k (k + (n + 1)) :=
          ⟨⟨r, j.succ, hk0⟩, ⟨r', j'.succ, hkn'⟩, fun z hz1 hz2 ↦ by
            have hz : z ∈ S' := by
              have hzk : k + (z - k) = z := by omega
              rw [← hzk]
              exact hk (z - k) (by omega)
            obtain ⟨r'', j'', _, hz'⟩ := (hS'_iff z).1 hz
            exact ⟨r'', j''.succ, hz'⟩⟩
        have ⟨hr, hj⟩ := (hsameBlock_iff r r' j.succ j'.succ k (k + (n + 1)) hk0 hkn').1 hsb
        subst r'
        have hjeq : j = j' := Fin.ext (by simp only [Fin.val_succ] at hj; omega)
        subst j'
        have h1 := hk0.1
        have h2 := hkn'.2
        simp only [Fin.val_succ] at h2
        omega
      refine ⟨F r j.castSucc.castSucc + 1, fun i hi ↦ ?_⟩
      exact (hblock_mem r j.castSucc _ _ ⟨le_rfl, by simp⟩
        ⟨by omega, by simp only [Fin.val_castSucc]; omega⟩).1 hstart

/-- Main semantic characterization of `HasUnbCountBetween` via `Phi0Sem ∨ Psi0Sem`. -/
theorem hasUnbCountBetween_iff_phi0_or_psi0 {A B : Set ℕ} (hB : B.Infinite) :
    HasUnbCountBetween A B ↔ Phi0Sem A B ∨ Psi0Sem A B := by
  constructor
  · intro h
    by_cases h0 : Phi0Sem A B
    · exact Or.inl h0
    · exact Or.inr (psi0Sem_of_unbCountBetween_not_phi0Sem h h0)
  · intro h
    by_contra hnot
    have hbd : ∃ M : ℕ, ∀ x y, ConsecIn B x y →
        ((Finset.Ioo x y).filter
          (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))).card ≤ M := by
      rw [hasUnbCountBetween_iff] at hnot
      push Not at hnot
      obtain ⟨M, hM⟩ := hnot hB
      exact ⟨M, fun x y hxy ↦ le_of_lt (hM x y hxy)⟩
    obtain ⟨M, hM⟩ := hbd
    rcases h with h0 | h1
    · exact not_phi0Sem_of_bounded hB hM h0
    · exact not_psi0Sem_of_bounded hB hM h1

end Papers.arxiv_2002_09393
