module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elbracht, Jay Lilian Kneip, "A
   canonical tree-of-tangles theorem for structurally submodular separation systems",
   arXiv:2009.02091v2, https://arxiv.org/abs/2009.02091. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SeparationSystem.Defs
public import PaperLib.Combinatorics.SeparationSystem.Fish
public import Mathlib.Order.Filter.Ultrafilter.Defs

import Mathlib.Order.Filter.Ultrafilter.Cardinality
import Mathlib.SetTheory.Cardinal.Continuum


/-!
# Ultrafilter Cardinality Counterexample to Unguarded Tree-of-Tangles Existence

Disproof under standard Lean axioms showing that tree-of-tangles existence for structurally
submodular separation systems fails when finiteness of the separation system is omitted, via the
$2^{2^{\aleph_0}}$ ultrafilter profiles on $\mathcal{P}(\mathbb{N})$.

## Main declarations

- `Papers.arxiv_2009_02091.isStructurallySubmodular_univ`,
  `Papers.arxiv_2009_02091.ultrafilterProfile`,
  `Papers.arxiv_2009_02091.ultrafilterProfileFamily`,
  `Papers.arxiv_2009_02091.isProfileOn_ultrafilterProfile`,
  `Papers.arxiv_2009_02091.ultrafilterProfile_injective`,
  `Papers.arxiv_2009_02091.not_exists_isNestedSet_distinguishesFamily_ultrafilterProfileFamily`,
  `Papers.arxiv_2009_02091.not_exists_isTreeSet_distinguishesFamily_ultrafilterProfileFamily`,
  `Papers.arxiv_2009_02091.exists_counterexample_isTreeSet_distinguishesFamily_without_finite`.

## Source correspondence

Corresponds to the formalization note for `canonicalsubmodular.tex`,
Section 1:

- Theorem 1: `Papers.arxiv_2009_02091.ultrafilterProfile`,
  `Papers.arxiv_2009_02091.ultrafilterProfileFamily`,
  `Papers.arxiv_2009_02091.not_exists_isNestedSet_distinguishesFamily_ultrafilterProfileFamily`,
  `Papers.arxiv_2009_02091.not_exists_isTreeSet_distinguishesFamily_ultrafilterProfileFamily`,
  `Papers.arxiv_2009_02091.exists_counterexample_isTreeSet_distinguishesFamily_without_finite`.

## Formalization notes

In `canonicalsubmodular.tex`, Section 1 (line 109) quotes Theorem 1
without an explicit finiteness hypothesis on the separation system. On the structurally submodular
universe `Set.univ : Set (Set ℕ)`, the family `ultrafilterProfileFamily` of all `2 ^ (2 ^ ℵ₀)`
ultrafilter profiles admits no distinguishing nested set (hence no distinguishing tree set), since
any such nested set induces an injection from `Ultrafilter ℕ` into `(ℕ × ℕ) → (Set ℕ × Prop)` of
cardinality `2 ^ ℵ₀`.
-/

@[expose] public section

namespace Papers.arxiv_2009_02091

open Separation
open scoped Cardinal

/-- In any separation universe `U`, the full separation system `Set.univ : Set U` is structurally
submodular. -/
@[simp] theorem isStructurallySubmodular_univ {U : Type*} [Lattice U] :
    IsStructurallySubmodular (Set.univ : Set U) := by
  rw [isStructurallySubmodular_iff]
  exact fun _ _ _ _ ↦ Or.inl (Set.mem_univ _)

/-- The profile on `Set.univ : Set (Set ℕ)` associated to an ultrafilter `u : Ultrafilter ℕ`,
consisting of all subsets `A : Set ℕ` whose complement belongs to `u`. -/
def ultrafilterProfile (u : Ultrafilter ℕ) : Set (Set ℕ) :=
  {A : Set ℕ | Aᶜ ∈ u}

theorem ultrafilterProfile_def (u : Ultrafilter ℕ) :
    ultrafilterProfile u = {A : Set ℕ | Aᶜ ∈ u} := rfl

@[simp, grind =] theorem mem_ultrafilterProfile_iff {u : Ultrafilter ℕ} {A : Set ℕ} :
    A ∈ ultrafilterProfile u ↔ Aᶜ ∈ u := Iff.rfl

/-- The family of all ultrafilter profiles on `Set.univ : Set (Set ℕ)`. -/
def ultrafilterProfileFamily : Set (Set (Set ℕ)) :=
  Set.range ultrafilterProfile

theorem ultrafilterProfileFamily_def :
    ultrafilterProfileFamily = Set.range ultrafilterProfile := rfl

@[simp, grind =] theorem mem_ultrafilterProfileFamily_iff {P : Set (Set ℕ)} :
    P ∈ ultrafilterProfileFamily ↔ ∃ u : Ultrafilter ℕ, ultrafilterProfile u = P := Iff.rfl

/-- Every `u : Ultrafilter ℕ` determines a profile `ultrafilterProfile u` on
`Set.univ : Set (Set ℕ)`. -/
theorem isProfileOn_ultrafilterProfile (u : Ultrafilter ℕ) :
    IsProfileOn Set.univ (ultrafilterProfile u) := by
  rw [isProfileOn_iff, isOrientationOn_iff, isConsistent_iff, hasProfileProperty_iff]
  refine ⟨⟨Set.subset_univ _, fun A _ ↦ ?_, fun A _ _ ⟨hA, hinv⟩ ↦ ?_⟩,
    fun A B hA hB hle ↦ ?_, fun A B hA hB hinf ↦ ?_⟩
  · rcases u.mem_or_compl_mem A with hAu | hAcu
    · exact Or.inr (by simpa [mem_ultrafilterProfile_iff] using hAu)
    · exact Or.inl hAcu
  · have hAu : A ∈ u := by simpa [mem_ultrafilterProfile_iff] using hinv
    have hempty : (∅ : Set ℕ) ∈ u := Set.inter_compl_self A ▸ Filter.inter_mem hAu hA
    exact u.empty_notMem hempty
  · have hBu : B ∈ u := Filter.mem_of_superset hA hle
    have hempty : (∅ : Set ℕ) ∈ u := Set.inter_compl_self B ▸ Filter.inter_mem hBu hB
    exact (u.empty_notMem hempty).elim
  · have hAB : Aᶜ ∩ Bᶜ ∈ u := Filter.inter_mem hA hB
    have hABc : (Aᶜ ∩ Bᶜ)ᶜ ∈ u := hinf
    have hempty : (∅ : Set ℕ) ∈ u := Set.inter_compl_self (Aᶜ ∩ Bᶜ) ▸ Filter.inter_mem hAB hABc
    exact u.empty_notMem hempty

/-- The map `ultrafilterProfile` from `Ultrafilter ℕ` to profiles on `Set ℕ` is injective. -/
theorem ultrafilterProfile_injective : Function.Injective ultrafilterProfile := by
  intro u v h
  ext s
  have hs : sᶜ ∈ ultrafilterProfile u ↔ sᶜ ∈ ultrafilterProfile v := by rw [h]
  simpa [mem_ultrafilterProfile_iff] using hs

private lemma subset_of_isChain_of_downwardClosed {α : Type*} {C I₁ I₂ : Set (Set α)}
    (hC : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A)
    (hI₁ : I₁ ⊆ C) (hI₂ : I₂ ⊆ C)
    (hdown₂ : ∀ A ∈ C, ∀ B ∈ I₂, A ⊆ B → A ∈ I₂)
    (hU : ⋃₀ I₁ = ⋃₀ I₂) (hmem : ⋃₀ I₁ ∈ I₁ → ⋃₀ I₂ ∈ I₂) :
    I₁ ⊆ I₂ := by
  intro A hA₁
  have hA_sub : A ⊆ ⋃₀ I₂ := hU ▸ Set.subset_sUnion_of_mem hA₁
  by_cases hEq : A = ⋃₀ I₂
  · rw [hEq]
    exact hmem (hU ▸ hEq ▸ hA₁)
  · have hex : ∃ x ∈ ⋃₀ I₂, x ∉ A := by
      by_contra hall
      push Not at hall
      exact hEq (Set.Subset.antisymm hA_sub hall)
    obtain ⟨x, hxU, hxA⟩ := hex
    obtain ⟨B, hB₂, hxB⟩ := Set.mem_sUnion.mp hxU
    have hnotBA : ¬ B ⊆ A := fun hBA ↦ hxA (hBA hxB)
    have hAB : A ⊆ B := (hC A (hI₁ hA₁) B (hI₂ hB₂)).resolve_right hnotBA
    exact hdown₂ A (hI₁ hA₁) B hB₂ hAB

private lemma eq_of_isChain_of_downwardClosed_of_sUnion_eq {α : Type*} {C I₁ I₂ : Set (Set α)}
    (hC : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A)
    (hI₁ : I₁ ⊆ C) (hI₂ : I₂ ⊆ C)
    (hdown₁ : ∀ A ∈ C, ∀ B ∈ I₁, A ⊆ B → A ∈ I₁)
    (hdown₂ : ∀ A ∈ C, ∀ B ∈ I₂, A ⊆ B → A ∈ I₂)
    (hU : ⋃₀ I₁ = ⋃₀ I₂) (hmem : ⋃₀ I₁ ∈ I₁ ↔ ⋃₀ I₂ ∈ I₂) :
    I₁ = I₂ :=
  Set.Subset.antisymm
    (subset_of_isChain_of_downwardClosed hC hI₁ hI₂ hdown₂ hU hmem.mp)
    (subset_of_isChain_of_downwardClosed hC hI₂ hI₁ hdown₁ hU.symm hmem.mpr)

private lemma isChain_orientedSet_sepSlice {N : Set (UnorientedSep (Set ℕ))} (hN : IsNestedSet N)
    (n m : ℕ) :
    ∀ A ∈ {B ∈ orientedSet N | n ∈ B ∧ m ∉ B},
      ∀ B ∈ {B ∈ orientedSet N | n ∈ B ∧ m ∉ B}, A ⊆ B ∨ B ⊆ A := by
  rintro A ⟨hAN, hnA, hmA⟩ B ⟨hBN, hnB, hmB⟩
  have hnest : (UnorientedSep.mk A).IsNested (UnorientedSep.mk B) :=
    isNestedSet_iff.mp hN (mem_orientedSet_iff.mp hAN) (mem_orientedSet_iff.mp hBN)
  rw [UnorientedSep.isNested_mk_iff, areNested_iff, sepInv_set_eq] at hnest
  rcases hnest with hAB | hABc | hBA | hBcA
  · exact Or.inl hAB
  · exact (hABc hnA hnB).elim
  · exact Or.inr hBA
  · exact (hmA (hBcA hmB)).elim

/-- No nested set of unoriented separations in `Set ℕ` distinguishes the family
`ultrafilterProfileFamily` of all ultrafilter profiles on `Set.univ : Set (Set ℕ)`. -/
theorem not_exists_isNestedSet_distinguishesFamily_ultrafilterProfileFamily :
    ¬ ∃ N : Set (UnorientedSep (Set ℕ)),
      IsNestedSet N ∧ DistinguishesFamily N ultrafilterProfileFamily := by
  rintro ⟨N, hN, hdist⟩
  let L : ℕ → ℕ → Set (Set ℕ) := fun n m ↦ {B ∈ orientedSet N | n ∈ B ∧ m ∉ B}
  let I : Ultrafilter ℕ → ℕ → ℕ → Set (Set ℕ) := fun u n m ↦ ultrafilterProfile u ∩ L n m
  let Φ : Ultrafilter ℕ → (ℕ × ℕ → Set ℕ × Prop) :=
    fun u p ↦ (⋃₀ I u p.1 p.2, ⋃₀ I u p.1 p.2 ∈ I u p.1 p.2)
  have hdown : ∀ (u : Ultrafilter ℕ) (n m : ℕ),
      ∀ A ∈ L n m, ∀ B ∈ I u n m, A ⊆ B → A ∈ I u n m := by
    intro u n m A hAL B hBI hAB
    exact ⟨Filter.mem_of_superset hBI.1 (Set.compl_subset_compl.mpr hAB), hAL⟩
  have hΦ_inj : Function.Injective Φ := by
    intro u v hΦ
    by_contra huv
    have hP_ne : ultrafilterProfile u ≠ ultrafilterProfile v :=
      ultrafilterProfile_injective.ne huv
    obtain ⟨s, hsN, hdist_s⟩ :=
      distinguishesFamily_iff.mp hdist ⟨u, rfl⟩ ⟨v, rfl⟩ hP_ne
    obtain ⟨a, has, hau, hav⟩ :=
      (distinguishes_iff_mem_not_mem (isProfileOn_ultrafilterProfile u).isOrientationOn
        (isProfileOn_ultrafilterProfile v).isOrientationOn).mp hdist_s
    have ha_or : a ∈ orientedSet N :=
      mem_orientedSet_iff.mpr (UnorientedSep.eq_mk_of_mem has ▸ hsN)
    have ha_nonempty : a.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      apply hav
      rw [mem_ultrafilterProfile_iff, Set.compl_empty]
      exact Filter.univ_mem
    have hac_nonempty : aᶜ.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hac_empty
      rw [mem_ultrafilterProfile_iff, hac_empty] at hau
      exact u.empty_notMem hau
    obtain ⟨n, hna⟩ := ha_nonempty
    obtain ⟨m, hma⟩ := hac_nonempty
    have ha_mem_u : a ∈ I u n m := ⟨hau, ha_or, hna, hma⟩
    have hΦ_nm := congrFun hΦ (n, m)
    have hU : ⋃₀ I u n m = ⋃₀ I v n m := congrArg Prod.fst hΦ_nm
    have hmem : ⋃₀ I u n m ∈ I u n m ↔ ⋃₀ I v n m ∈ I v n m :=
      of_eq (congrArg Prod.snd hΦ_nm)
    have hI_eq : I u n m = I v n m :=
      eq_of_isChain_of_downwardClosed_of_sUnion_eq (isChain_orientedSet_sepSlice hN n m)
        Set.inter_subset_right Set.inter_subset_right
        (hdown u n m) (hdown v n m) hU hmem
    rw [hI_eq] at ha_mem_u
    exact hav ha_mem_u.1
  have hle : #(Ultrafilter ℕ) ≤ #(ℕ × ℕ → Set ℕ × Prop) :=
    Cardinal.mk_le_of_injective hΦ_inj
  have hultra : #(Ultrafilter ℕ) = 2 ^ 𝔠 := by
    rw [Cardinal.mk_ultrafilter_of_infinite, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  have hcod : #(ℕ × ℕ → Set ℕ × Prop) = 𝔠 := by
    simp [Cardinal.mk_prod, Cardinal.mk_set]
  rw [hultra, hcod] at hle
  exact (Cardinal.cantor 𝔠).not_ge hle

/-- No tree set of unoriented separations in `Set ℕ` distinguishes the family
`ultrafilterProfileFamily` of all ultrafilter profiles on `Set.univ : Set (Set ℕ)`. -/
theorem not_exists_isTreeSet_distinguishesFamily_ultrafilterProfileFamily :
    ¬ ∃ N : Set (UnorientedSep (Set ℕ)),
      IsTreeSet N ∧ DistinguishesFamily N ultrafilterProfileFamily := by
  rintro ⟨N, hN, hdist⟩
  exact not_exists_isNestedSet_distinguishesFamily_ultrafilterProfileFamily
    ⟨N, hN.isNestedSet, hdist⟩

/-- Unguarded disproof of universal tree-set existence without finiteness: there exist a
separation-closed structurally submodular system `S : Set (Set ℕ)` and a family `Pcal` of profiles
on `S` admitting no tree set `N ⊆ unorientedSet S` that distinguishes `Pcal`. -/
theorem exists_counterexample_isTreeSet_distinguishesFamily_without_finite :
    ∃ (S : Set (Set ℕ)) (Pcal : Set (Set (Set ℕ))),
      IsSepClosed S ∧ IsStructurallySubmodular S ∧ (∀ P ∈ Pcal, IsProfileOn S P) ∧
        ¬ ∃ N ⊆ unorientedSet S, IsTreeSet N ∧ DistinguishesFamily N Pcal := by
  refine ⟨Set.univ, ultrafilterProfileFamily, isSepClosed_univ, isStructurallySubmodular_univ,
    ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact isProfileOn_ultrafilterProfile u
  · rintro ⟨N, -, hN, hdist⟩
    exact not_exists_isTreeSet_distinguishesFamily_ultrafilterProfileFamily ⟨N, hN, hdist⟩

end Papers.arxiv_2009_02091
