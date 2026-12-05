module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The Elser nuclei sum
   revisited", arXiv:2009.11527 (v9), https://arxiv.org/abs/2009.11527v9, DOI:
   https://doi.org/10.46298/dmtcs.7012. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.GraphConvexity.Antimatroid
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Papers.arxiv_2009_11527.Defs
public import Papers.arxiv_2009_11527.ElserSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abstract Shade Maps, Alternative Axioms, Duality, and Examples (`arXiv:2009.11527v9`)

This module formalizes Subsections 4.1 and 4.2 of Darij Grinberg, *The Elser nuclei sum
revisited* (`arXiv:2009.11527v9`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_11527.elser_shadeMap_not_subset_finsum`,
  `Papers.arxiv_2009_11527.elser_shadeMap_subset_sum`,
  `Papers.arxiv_2009_11527.elser_shadeMap_subset_finsum`,
  `Papers.arxiv_2009_11527.ncard_even_shade_subset_eq_odd`,
  `Papers.arxiv_2009_11527.even_ncard_shade_subset`: abstract shade-map alternating-sum
  cancellation and parity corollaries.
- `Papers.arxiv_2009_11527.IsWeakShadeMap`, `Papers.arxiv_2009_11527.SatisfiesAxiom3`,
  `Papers.arxiv_2009_11527.isShadeMap_iff_isWeakShadeMap`,
  `Papers.arxiv_2009_11527.isShadeMap_iff_satisfiesAxiom3`: equivalent axiom systems for
  shade maps.
- `Papers.arxiv_2009_11527.dualShade_isInclusionReversing_iff`,
  `Papers.arxiv_2009_11527.dualShade_isShadeMap_iff`,
  `Papers.arxiv_2009_11527.nonMonotoneShade`: monotonicity duality and an explicit shade map on
  `Fin 3` that is neither inclusion-preserving nor inclusion-reversing.
- `Papers.arxiv_2009_11527.posetStrictDownset`, `Papers.arxiv_2009_11527.posetLowerShade`,
  `Papers.arxiv_2009_11527.affineConvexShade`: inclusion-reversing shade maps from strict
  downsets in preorders/posets and nontrivial convex combinations in real affine spaces.
- `Papers.arxiv_2009_11527.IsNontrivialConicComb`, `Papers.arxiv_2009_11527.conicShade`,
  `Papers.arxiv_2009_11527.not_isShadeMap_conicShade_pair`,
  `Papers.arxiv_2009_11527.finsum_conicShade_pair_ne_zero`: conic combination shade satisfying
  Axiom 1 unconditionally while violating Axiom 2 and alternating-sum cancellation on `{1, 2}`.

## Source correspondence

- `elsersum-journal.tex` (`thm.elser.genE0`):
  `elser_shadeMap_not_subset_sum`, `elser_shadeMap_not_subset_finsum`,
  `elser_shadeMap_subset_sum`, `elser_shadeMap_subset_finsum`, `ncard_even_shade_subset_eq_odd`,
  `even_ncard_shade_subset`.
- `elsersum-journal.tex` (`prop.Shade.shade-2`,
  `prop.Shade.shade-3`): `IsWeakShadeMap`, `isShadeMap_iff_isWeakShadeMap`, `SatisfiesAxiom3`,
  `isShadeMap_iff_satisfiesAxiom3`.
- `elsersum-journal.tex` (`prop.Shade.dual` and Section 4.1
  remark): `dualShade_isInclusionReversing_iff`, `dualShade_isInclusionPreserving_iff`,
  `dualShade_isShadeMap_iff`, `nonMonotoneShade`, `isShadeMap_nonMonotoneShade`,
  `not_isInclusionPreserving_nonMonotoneShade`, `not_isInclusionReversing_nonMonotoneShade`.
- `elsersum-journal.tex` (`exa.shade.low`, `exa.shade.convex`,
  `exa.shade.cone`): `posetStrictDownset`, `posetLowerShade`, `isShadeMap_posetLowerShade`,
  `posetLowerShade_eq_antimatroid_shade`, `affineConvexShade`, `isShadeMap_affineConvexShade`,
  `IsNontrivialConicComb`, `conicShade`, `conicShade_union_singleton_of_notMem`,
  `not_isShadeMap_conicShade_pair`.
-/

public section

namespace Papers.arxiv_2009_11527

/-! ### Abstract shade-map alternating sums and parity corollaries -/

section AbstractShadeSums

variable {E : Type*}

private lemma finsum_neg_one_pow_ncard_eq_even_sub_odd {𝒮 : Set (Set E)} (h𝒮 : 𝒮.Finite) :
    ∑ᶠ F ∈ 𝒮, (-1 : ℤ) ^ F.ncard =
      ({F ∈ 𝒮 | Even F.ncard}.ncard : ℤ) - ({F ∈ 𝒮 | Odd F.ncard}.ncard : ℤ) := by
  classical
  have hE : {F ∈ 𝒮 | Even F.ncard}.Finite := h𝒮.subset fun _ h ↦ h.1
  have hO : {F ∈ 𝒮 | Odd F.ncard}.Finite := h𝒮.subset fun _ h ↦ h.1
  have hdisj : Disjoint hE.toFinset hO.toFinset := by
    rw [Finset.disjoint_left]
    intro F h₁ h₂
    exact (Nat.not_odd_iff_even.mpr (hE.mem_toFinset.mp h₁).2) (hO.mem_toFinset.mp h₂).2
  have hunion : hE.toFinset ∪ hO.toFinset = h𝒮.toFinset := by
    ext F; simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hF ↦ (Nat.even_or_odd F.ncard).imp (fun he ↦ ⟨hF, he⟩) (fun ho ↦ ⟨hF, ho⟩)⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ h𝒮, ← hunion, Finset.sum_union hdisj]
  have hsumE : ∑ F ∈ hE.toFinset, (-1 : ℤ) ^ F.ncard = ({F ∈ 𝒮 | Even F.ncard}.ncard : ℤ) := by
    have hcongr : ∑ F ∈ hE.toFinset, (-1 : ℤ) ^ F.ncard = ∑ _ ∈ hE.toFinset, (1 : ℤ) :=
      Finset.sum_congr rfl fun F hF ↦ (hE.mem_toFinset.mp hF).2.neg_one_pow
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hE]
  have hsumO : ∑ F ∈ hO.toFinset, (-1 : ℤ) ^ F.ncard = -({F ∈ 𝒮 | Odd F.ncard}.ncard : ℤ) := by
    have hcongr : ∑ F ∈ hO.toFinset, (-1 : ℤ) ^ F.ncard = ∑ _ ∈ hO.toFinset, (-1 : ℤ) :=
      Finset.sum_congr rfl fun F hF ↦ (hO.mem_toFinset.mp hF).2.neg_one_pow
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_neg_one, Set.ncard_eq_toFinset_card _ hO]
  rw [hsumE, hsumO, sub_eq_add_neg]

private lemma even_ncard_of_finsum_eq_zero {𝒮 : Set (Set E)} (h𝒮 : 𝒮.Finite)
    (hzero : ∑ᶠ F ∈ 𝒮, (-1 : ℤ) ^ F.ncard = 0) :
    {F ∈ 𝒮 | Even F.ncard}.ncard = {F ∈ 𝒮 | Odd F.ncard}.ncard ∧ Even 𝒮.ncard := by
  rw [finsum_neg_one_pow_ncard_eq_even_sub_odd h𝒮, sub_eq_zero] at hzero
  have heq : {F ∈ 𝒮 | Even F.ncard}.ncard = {F ∈ 𝒮 | Odd F.ncard}.ncard := Int.ofNat.inj hzero
  have hE_fin : {F ∈ 𝒮 | Even F.ncard}.Finite := h𝒮.subset fun _ h ↦ h.1
  have hO_fin : {F ∈ 𝒮 | Odd F.ncard}.Finite := h𝒮.subset fun _ h ↦ h.1
  have hdisj : Disjoint {F ∈ 𝒮 | Even F.ncard} {F ∈ 𝒮 | Odd F.ncard} :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (Nat.not_odd_iff_even.mpr h₁.2) h₂.2
  have hunion : {F ∈ 𝒮 | Even F.ncard} ∪ {F ∈ 𝒮 | Odd F.ncard} = 𝒮 := by
    ext F; simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hF ↦ (Nat.even_or_odd F.ncard).imp (fun he ↦ ⟨hF, he⟩) (fun ho ↦ ⟨hF, ho⟩)⟩
  refine ⟨heq, ?_⟩
  rw [← hunion, Set.ncard_union_eq hdisj hE_fin hO_fin, heq]
  exact ⟨_, rfl⟩

/-- `toFinset` alternating-sum cancellation over `{F : Set E | ¬ G ⊆ Shade F}` for any shade
map on a finite type `E` (without requiring `E` to be nonempty). -/
theorem elser_shadeMap_not_subset_sum [Finite E] {Shade : Set E → Set E} (hS : IsShadeMap Shade)
    (G : Set E) (h𝒜 : {F : Set E | ¬ G ⊆ Shade F}.Finite := Set.toFinite _) :
    ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 := by
  have h𝒜' : {F : Set E | F ⊆ Set.univ ∧ ¬ G ⊆ Shade F}.Finite := Set.toFinite _
  have hto : h𝒜.toFinset = h𝒜'.toFinset := by
    ext F; simp
  rw [hto]
  exact sum_toFinset_not_subset_shade_eq_zero Set.finite_univ (Set.subset_univ G)
    (fun _ _ _ _ hu ↦ ⟨hS.union_singleton hu, hS.sdiff_singleton hu⟩) h𝒜'

/-- Alternating `finsum` cancellation over `{F : Set E | ¬ G ⊆ Shade F}` for any shade map on a
finite type `E` (without requiring `E` to be nonempty). -/
theorem elser_shadeMap_not_subset_finsum [Finite E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (G : Set E) :
    ∑ᶠ F ∈ {F : Set E | ¬ G ⊆ Shade F}, (-1 : ℤ) ^ F.ncard = 0 := by
  have hEq : {F : Set E | ¬ G ⊆ Shade F} = {F : Set E | F ⊆ Set.univ ∧ ¬ G ⊆ Shade F} := by
    ext F; simp
  rw [hEq]
  exact finsum_not_subset_shade_eq_zero Set.finite_univ (Set.subset_univ G)
    fun _ _ _ _ hu ↦ ⟨hS.union_singleton hu, hS.sdiff_singleton hu⟩

/-- Complement-family form of `elser_shadeMap_not_subset_finsum`. -/
theorem elser_shadeMap_subset_compl_finsum [Finite E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (G : Set E) :
    ∑ᶠ F ∈ ({F : Set E | G ⊆ Shade F}ᶜ), (-1 : ℤ) ^ F.ncard = 0 :=
  elser_shadeMap_not_subset_finsum hS G

/-- `toFinset` form of Elser's alternating-sum cancellation for an abstract shade map on a finite
nonempty type `E`. -/
theorem elser_shadeMap_subset_sum [Finite E] [Nonempty E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (G : Set E)
    (h𝒜 : {F : Set E | G ⊆ Shade F}.Finite := Set.toFinite _) :
    ∑ F ∈ h𝒜.toFinset, (-1 : ℤ) ^ F.ncard = 0 := by
  have h𝒜' : {F : Set E | F ⊆ Set.univ ∧ G ⊆ Shade F}.Finite := Set.toFinite _
  have hto : h𝒜.toFinset = h𝒜'.toFinset := by
    ext F; simp
  rw [hto]
  exact sum_toFinset_subset_shade_eq_zero Set.finite_univ Set.univ_nonempty (Set.subset_univ G)
    (fun _ _ _ _ hu ↦ ⟨hS.union_singleton hu, hS.sdiff_singleton hu⟩) h𝒜'

/-- For any finite nonempty type `E`, any shade map `Shade : Set E → Set E`, and any subset
`G : Set E`, the alternating sum `∑ᶠ F ∈ {F | G ⊆ Shade F}, (-1) ^ F.ncard` vanishes. -/
theorem elser_shadeMap_subset_finsum [Finite E] [Nonempty E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (G : Set E) :
    ∑ᶠ F ∈ {F : Set E | G ⊆ Shade F}, (-1 : ℤ) ^ F.ncard = 0 := by
  have hEq : {F : Set E | G ⊆ Shade F} = {F : Set E | F ⊆ Set.univ ∧ G ⊆ Shade F} := by
    ext F; simp
  rw [hEq]
  exact finsum_subset_shade_eq_zero Set.finite_univ Set.univ_nonempty (Set.subset_univ G)
    fun _ _ _ _ hu ↦ ⟨hS.union_singleton hu, hS.sdiff_singleton hu⟩

/-- Parity equinumerosity for `{F : Set E | ¬ G ⊆ Shade F}` on any finite type `E`. -/
theorem ncard_even_shade_not_subset_eq_odd [Finite E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (G : Set E) :
    {F : Set E | ¬ G ⊆ Shade F ∧ Even F.ncard}.ncard =
      {F : Set E | ¬ G ⊆ Shade F ∧ Odd F.ncard}.ncard :=
  (even_ncard_of_finsum_eq_zero (Set.toFinite _)
    (elser_shadeMap_not_subset_finsum hS G)).1

/-- The number of subsets `F : Set E` failing `G ⊆ Shade F` is even on any finite type `E`. -/
theorem even_ncard_shade_not_subset [Finite E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (G : Set E) : Even {F : Set E | ¬ G ⊆ Shade F}.ncard :=
  (even_ncard_of_finsum_eq_zero (Set.toFinite _)
    (elser_shadeMap_not_subset_finsum hS G)).2

/-- For any shade map on a finite nonempty type `E`, there are equally many even-sized and
odd-sized subsets `F` satisfying `G ⊆ Shade F`. -/
theorem ncard_even_shade_subset_eq_odd [Finite E] [Nonempty E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (G : Set E) :
    {F : Set E | G ⊆ Shade F ∧ Even F.ncard}.ncard =
      {F : Set E | G ⊆ Shade F ∧ Odd F.ncard}.ncard :=
  (even_ncard_of_finsum_eq_zero (Set.toFinite _) (elser_shadeMap_subset_finsum hS G)).1

/-- For any shade map on a finite nonempty type `E`, the number of subsets `F` satisfying
`G ⊆ Shade F` is even. -/
theorem even_ncard_shade_subset [Finite E] [Nonempty E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) (G : Set E) : Even {F : Set E | G ⊆ Shade F}.ncard :=
  (even_ncard_of_finsum_eq_zero (Set.toFinite _) (elser_shadeMap_subset_finsum hS G)).2

end AbstractShadeSums

/-! ### Alternative axioms, duality, and non-monotone / non-antitone witness -/

section AlternativeAxioms

variable {E : Type*}

/-- Weakened shade-map axioms (Axiom 1' and Axiom 2'): toggling any `u ∉ Shade F` into or out of
`F` can only shrink `Shade F`. -/
def IsWeakShadeMap (Shade : Set E → Set E) : Prop :=
  (∀ F : Set E, ∀ u ∉ Shade F, Shade (F ∪ {u}) ⊆ Shade F) ∧
    (∀ F : Set E, ∀ u ∉ Shade F, Shade (F \ {u}) ⊆ Shade F)

theorem isWeakShadeMap_def (Shade : Set E → Set E) :
    IsWeakShadeMap Shade ↔ (∀ F : Set E, ∀ u ∉ Shade F, Shade (F ∪ {u}) ⊆ Shade F) ∧
      (∀ F : Set E, ∀ u ∉ Shade F, Shade (F \ {u}) ⊆ Shade F) := Iff.rfl

theorem isWeakShadeMap_iff {Shade : Set E → Set E} :
    IsWeakShadeMap Shade ↔ (∀ F : Set E, ∀ u ∉ Shade F, Shade (F ∪ {u}) ⊆ Shade F) ∧
      (∀ F : Set E, ∀ u ∉ Shade F, Shade (F \ {u}) ⊆ Shade F) := Iff.rfl

/-- A map `Shade : Set E → Set E` is a shade map if and only if it satisfies the weakened
inclusion axioms `IsWeakShadeMap`. -/
theorem isShadeMap_iff_isWeakShadeMap {Shade : Set E → Set E} :
    IsShadeMap Shade ↔ IsWeakShadeMap Shade := by
  rw [isShadeMap_iff, isWeakShadeMap_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun F u hu ↦ (h1 F u hu).subset, fun F u hu ↦ (h2 F u hu).subset⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun F u hu ↦ ?_, fun F u hu ↦ ?_⟩⟩
  · refine Set.Subset.antisymm (h1 F u hu) ?_
    by_cases huF : u ∈ F
    · rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr huF)]
    · have hu_union : u ∉ Shade (F ∪ {u}) := fun h ↦ hu (h1 F u hu h)
      have hsub : (F ∪ {u}) \ {u} = F := by
        ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne,
          fun hxF ↦ ⟨Or.inl hxF, fun hxu ↦ huF (hxu ▸ hxF)⟩⟩
      simpa only [hsub] using h2 (F ∪ {u}) u hu_union
  · refine Set.Subset.antisymm (h2 F u hu) ?_
    by_cases huF : u ∈ F
    · have hu_diff : u ∉ Shade (F \ {u}) := fun h ↦ hu (h2 F u hu h)
      have hsup : (F \ {u}) ∪ {u} = F := by
        rw [Set.sdiff_union_self]
        exact Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr huF)
      simpa only [hsup] using h1 (F \ {u}) u hu_diff
    · have hdiff : F \ {u} = F := by
        ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨And.left, fun hxF ↦ ⟨hxF, fun hxu ↦ huF (hxu ▸ hxF)⟩⟩
      rw [hdiff]

/-- Combined shade-map axiom (Axiom 3): for every `F : Set E` and `u ∉ F`, either
`Shade F = Shade (F ∪ {u})` or `u ∈ Shade F ∩ Shade (F ∪ {u})`. -/
def SatisfiesAxiom3 (Shade : Set E → Set E) : Prop :=
  ∀ F : Set E, ∀ u ∉ F, Shade F = Shade (F ∪ {u}) ∨ u ∈ Shade F ∩ Shade (F ∪ {u})

theorem satisfiesAxiom3_def (Shade : Set E → Set E) :
    SatisfiesAxiom3 Shade ↔
      ∀ F : Set E, ∀ u ∉ F, Shade F = Shade (F ∪ {u}) ∨ u ∈ Shade F ∩ Shade (F ∪ {u}) :=
  Iff.rfl

theorem satisfiesAxiom3_iff {Shade : Set E → Set E} :
    SatisfiesAxiom3 Shade ↔
      ∀ F : Set E, ∀ u ∉ F, Shade F = Shade (F ∪ {u}) ∨ u ∈ Shade F ∩ Shade (F ∪ {u}) :=
  Iff.rfl

/-- A map `Shade : Set E → Set E` is a shade map if and only if it satisfies Axiom 3. -/
theorem isShadeMap_iff_satisfiesAxiom3 {Shade : Set E → Set E} :
    IsShadeMap Shade ↔ SatisfiesAxiom3 Shade := by
  rw [isShadeMap_iff, satisfiesAxiom3_iff]
  constructor
  · rintro ⟨h1, h2⟩ F u huF
    by_cases hu : u ∈ Shade F
    · by_cases hu' : u ∈ Shade (F ∪ {u})
      · exact Or.inr ⟨hu, hu'⟩
      · have hsub : (F ∪ {u}) \ {u} = F := by
          ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
          exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne,
            fun hxF ↦ ⟨Or.inl hxF, fun hxu ↦ huF (hxu ▸ hxF)⟩⟩
        have hEq := h2 (F ∪ {u}) u hu'
        rw [hsub] at hEq
        exact Or.inl hEq
    · exact Or.inl (h1 F u hu).symm
  · intro h3
    refine ⟨fun F u hu ↦ ?_, fun F u hu ↦ ?_⟩
    · by_cases huF : u ∈ F
      · rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr huF)]
      · rcases h3 F u huF with hEq | ⟨hu', _⟩
        · exact hEq.symm
        · exact (hu hu').elim
    · by_cases huF : u ∈ F
      · have hu_diff : u ∉ F \ {u} := fun h ↦ h.2 rfl
        have hsup : (F \ {u}) ∪ {u} = F := by
          rw [Set.sdiff_union_self]
          exact Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr huF)
        rcases h3 (F \ {u}) u hu_diff with hEq | ⟨_, hu'⟩
        · rwa [hsup] at hEq
        · rw [hsup] at hu'; exact (hu hu').elim
      · have hdiff : F \ {u} = F := by
          ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨And.left, fun hxF ↦ ⟨hxF, fun hxu ↦ huF (hxu ▸ hxF)⟩⟩
        rw [hdiff]

/-- `Shade` is inclusion-preserving iff `dualShade Shade` is inclusion-reversing. -/
theorem dualShade_isInclusionReversing_iff {Shade : Set E → Set E} :
    IsInclusionPreserving Shade ↔ IsInclusionReversing (dualShade Shade) :=
  isInclusionPreserving_iff_isInclusionReversing_dualShade

/-- `Shade` is inclusion-reversing iff `dualShade Shade` is inclusion-preserving. -/
theorem dualShade_isInclusionPreserving_iff {Shade : Set E → Set E} :
    IsInclusionReversing Shade ↔ IsInclusionPreserving (dualShade Shade) := by
  have h := isInclusionPreserving_iff_isInclusionReversing_dualShade (Shade := dualShade Shade)
  rw [dualShade_dualShade] at h
  exact h.symm

/-- `Shade` is a shade map iff `dualShade Shade` is a shade map. -/
theorem dualShade_isShadeMap_iff {Shade : Set E → Set E} :
    IsShadeMap Shade ↔ IsShadeMap (dualShade Shade) :=
  isShadeMap_iff_isShadeMap_dualShade

/-- Explicit map `Set (Fin 3) → Set (Fin 3)` sending `∅, {0}` to `{1, 2}`, `{0, 1}, {0, 1, 2}`
to `{0, 1}`, and all remaining subsets to `Set.univ`. -/
def nonMonotoneShade (F : Set (Fin 3)) : Set (Fin 3) :=
  {e : Fin 3 | ((1 : Fin 3) ∉ F ∧ (2 : Fin 3) ∉ F → e ∈ ({1, 2} : Set (Fin 3))) ∧
    ((0 : Fin 3) ∈ F ∧ (1 : Fin 3) ∈ F → e ∈ ({0, 1} : Set (Fin 3)))}

theorem nonMonotoneShade_def :
    nonMonotoneShade = fun F : Set (Fin 3) ↦
      {e : Fin 3 | ((1 : Fin 3) ∉ F ∧ (2 : Fin 3) ∉ F → e ∈ ({1, 2} : Set (Fin 3))) ∧
        ((0 : Fin 3) ∈ F ∧ (1 : Fin 3) ∈ F → e ∈ ({0, 1} : Set (Fin 3)))} := by rfl

theorem mem_nonMonotoneShade_iff {F : Set (Fin 3)} {e : Fin 3} :
    e ∈ nonMonotoneShade F ↔
      (((1 : Fin 3) ∉ F ∧ (2 : Fin 3) ∉ F → e = 1 ∨ e = 2) ∧
        ((0 : Fin 3) ∈ F ∧ (1 : Fin 3) ∈ F → e = 0 ∨ e = 1)) := by
  rw [nonMonotoneShade_def]
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- `nonMonotoneShade` is a shade map on `Fin 3`. -/
theorem isShadeMap_nonMonotoneShade : IsShadeMap nonMonotoneShade := by
  rw [isShadeMap_iff]
  refine ⟨fun F u hu ↦ ?_, fun F u hu ↦ ?_⟩ <;>
    · rw [mem_nonMonotoneShade_iff] at hu
      fin_cases u
      · have h12 : (1 : Fin 3) ∉ F ∧ (2 : Fin 3) ∉ F := by
          by_contra h
          exact hu ⟨fun h' ↦ (h h').elim, fun _ ↦ Or.inl rfl⟩
        have h01 : (0 : Fin 3) ≠ 1 := by decide
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        ext e; simp [mem_nonMonotoneShade_iff, h12.1, h12.2, h01.symm, h02.symm]
      · exact (hu ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr rfl⟩).elim
      · have h01 : (0 : Fin 3) ∈ F ∧ (1 : Fin 3) ∈ F := by
          by_contra h
          exact hu ⟨fun _ ↦ Or.inr rfl, fun h' ↦ (h h').elim⟩
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        ext e; simp [mem_nonMonotoneShade_iff, h01.1, h01.2, h20.symm, h21.symm]

/-- `nonMonotoneShade` is not inclusion-preserving (witnessed by `{1} ⊆ {0, 1}`). -/
theorem not_isInclusionPreserving_nonMonotoneShade :
    ¬ IsInclusionPreserving nonMonotoneShade := by
  rw [isInclusionPreserving_def]
  intro h
  have hsub : ({1} : Set (Fin 3)) ⊆ {0, 1} := Set.singleton_subset_iff.mpr (Or.inr rfl)
  have h2 : (2 : Fin 3) ∈ nonMonotoneShade {1} := by simp [mem_nonMonotoneShade_iff]
  have h2' := h hsub h2
  simp [mem_nonMonotoneShade_iff] at h2'

/-- `nonMonotoneShade` is not inclusion-reversing (witnessed by `∅ ⊆ {1}`). -/
theorem not_isInclusionReversing_nonMonotoneShade :
    ¬ IsInclusionReversing nonMonotoneShade := by
  rw [isInclusionReversing_def]
  intro h
  have h2 : (0 : Fin 3) ∈ nonMonotoneShade {1} := by simp [mem_nonMonotoneShade_iff]
  have h2' := h (Set.empty_subset {1}) h2
  simp [mem_nonMonotoneShade_iff] at h2'

/-- There exists a shade map on a finite type (`Fin 3`) that is neither inclusion-preserving nor
inclusion-reversing. -/
theorem exists_shadeMap_not_inclusionPreserving_not_inclusionReversing :
    ∃ Shade : Set (Fin 3) → Set (Fin 3),
      IsShadeMap Shade ∧ ¬ IsInclusionPreserving Shade ∧ ¬ IsInclusionReversing Shade :=
  ⟨nonMonotoneShade, isShadeMap_nonMonotoneShade,
    not_isInclusionPreserving_nonMonotoneShade, not_isInclusionReversing_nonMonotoneShade⟩

end AlternativeAxioms

/-! ### Poset lower shade and affine convex-combination shade -/

section ShadeExamples

/-- The strict downset `F_↓ = {e | ∃ f ∈ F, e < f}` of `F : Set E` in a preorder `E`. -/
def posetStrictDownset {E : Type*} [Preorder E] (F : Set E) : Set E :=
  {e : E | ∃ f ∈ F, e < f}

theorem posetStrictDownset_def {E : Type*} [Preorder E] (F : Set E) :
    posetStrictDownset F = {e : E | ∃ f ∈ F, e < f} := by rfl

theorem mem_posetStrictDownset_iff {E : Type*} [Preorder E]
    {F : Set E} {e : E} : e ∈ posetStrictDownset F ↔ ∃ f ∈ F, e < f := Iff.rfl

/-- The poset lower shade `posetLowerShade F = E \ F_↓` in any preorder `E`. -/
def posetLowerShade {E : Type*} [Preorder E] (F : Set E) : Set E :=
  (posetStrictDownset F)ᶜ

theorem posetLowerShade_def {E : Type*} [Preorder E] (F : Set E) :
    posetLowerShade F = {e : E | ¬ ∃ f ∈ F, e < f} := by rfl

theorem mem_posetLowerShade_iff {E : Type*} [Preorder E]
    {F : Set E} {e : E} : e ∈ posetLowerShade F ↔ ∀ f ∈ F, ¬ e < f := by
  rw [posetLowerShade_def]; simp

/-- `posetLowerShade` is inclusion-reversing on every preorder `E`. -/
theorem isInclusionReversing_posetLowerShade {E : Type*} [Preorder E] :
    IsInclusionReversing (posetLowerShade : Set E → Set E) := by
  rw [isInclusionReversing_def]
  intro A B hAB e heB
  rw [mem_posetLowerShade_iff] at heB ⊢
  exact fun f hfA ↦ heB f (hAB hfA)

/-- `posetLowerShade` is a shade map on every preorder `E` (hence on every poset). -/
theorem isShadeMap_posetLowerShade {E : Type*} [Preorder E] :
    IsShadeMap (posetLowerShade : Set E → Set E) := by
  rw [isShadeMap_iff]
  have hrev := (isInclusionReversing_def (posetLowerShade : Set E → Set E)).mp
    isInclusionReversing_posetLowerShade
  refine ⟨fun F u hu ↦ Set.Subset.antisymm (hrev Set.subset_union_left) (fun e he ↦ ?_),
    fun F u hu ↦ Set.Subset.antisymm (fun e he ↦ ?_) (hrev Set.sdiff_subset)⟩
  · rw [mem_posetLowerShade_iff] at hu he ⊢
    push Not at hu
    rcases hu with ⟨f, hfF, huf⟩
    intro g hg
    rcases hg with hgF | rfl
    · exact he g hgF
    · exact fun heu ↦ he f hfF (heu.trans huf)
  · rw [mem_posetLowerShade_iff] at hu he ⊢
    push Not at hu
    rcases hu with ⟨f, hfF, huf⟩
    have hfu : f ≠ u := fun hEq ↦ lt_irrefl u (hEq ▸ huf)
    intro g hg
    by_cases hgu : g = u
    · subst hgu; exact fun heu ↦ he f ⟨hfF, hfu⟩ (heu.trans huf)
    · exact he g ⟨hg, hgu⟩

/-- In a partial order `E`, `posetLowerShade F` coincides with the antimatroid shade associated to
`Set.downsetClosure`. -/
theorem posetLowerShade_eq_antimatroid_shade {E : Type*} [PartialOrder E] (F : Set E) :
    posetLowerShade F = {e : E | e ∉ Set.downsetClosure (F \ {e})} := by
  ext e
  simp only [mem_posetLowerShade_iff, Set.mem_ofPred_eq, Set.mem_downsetClosure_iff,
    Set.mem_sdiff, Set.mem_singleton_iff]
  push Not
  refine ⟨fun h f ⟨hf, hne⟩ hle ↦ (lt_or_eq_of_le hle).elim (h f hf) (fun heq ↦ hne heq.symm),
    fun h f hf hlt ↦ h f ⟨hf, hlt.ne'⟩ hlt.le⟩

private lemma isInclusionReversing_antimatroid_shade {E : Type*} {τ : Set E → Set E}
    (hτ : Set.IsQuasiClosureOp τ) :
    IsInclusionReversing (fun F : Set E ↦ {e : E | e ∉ τ (F \ {e})}) := by
  rw [isInclusionReversing_def]
  intro A B hAB e heB heA
  exact heB (hτ.mono (Set.sdiff_subset_sdiff_left hAB) heA)

private lemma isShadeMap_antimatroid_shade {E : Type*} {τ : Set E → Set E}
    (hτ : Set.IsQuasiClosureOp τ) (ha : Set.IsAntimatroidal τ) :
    IsShadeMap (fun F : Set E ↦ {e : E | e ∉ τ (F \ {e})}) := by
  rw [isShadeMap_iff]
  have hrev := (isInclusionReversing_def _).mp (isInclusionReversing_antimatroid_shade hτ)
  refine ⟨fun F u hu ↦ Set.Subset.antisymm (hrev Set.subset_union_left) (fun e he ↦ ?_),
    fun F u hu ↦ Set.Subset.antisymm (fun e he ↦ ?_) (hrev Set.sdiff_subset)⟩
  · have hu' : u ∈ τ (F \ {u}) := by simpa using hu
    have he' : e ∉ τ (F \ {e}) := he
    intro he_ins
    by_cases heu : e = u
    · subst heu; exact he' hu'
    · have hsub1 : (F ∪ {u}) \ {e} = insert u (F \ {e}) := by
        ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
        exact ⟨fun ⟨hx, hxe⟩ ↦ hx.elim (fun hxF ↦ Or.inr ⟨hxF, hxe⟩) Or.inl,
          fun h ↦ h.elim (fun hxu ↦ ⟨Or.inr hxu, hxu ▸ Ne.symm heu⟩)
            fun ⟨hxF, hxe⟩ ↦ ⟨Or.inl hxF, hxe⟩⟩
      have hsub2 : F \ {u} ⊆ insert e (F \ {e}) := by
        intro x ⟨hxF, hxu⟩
        by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr ⟨hxF, hxe⟩
      rw [hsub1] at he_ins
      exact he' (hτ.mem_of_mem_insert_of_mem_insert ha heu (hτ.mono hsub2 hu') he_ins)
  · have hu' : u ∈ τ (F \ {u}) := by simpa using hu
    have he' : e ∉ τ ((F \ {u}) \ {e}) := he
    intro he_F
    by_cases huF : u ∈ F
    · by_cases heu : e = u
      · subst heu
        have hsub : (F \ {e}) \ {e} = F \ {e} := by ext x; simp
        rw [hsub] at he'; exact he' hu'
      · have hsub1 : F \ {e} = insert u ((F \ {u}) \ {e}) := by
          ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
          exact ⟨fun ⟨hxF, hxe⟩ ↦ by by_cases hxu : x = u <;> simp [hxF, hxe, hxu],
            fun h ↦ h.elim (fun hxu ↦ ⟨hxu ▸ huF, hxu ▸ Ne.symm heu⟩)
              fun ⟨⟨hxF, _⟩, hxe⟩ ↦ ⟨hxF, hxe⟩⟩
        have hsub2 : F \ {u} ⊆ insert e ((F \ {u}) \ {e}) := by
          intro x ⟨hxF, hxu⟩
          by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr ⟨⟨hxF, hxu⟩, hxe⟩
        rw [hsub1] at he_F
        exact he' (hτ.mem_of_mem_insert_of_mem_insert ha heu (hτ.mono hsub2 hu') he_F)
    · have hdiff : F \ {u} = F := by
        ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨And.left, fun hxF ↦ ⟨hxF, fun hxu ↦ huF (hxu ▸ hxF)⟩⟩
      rw [hdiff] at he'
      exact he' he_F

/-- The affine convex-combination shade on a finite point configuration `E : Set A` in a real
affine space `A`, mapping `F : Set ↥E` to all `e : ↥E` that are not nontrivial convex
combinations of `F`. -/
def affineConvexShade {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    (E : Set A) [Finite E] (F : Set ↥E) : Set ↥E :=
  {e : ↥E | ¬ AffineSpace.IsNontrivialConvexCombination (Subtype.val '' F).toFinite.toFinset e.1}

theorem affineConvexShade_def {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    (E : Set A) [Finite E] (F : Set ↥E) :
    affineConvexShade E F =
      {e : ↥E | ¬ AffineSpace.IsNontrivialConvexCombination
        (Subtype.val '' F).toFinite.toFinset e.1} := by rfl

@[simp, grind =] theorem mem_affineConvexShade_iff {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] {E : Set A} [Finite E] {F : Set ↥E} {e : ↥E} :
    e ∈ affineConvexShade E F ↔
      ¬ AffineSpace.IsNontrivialConvexCombination (Subtype.val '' F).toFinite.toFinset e.1 :=
  Iff.rfl

/-- `affineConvexShade E F` coincides with the antimatroid shade of single-finset convex
combinations on `E`. -/
theorem affineConvexShade_eq_antimatroid_shade {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] (E : Set A) [Finite E] (F : Set ↥E) :
    affineConvexShade E F =
      {e : ↥E | ¬ AffineSpace.IsConvexCombination
        (Subtype.val '' (F \ {e})).toFinite.toFinset e.1} := by
  classical
  ext e
  rw [mem_affineConvexShade_iff, Set.mem_ofPred_eq,
    AffineSpace.isNontrivialConvexCombination_iff_erase]
  have hfin : (Subtype.val '' F).toFinite.toFinset.erase e.1 =
      (Subtype.val '' (F \ {e})).toFinite.toFinset := by
    ext x
    simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hne, a, haF, rfl⟩
      exact ⟨a, ⟨haF, fun hEq ↦ hne (congrArg Subtype.val hEq)⟩, rfl⟩
    · rintro ⟨a, ⟨haF, hae⟩, rfl⟩
      exact ⟨fun hEq ↦ hae (Subtype.ext hEq), a, haF, rfl⟩
  rw [hfin]

/-- Characterization of `affineConvexShade E F` via `AffineSpace.convexHullSet`. -/
theorem affineConvexShade_eq_notMem_convexHullSet {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] (E : Set A) [Finite E] (F : Set ↥E) :
    affineConvexShade E F =
      {e : ↥E | e.1 ∉ AffineSpace.convexHullSet (Subtype.val '' (F \ {e}))} := by
  rw [affineConvexShade_eq_antimatroid_shade]
  ext e
  simp only [Set.mem_ofPred_eq]
  rw [AffineSpace.mem_convexHullSet_iff_of_coe_eq
    (Subtype.val '' (F \ {e})).toFinite.coe_toFinset]

/-- `affineConvexShade E` is inclusion-reversing on every finite subset `E` of a real affine
space. -/
theorem isInclusionReversing_affineConvexShade {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] (E : Set A) [Finite E] : IsInclusionReversing (affineConvexShade E) := by
  have hfun : affineConvexShade E =
      fun F : Set ↥E ↦ {e : ↥E | ¬ AffineSpace.IsConvexCombination
        (Subtype.val '' (F \ {e})).toFinite.toFinset e.1} :=
    funext (affineConvexShade_eq_antimatroid_shade E)
  rw [hfun]
  exact isInclusionReversing_antimatroid_shade
    (AffineSpace.isClosureOp_convexCombination_toFinset_subtype (E := E)).isQuasiClosureOp

/-- `affineConvexShade E` is an inclusion-reversing shade map on every finite subset `E` of a
real affine space. -/
theorem isShadeMap_affineConvexShade {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
    (E : Set A) [Finite E] : IsShadeMap (affineConvexShade E) := by
  have hfun : affineConvexShade E =
      fun F : Set ↥E ↦ {e : ↥E | ¬ AffineSpace.IsConvexCombination
        (Subtype.val '' (F \ {e})).toFinite.toFinset e.1} :=
    funext (affineConvexShade_eq_antimatroid_shade E)
  rw [hfun]
  exact isShadeMap_antimatroid_shade
    (AffineSpace.isClosureOp_convexCombination_toFinset_subtype (E := E)).isQuasiClosureOp
    (AffineSpace.isAntimatroidal_convexCombination_toFinset_subtype (E := E))

/-- `Finset` specialization: `affineConvexShade (E : Set A)` is inclusion-reversing. -/
theorem isInclusionReversing_affineConvexShade_finset {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] (E : Finset A) : IsInclusionReversing (affineConvexShade (E : Set A)) :=
  isInclusionReversing_affineConvexShade (E : Set A)

/-- `Finset` specialization: `affineConvexShade (E : Set A)` is a shade map. -/
theorem isShadeMap_affineConvexShade_finset {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] (E : Finset A) : IsShadeMap (affineConvexShade (E : Set A)) :=
  isShadeMap_affineConvexShade (E : Set A)

/-- For any nonempty `E : Finset A` in a real affine space and any `G : Set ↥(E : Set A)`, the
alternating sum over subsets whose affine convex shade contains `G` vanishes. -/
theorem elser_affineConvexShade_subset_finsum {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V A] {E : Finset A} (hE : E.Nonempty) (G : Set ↥(E : Set A)) :
    ∑ᶠ F ∈ {F : Set ↥(E : Set A) | G ⊆ affineConvexShade (E : Set A) F},
      (-1 : ℤ) ^ F.ncard = 0 := by
  have hne : Nonempty ↥(E : Set A) := ⟨⟨hE.choose, hE.choose_spec⟩⟩
  exact elser_shadeMap_subset_finsum (isShadeMap_affineConvexShade_finset E) G

end ShadeExamples

/-! ### Conic-combination not-quite-example -/

section ConicNonExample

/-- A vector `x : V` in a real module is a *nontrivial conic combination* of `S : Finset V` if
`x = ∑ s ∈ S, w s • s` for nonnegative weights `w : V → ℝ` strictly positive on at least two
distinct elements of `S`. -/
def IsNontrivialConicComb {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (S : Finset V) (x : V) : Prop :=
  ∃ w : V → ℝ, (∀ s ∈ S, 0 ≤ w s) ∧
    (∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ 0 < w s₁ ∧ 0 < w s₂) ∧ (∑ s ∈ S, w s • s) = x

theorem isNontrivialConicComb_def {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (S : Finset V) (x : V) :
    IsNontrivialConicComb S x ↔ ∃ w : V → ℝ, (∀ s ∈ S, 0 ≤ w s) ∧
      (∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ 0 < w s₁ ∧ 0 < w s₂) ∧ (∑ s ∈ S, w s • s) = x :=
  Iff.rfl

theorem isNontrivialConicComb_iff {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {S : Finset V} {x : V} :
    IsNontrivialConicComb S x ↔ ∃ w : V → ℝ, (∀ s ∈ S, 0 ≤ w s) ∧
      (∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ 0 < w s₁ ∧ 0 < w s₂) ∧ (∑ s ∈ S, w s • s) = x :=
  Iff.rfl

/-- Enlarging `S ⊆ T` preserves `IsNontrivialConicComb`. -/
theorem IsNontrivialConicComb.mono {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {S T : Finset V} (hST : S ⊆ T) {x : V} (hx : IsNontrivialConicComb S x) :
    IsNontrivialConicComb T x := by
  classical
  rcases isNontrivialConicComb_iff.mp hx with ⟨w, hw0, ⟨s₁, hs₁, s₂, hs₂, hne, h1, h2⟩, hsum⟩
  refine isNontrivialConicComb_iff.mpr ⟨fun s ↦ if s ∈ S then w s else 0, fun t _ ↦ ?_,
    ⟨s₁, hST hs₁, s₂, hST hs₂, hne, by simp [hs₁, h1], by simp [hs₂, h2]⟩, ?_⟩
  · dsimp only; split_ifs with htS
    · exact hw0 t htS
    · exact le_rfl
  · rw [← Finset.sum_subset hST (fun s _ hsS ↦ by simp [hsS])]
    exact (Finset.sum_congr rfl fun s hs ↦ by simp [hs]).trans hsum

/-- A set of cardinality at most `1` has no nontrivial conic combinations. -/
theorem not_isNontrivialConicComb_of_card_le_one {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {S : Finset V} (hS : S.card ≤ 1) (x : V) : ¬ IsNontrivialConicComb S x := by
  rw [isNontrivialConicComb_iff]
  rintro ⟨_, _, ⟨s₁, hs₁, s₂, hs₂, hne, _⟩, _⟩
  exact hne (Finset.card_le_one.mp hS s₁ hs₁ s₂ hs₂)

/-- The conic-combination shade operator on a finite subset `E : Set V` of a real module `V`,
sending `F : Set ↥E` to all `e : ↥E` that are not nontrivial conic combinations of `F`. -/
def conicShade {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (E : Set V) [Finite E] (F : Set ↥E) : Set ↥E :=
  {e : ↥E | ¬ IsNontrivialConicComb (Subtype.val '' F).toFinite.toFinset e.1}

theorem conicShade_def {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (E : Set V) [Finite E] (F : Set ↥E) :
    conicShade E F =
      {e : ↥E | ¬ IsNontrivialConicComb (Subtype.val '' F).toFinite.toFinset e.1} := by rfl

@[simp, grind =] theorem mem_conicShade_iff {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {E : Set V} [Finite E] {F : Set ↥E} {e : ↥E} :
    e ∈ conicShade E F ↔
      ¬ IsNontrivialConicComb (Subtype.val '' F).toFinite.toFinset e.1 := Iff.rfl

/-- `conicShade E` is inclusion-reversing for every finite subset `E : Set V`. -/
theorem isInclusionReversing_conicShade {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (E : Set V) [Finite E] : IsInclusionReversing (conicShade E) := by
  rw [isInclusionReversing_def]
  intro A B hAB e heB heA
  refine heB (heA.mono fun x hx ↦ ?_)
  simp only [Set.Finite.mem_toFinset] at hx ⊢
  exact Set.image_mono hAB hx

/-- Axiom 1 holds unconditionally for `conicShade E`: adjoining `u ∉ conicShade E F` leaves
`conicShade E F` unchanged. -/
theorem conicShade_union_singleton_of_notMem {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {E : Set V} [Finite E] {F : Set ↥E} {u : ↥E} (hu : u ∉ conicShade E F) :
    conicShade E (F ∪ {u}) = conicShade E F := by
  classical
  have hrev := (isInclusionReversing_def (conicShade E)).mp (isInclusionReversing_conicShade E)
  refine Set.Subset.antisymm (hrev Set.subset_union_left) ?_
  by_cases huF : u ∈ F
  · rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr huF)]
  · rw [mem_conicShade_iff, not_not, isNontrivialConicComb_iff] at hu
    rcases hu with ⟨c, hc0, ⟨a₁, ha₁, a₂, ha₂, ha_ne, hca₁, hca₂⟩, hcsum⟩
    set S : Finset V := (Subtype.val '' F).toFinite.toFinset
    have huS : u.1 ∉ S := fun h ↦ by
      simp only [S, Set.Finite.mem_toFinset, Set.mem_image] at h
      rcases h with ⟨y, hyF, hyu⟩
      exact huF ((Subtype.ext hyu) ▸ hyF)
    have hS' : (Subtype.val '' (F ∪ {u})).toFinite.toFinset = insert u.1 S := by
      ext x
      simp only [S, Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_union,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hy.elim (fun hyF ↦ Or.inr ⟨y, hyF, hyx⟩)
          (fun hyu ↦ Or.inl (hyx ▸ congrArg Subtype.val hyu)),
        fun h ↦ h.elim (fun hxu ↦ ⟨u, Or.inr rfl, hxu.symm⟩)
          fun ⟨y, hyF, hyx⟩ ↦ ⟨y, Or.inl hyF, hyx⟩⟩
    intro e heF
    rw [mem_conicShade_iff] at heF ⊢
    intro he_union
    rw [hS', isNontrivialConicComb_iff] at he_union
    rcases he_union with ⟨w, hw0, ⟨s₁, hs₁, s₂, hs₂, hs_ne, hws₁, hws₂⟩, hwsum⟩
    refine heF (isNontrivialConicComb_iff.mpr ?_)
    by_cases hwu : w u.1 = 0
    · have hs₁S : s₁ ∈ S := (Finset.mem_insert.mp hs₁).resolve_left fun hEq ↦ by
        rw [hEq, hwu] at hws₁; exact lt_irrefl 0 hws₁
      have hs₂S : s₂ ∈ S := (Finset.mem_insert.mp hs₂).resolve_left fun hEq ↦ by
        rw [hEq, hwu] at hws₂; exact lt_irrefl 0 hws₂
      refine ⟨w, fun s hs ↦ hw0 s (Finset.mem_insert_of_mem hs),
        ⟨s₁, hs₁S, s₂, hs₂S, hs_ne, hws₁, hws₂⟩, ?_⟩
      rwa [Finset.sum_insert huS, hwu, zero_smul, zero_add] at hwsum
    · have hwu_pos : 0 < w u.1 :=
        lt_of_le_of_ne (hw0 u.1 (Finset.mem_insert_self u.1 S)) (Ne.symm hwu)
      refine ⟨fun s ↦ w s + w u.1 * c s,
        fun s hs ↦ add_nonneg (hw0 s (Finset.mem_insert_of_mem hs))
          (mul_nonneg hwu_pos.le (hc0 s hs)),
        ⟨a₁, ha₁, a₂, ha₂, ha_ne,
          add_pos_of_nonneg_of_pos (hw0 a₁ (Finset.mem_insert_of_mem ha₁))
            (mul_pos hwu_pos hca₁),
          add_pos_of_nonneg_of_pos (hw0 a₂ (Finset.mem_insert_of_mem ha₂))
            (mul_pos hwu_pos hca₂)⟩, ?_⟩
      calc
        ∑ s ∈ S, (w s + w u.1 * c s) • s
            = ∑ s ∈ S, (w s • s + (w u.1 * c s) • s) :=
              Finset.sum_congr rfl fun s _ ↦ add_smul (w s) (w u.1 * c s) s
        _ = (∑ s ∈ S, w s • s) + ∑ s ∈ S, w u.1 • (c s • s) := by
              rw [Finset.sum_add_distrib]
              congr 1
              exact Finset.sum_congr rfl fun s _ ↦ mul_smul (w u.1) (c s) s
        _ = (∑ s ∈ S, w s • s) + w u.1 • ∑ s ∈ S, c s • s := by rw [Finset.smul_sum]
        _ = w u.1 • u.1 + ∑ s ∈ S, w s • s := by rw [hcsum, add_comm]
        _ = e.1 := by rw [Finset.sum_insert huS] at hwsum; exact hwsum

/-- `insert` form of Axiom 1 for `conicShade E`. -/
theorem conicShade_insert_of_notMem {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {E : Set V} [Finite E] {F : Set ↥E} {u : ↥E} (hu : u ∉ conicShade E F) :
    conicShade E (insert u F) = conicShade E F := by
  rw [← Set.union_singleton]; exact conicShade_union_singleton_of_notMem hu

private lemma pairReal_toFinset_univ :
    (Subtype.val '' (Set.univ : Set ↥({1, 2} : Set ℝ))).toFinite.toFinset =
      ({1, 2} : Finset ℝ) := by
  ext x
  simp only [Set.Finite.mem_toFinset, Set.mem_image, Set.mem_univ, true_and, Subtype.exists,
    Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨_, hx, hEq⟩ ↦ hEq ▸ hx, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- In the 2-element real set `{1, 2}`, `1` is a nontrivial conic combination of `{1, 2}`, so
`⟨1, ...⟩ ∉ conicShade {1, 2} Set.univ`. -/
theorem conicShade_pair_mem_one_notMem :
    (⟨1, by simp⟩ : ↥({1, 2} : Set ℝ)) ∉ conicShade ({1, 2} : Set ℝ) Set.univ := by
  rw [mem_conicShade_iff, not_not, pairReal_toFinset_univ, isNontrivialConicComb_iff]
  refine ⟨fun x ↦ if x = 1 then (1 / 2 : ℝ) else if x = 2 then (1 / 4 : ℝ) else 0,
    fun s hs ↦ ?_, ⟨1, by simp, 2, by simp, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num
  · rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 2)]; norm_num

/-- On `{1, 2} : Set ℝ`, `conicShade {1, 2} Set.univ = ∅`. -/
theorem conicShade_pair_univ_eq_empty : conicShade ({1, 2} : Set ℝ) Set.univ = ∅ := by
  ext e
  simp only [Set.mem_empty_iff_false, iff_false, mem_conicShade_iff, not_not,
    pairReal_toFinset_univ, isNontrivialConicComb_iff]
  rcases e with ⟨x, hx⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · refine ⟨fun y ↦ if y = 1 then (1 / 2 : ℝ) else if y = 2 then (1 / 4 : ℝ) else 0,
      fun s hs ↦ ?_, ⟨1, by simp, 2, by simp, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> norm_num
    · rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 2)]; norm_num
  · refine ⟨fun y ↦ if y = 1 then (1 : ℝ) else if y = 2 then (1 / 2 : ℝ) else 0,
      fun s hs ↦ ?_, ⟨1, by simp, 2, by simp, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> norm_num
    · rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 2)]; norm_num

/-- Every proper subset `F ≠ Set.univ` of `↥({1, 2} : Set ℝ)` has `conicShade {1, 2} F = univ`. -/
theorem conicShade_pair_eq_univ_of_ne_univ {F : Set ↥({1, 2} : Set ℝ)} (hF : F ≠ Set.univ) :
    conicShade ({1, 2} : Set ℝ) F = Set.univ := by
  have hnot : ∃ y : ↥({1, 2} : Set ℝ), y ∉ F := by
    by_contra! hall
    exact hF (Set.eq_univ_iff_forall.mpr hall)
  rcases hnot with ⟨y, hy⟩
  have hcard : (Subtype.val '' F).toFinite.toFinset.card ≤ 1 := by
    have hsub : (Subtype.val '' F).toFinite.toFinset ⊆ ({1, 2} : Finset ℝ).erase y.1 := by
      intro x hx
      rw [Set.Finite.mem_toFinset, Set.mem_image] at hx
      rcases hx with ⟨z, hzF, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hy (Subtype.ext hEq ▸ hzF), by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
          Finset.mem_singleton] using z.2⟩
    have hy_mem : y.1 ∈ ({1, 2} : Finset ℝ) := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
        Finset.mem_singleton] using y.2
    have hcard_erase : (({1, 2} : Finset ℝ).erase y.1).card = 1 := by
      rw [Finset.card_erase_of_mem hy_mem, Finset.card_pair (by norm_num : (1 : ℝ) ≠ 2)]
    exact (Finset.card_le_card hsub).trans hcard_erase.le
  ext e
  simp only [mem_conicShade_iff, Set.mem_univ, iff_true]
  exact not_isNontrivialConicComb_of_card_le_one hcard e.1

/-- Axiom 2 fails for `conicShade {1, 2}` at `F = Set.univ` and `u = ⟨1, ...⟩`. -/
theorem conicShade_pair_sdiff_ne :
    conicShade ({1, 2} : Set ℝ) (Set.univ \ {(⟨1, by simp⟩ : ↥({1, 2} : Set ℝ))}) ≠
      conicShade ({1, 2} : Set ℝ) Set.univ := by
  have hne : (Set.univ \ {(⟨1, by simp⟩ : ↥({1, 2} : Set ℝ))}) ≠ Set.univ := by
    intro hEq
    have hmem : (⟨1, by simp⟩ : ↥({1, 2} : Set ℝ)) ∈ Set.univ := trivial
    rw [← hEq] at hmem
    exact hmem.2 rfl
  rw [conicShade_pair_eq_univ_of_ne_univ hne, conicShade_pair_univ_eq_empty]
  intro hEq
  have hmem : (⟨1, by simp⟩ : ↥({1, 2} : Set ℝ)) ∈ (∅ : Set ↥({1, 2} : Set ℝ)) :=
    hEq ▸ Set.mem_univ _
  exact hmem

/-- `conicShade ({1, 2} : Set ℝ)` is not a shade map. -/
theorem not_isShadeMap_conicShade_pair : ¬ IsShadeMap (conicShade ({1, 2} : Set ℝ)) := by
  rw [isShadeMap_iff]
  rintro ⟨_, h2⟩
  exact conicShade_pair_sdiff_ne (h2 Set.univ ⟨1, by simp⟩ conicShade_pair_mem_one_notMem)

/-- Alternating-sum cancellation fails for `conicShade ({1, 2} : Set ℝ)` at `G = Set.univ`: the
alternating sum equals `-1 ≠ 0`. -/
theorem finsum_conicShade_pair_ne_zero :
    (∑ᶠ F ∈ {F : Set ↥({1, 2} : Set ℝ) | Set.univ ⊆ conicShade ({1, 2} : Set ℝ) F},
      (-1 : ℤ) ^ F.ncard) = -1 ∧ (-1 : ℤ) ≠ 0 := by
  classical
  have hfam : {F : Set ↥({1, 2} : Set ℝ) | Set.univ ⊆ conicShade ({1, 2} : Set ℝ) F} =
      Set.univ \ {(Set.univ : Set ↥({1, 2} : Set ℝ))} := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · intro hsub hEq
      subst hEq
      rw [conicShade_pair_univ_eq_empty, Set.subset_empty_iff] at hsub
      have hmem : (⟨1, by simp⟩ : ↥({1, 2} : Set ℝ)) ∈ (∅ : Set ↥({1, 2} : Set ℝ)) :=
        hsub ▸ Set.mem_univ _
      exact hmem
    · intro hne
      rw [conicShade_pair_eq_univ_of_ne_univ hne]
  have hncard_pair : (Set.univ : Set ↥({1, 2} : Set ℝ)).ncard = 2 := by
    have hfin : (Set.univ : Set ↥({1, 2} : Set ℝ)).Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have huniv : hfin.toFinset = {⟨1, by simp⟩, ⟨2, by simp⟩} := by
      ext e
      simp only [Set.Finite.mem_toFinset, Set.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_iff]
      rcases e with ⟨x, hx⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    rw [huniv, Finset.card_pair]
    intro hEq
    have h12 : (1 : ℝ) = 2 := congrArg Subtype.val hEq
    norm_num at h12
  have htot := finsum_powerset_neg_one_pow_ncard_eq_zero
    (U := (Set.univ : Set ↥({1, 2} : Set ℝ))) (Set.toFinite _) ⟨⟨1, by simp⟩, Set.mem_univ _⟩
  have hpow : {F : Set ↥({1, 2} : Set ℝ) | F ⊆ Set.univ} =
      insert (Set.univ : Set ↥({1, 2} : Set ℝ))
        (Set.univ \ {(Set.univ : Set ↥({1, 2} : Set ℝ))}) := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.subset_univ, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_univ, Set.mem_singleton_iff, true_and, true_iff]
    exact eq_or_ne F Set.univ
  have hfin_diff : (Set.univ \ {(Set.univ : Set ↥({1, 2} : Set ℝ))}).Finite := Set.toFinite _
  have hnot_fin : (Set.univ : Set ↥({1, 2} : Set ℝ)) ∉ hfin_diff.toFinset := by simp
  rw [hpow, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at htot
  have hto_eq : (Set.toFinite (insert (Set.univ : Set ↥({1, 2} : Set ℝ))
      (Set.univ \ {(Set.univ : Set ↥({1, 2} : Set ℝ))}))).toFinset =
      insert (Set.univ : Set ↥({1, 2} : Set ℝ)) hfin_diff.toFinset := by
    ext F; simp [eq_or_ne F Set.univ]
  rw [hto_eq, Finset.sum_insert hnot_fin,
    ← finsum_mem_eq_finite_toFinset_sum _ hfin_diff, hncard_pair] at htot
  have hsum :
      ∑ᶠ F ∈ Set.univ \ {(Set.univ : Set ↥({1, 2} : Set ℝ))}, (-1 : ℤ) ^ F.ncard = -1 := by
    linarith [htot]
  exact ⟨hfam ▸ hsum, by decide⟩

end ConicNonExample

end Papers.arxiv_2009_11527
