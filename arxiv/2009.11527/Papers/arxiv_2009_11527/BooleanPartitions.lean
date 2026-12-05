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

public import PaperLib.Combinatorics.SetFamily.BooleanIntervalPartition
public import Papers.arxiv_2009_11527.Defs
import Mathlib.Tactic.FinCases

/-!
# Boolean Interval Partitions and Arbitrary Shade Maps (`arXiv:2009.11527v9`)

This module formalizes Subsection 4.4 ("Boolean interval partitions and arbitrary shade maps") of
Darij Grinberg, *The Elser nuclei sum revisited* (`arXiv:2009.11527v9`), building on the
Boolean-interval carrier library `PaperLib.Combinatorics.SetFamily.BooleanIntervalPartition`
and the abstract shade-map framework in `Papers.arxiv_2009_11527.Defs` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2009_11527.booleanIntervalEquivRelEquivPartition`,
  `Papers.arxiv_2009_11527.card_booleanIntervals_fin3`,
  `Papers.arxiv_2009_11527.card_booleanIntervals_eq_three_pow`,
  `Papers.arxiv_2009_11527.example_fourBlockPartitionFin3`,
  `Papers.arxiv_2009_11527.example_fiveBlockPartitionFin3`: interval-convex equivalence bridge,
  explicit `Fin 3` interval identities, `3 ^ |E|` / `27` counts, and `4`- and `5`-block
  witnesses.
- `Papers.arxiv_2009_11527.lemma_bip_to_shade_sub`,
  `Papers.arxiv_2009_11527.lemma_bip_to_shade_set`,
  `Papers.arxiv_2009_11527.shadeOfBip`,
  `Papers.arxiv_2009_11527.isShadeMap_shadeOfBip`,
  `Papers.arxiv_2009_11527.lowerPart_eq_inter_shadeOfBip`,
  `Papers.arxiv_2009_11527.upperPart_eq_union_compl_shadeOfBip`,
  `Papers.arxiv_2009_11527.bip_eq_range_boolInterval_lowerPart_upperPart`: construction of a
  shade map from a Boolean interval partition and explicit `4`-block / `5`-block `Fin 3`
  examples.
- `Papers.arxiv_2009_11527.lemma_shade_to_bip_sub`,
  `Papers.arxiv_2009_11527.lemma_shade_to_bip_set`,
  `Papers.arxiv_2009_11527.lowerOfShade`, `Papers.arxiv_2009_11527.upperOfShade`,
  `Papers.arxiv_2009_11527.bipOfShade`,
  `Papers.arxiv_2009_11527.mem_boolInterval_lowerOfShade_upperOfShade`,
  `Papers.arxiv_2009_11527.boolInterval_lowerOfShade_upperOfShade_eq_of_mem`,
  `Papers.arxiv_2009_11527.isBooleanIntervalPartition_bipOfShade`,
  `Papers.arxiv_2009_11527.shade_eq_compl_upperOfShade_sdiff_lowerOfShade`: construction of a
  Boolean interval partition from any shade map on a finite ground set.
- `Papers.arxiv_2009_11527.shadeMapEquivBooleanIntervalPartition`: canonical bijection between
  shade maps on a finite ground set and Boolean interval partitions of its power set.

## Source correspondence

- `elsersum-journal.tex` (`def.bip.bip`, `exa.bip.bip.123`):
  reuses `Set.boolInterval`, `Set.IsBooleanInterval`, `Set.IsBooleanIntervalPartition`,
  `Set.lowerPart`, `Set.upperPart`, `Set.IsBooleanIntervalEquiv`,
  `Set.booleanIntervalPartitionEquiv`, `Set.fourBlockPartitionFin3`, `Set.fiveBlockPartitionFin3`,
  `Set.natCard_isBooleanInterval_eq_three_pow`, and `Set.natCard_isBooleanInterval_fin3`; adds
  `booleanIntervalEquivRelEquivPartition`, `boolInterval_singleton_zero_univ_fin3`,
  `boolInterval_singleton_zero_zero_two_fin3`, `card_booleanIntervals_fin3`,
  `card_booleanIntervals_eq_three_pow`, `example_fourBlockPartitionFin3`, and
  `example_fiveBlockPartitionFin3`.
- `elsersum-journal.tex` (`lem.bip.Bip-to-Shade.lemb`,
  `thm.bip.Bip-to-Shade`): `lemma_bip_to_shade_sub`, `lemma_bip_to_shade_set`, `shadeOfBip`,
  `isShadeMap_shadeOfBip`, `lowerPart_eq_inter_shadeOfBip`, `upperPart_eq_union_compl_shadeOfBip`,
  `bip_eq_range_boolInterval_lowerPart_upperPart`.
- `elsersum-journal.tex` (`lem.Shade.FoG`,
  `lem.bip.Shade-to-Bip.lem1`, `thm.bip.Shade-to-Bip`): reuses
  `IsShadeMap.sdiff_eq_of_finite_disjoint` and `IsShadeMap.union_eq_of_finite_disjoint` from
  `Papers.arxiv_2009_11527.Defs`; proves `lemma_shade_to_bip_sub`, `lemma_shade_to_bip_set`,
  `lowerOfShade`, `upperOfShade`, `bipOfShade`, `mem_boolInterval_lowerOfShade_upperOfShade`,
  `shade_eq_of_mem_boolInterval_lowerOfShade_upperOfShade`,
  `boolInterval_lowerOfShade_upperOfShade_eq_of_mem`, `isBooleanIntervalPartition_bipOfShade`, and
  `shade_eq_compl_upperOfShade_sdiff_lowerOfShade`.
- `elsersum-journal.tex` (`thm.bip.cryptomor`):
  `shadeOfBip_bipOfShade`, `bipOfShade_shadeOfBip`, and `shadeMapEquivBooleanIntervalPartition`.
-/

public section

namespace Papers.arxiv_2009_11527

/-! ### Boolean intervals, equivalence relations, and `Fin 3` examples -/

section DefinitionsAndExamples

variable {E : Type*}

/-- A Boolean interval `Set.boolInterval U V` agrees with `{I ∈ powerSet E | U ⊆ I ∧ I ⊆ V}`. -/
theorem boolInterval_eq_sep_powerSet (U V : Set E) :
    Set.boolInterval U V = {I ∈ powerSet E | U ⊆ I ∧ I ⊆ V} := by
  ext I
  simp [Set.mem_boolInterval_iff]

/-- Symmetric interval-convexity phrasing (`U ~ I ~ V`) of `Set.IsBooleanIntervalEquiv`. -/
theorem isBooleanIntervalEquiv_iff_both {r : Set E → Set E → Prop} :
    Set.IsBooleanIntervalEquiv r ↔
      Equivalence r ∧ ∀ U V I, r U V → U ∩ V ⊆ I → I ⊆ U ∪ V → r U I ∧ r I V := by
  rw [Set.isBooleanIntervalEquiv_iff]
  refine ⟨fun ⟨hr, hconv⟩ ↦ ⟨hr, fun U V I hUV h1 h2 ↦ ?_⟩,
    fun ⟨hr, hconv⟩ ↦ ⟨hr, fun U V I hUV h1 h2 ↦ (hconv U V I hUV h1 h2).1⟩⟩
  have hUI := hconv U V I hUV h1 h2
  exact ⟨hUI, hr.trans (hr.symm hUI) hUV⟩

/-- On a finite ground set `E`, Boolean interval equivalence relations on `Set E` are in
canonical bijection with Boolean interval partitions of `Set E`. -/
def booleanIntervalEquivRelEquivPartition (E : Type*) [Finite E] :
    {r : Set E → Set E → Prop // Set.IsBooleanIntervalEquiv r} ≃
      {P : Set (Set (Set E)) // Set.IsBooleanIntervalPartition P} :=
  Set.booleanIntervalPartitionEquiv.symm

/-- Definitional equality for `booleanIntervalEquivRelEquivPartition`. -/
theorem booleanIntervalEquivRelEquivPartition_def (E : Type*) [Finite E] :
    booleanIntervalEquivRelEquivPartition E = Set.booleanIntervalPartitionEquiv.symm := by rfl

/-- Underlying partition of `booleanIntervalEquivRelEquivPartition`. -/
@[simp, grind =]
theorem coe_booleanIntervalEquivRelEquivPartition_apply {E : Type*} [Finite E]
    (r : {r : Set E → Set E → Prop // Set.IsBooleanIntervalEquiv r}) :
    (booleanIntervalEquivRelEquivPartition E r : Set (Set (Set E))) =
      Set.range (fun U : Set E ↦ {V : Set E | r.1 U V}) :=
  Set.booleanIntervalPartitionEquiv_symm_apply r

/-- Inverse evaluation of `booleanIntervalEquivRelEquivPartition`. -/
@[simp, grind =]
theorem coe_booleanIntervalEquivRelEquivPartition_symm_apply {E : Type*} [Finite E]
    (P : {P : Set (Set (Set E)) // Set.IsBooleanIntervalPartition P}) :
    ((booleanIntervalEquivRelEquivPartition E).symm P : Set E → Set E → Prop) =
      fun U V ↦ ∃ B ∈ P.1, U ∈ B ∧ V ∈ B := by
  rw [booleanIntervalEquivRelEquivPartition_def, Equiv.symm_symm]
  exact Set.booleanIntervalPartitionEquiv_val_def P

/-- Explicit `Fin 3` interval `[1, 123] = {1, 12, 13, 123}` (`0, 1, 2` indexing `1, 2, 3`). -/
theorem boolInterval_singleton_zero_univ_fin3 :
    Set.boolInterval ({0} : Set (Fin 3)) Set.univ = {{0}, {0, 1}, {0, 2}, Set.univ} := by
  ext F
  simp only [Set.mem_boolInterval_iff, Set.subset_univ, and_true, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h0F : (0 : Fin 3) ∈ F := h0 rfl
    by_cases h1 : (1 : Fin 3) ∈ F <;> by_cases h2 : (2 : Fin 3) ∈ F
    · right; right; right; ext x; fin_cases x <;> simp [h0F, h1, h2]
    · right; left; ext x; fin_cases x <;> simp [h0F, h1, h2]
    · right; right; left; ext x; fin_cases x <;> simp [h0F, h1, h2]
    · left; ext x; fin_cases x <;> simp [h0F, h1, h2]
  · rintro (rfl | rfl | rfl | rfl) <;> intro x hx <;> simp_all

/-- Explicit `Fin 3` interval `[1, 13] = {1, 13}` (`0, 1, 2` indexing `1, 2, 3`). -/
theorem boolInterval_singleton_zero_zero_two_fin3 :
    Set.boolInterval ({0} : Set (Fin 3)) {0, 2} = {{0}, {0, 2}} := by
  ext F
  simp only [Set.mem_boolInterval_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨h0, h02⟩ ↦ ?_, ?_⟩
  · have h0F : (0 : Fin 3) ∈ F := h0 rfl
    have hn1 : (1 : Fin 3) ∉ F := fun h1 ↦ by
      rcases h02 h1 with h | h <;> exact absurd h (by decide)
    by_cases h2 : (2 : Fin 3) ∈ F
    · right; ext x; fin_cases x <;> simp [h0F, hn1, h2]
    · left; ext x; fin_cases x <;> simp [h0F, hn1, h2]
  · rintro (rfl | rfl)
    · exact ⟨Set.Subset.rfl, fun x hx ↦ Or.inl hx⟩
    · exact ⟨fun x hx ↦ Or.inl hx, Set.Subset.rfl⟩

/-- There are `27` Boolean intervals on `Fin 3`. -/
theorem card_booleanIntervals_fin3 :
    Nat.card {B : Set (Set (Fin 3)) // Set.IsBooleanInterval B} = 27 :=
  Set.natCard_isBooleanInterval_fin3

/-- There are `3 ^ Fintype.card E` Boolean intervals on a finite ground type `E`. -/
theorem card_booleanIntervals_eq_three_pow (E : Type*) [Fintype E] :
    Nat.card {B : Set (Set E) // Set.IsBooleanInterval B} = 3 ^ Fintype.card E :=
  Set.natCard_isBooleanInterval_eq_three_pow E

/-- The `4`-block Boolean interval partition on `Fin 3` (`Set.fourBlockPartitionFin3`) has
cardinality `4`. -/
theorem example_fourBlockPartitionFin3 :
    Set.IsBooleanIntervalPartition Set.fourBlockPartitionFin3 ∧
      Set.fourBlockPartitionFin3.ncard = 4 :=
  ⟨Set.isBooleanIntervalPartition_fourBlockPartitionFin3, Set.ncard_fourBlockPartitionFin3⟩

/-- The `5`-block Boolean interval partition on `Fin 3` (`Set.fiveBlockPartitionFin3`) has
cardinality `5`. -/
theorem example_fiveBlockPartitionFin3 :
    Set.IsBooleanIntervalPartition Set.fiveBlockPartitionFin3 ∧
      Set.fiveBlockPartitionFin3.ncard = 5 :=
  ⟨Set.isBooleanIntervalPartition_fiveBlockPartitionFin3, Set.ncard_fiveBlockPartitionFin3⟩

end DefinitionsAndExamples

/-! ### Partition-to-shade construction -/

section BipToShade

variable {E : Type*}

/-- Four-set identity: if `X ⊆ Y ⊆ Z ⊆ E`, then `Y ∪ (Z \ X) = Z` and
`Y ∩ (E \ (Z \ X)) = X`. -/
theorem lemma_bip_to_shade_sub {U : Type*} {X Y Z E : Set U}
    (hXY : X ⊆ Y) (hYZ : Y ⊆ Z) (hZE : Z ⊆ E) :
    Y ∪ (Z \ X) = Z ∧ Y ∩ (E \ (Z \ X)) = X := by
  classical
  refine ⟨Set.ext fun x ↦ ?_, Set.ext fun x ↦ ?_⟩
  · simp only [Set.mem_union, Set.mem_sdiff]
    refine ⟨fun h ↦ h.elim (fun hy ↦ hYZ hy) (fun ⟨hz, _⟩ ↦ hz), fun hz ↦ ?_⟩
    by_cases hx : x ∈ X
    · exact Or.inl (hXY hx)
    · exact Or.inr ⟨hz, hx⟩
  · simp only [Set.mem_inter_iff, Set.mem_sdiff]
    refine ⟨fun ⟨hy, _, hn⟩ ↦ ?_, fun hx ↦ ⟨hXY hx, hZE (hYZ (hXY hx)), fun ⟨_, hnx⟩ ↦ hnx hx⟩⟩
    by_contra hnx
    exact hn ⟨hYZ hy, hnx⟩

/-- Ambient-universe form: if `X ⊆ Y` and `Y ⊆ Z` in `Set E`, then `Y ∪ (Z \ X) = Z` and
`Y ∩ (Set.univ \ (Z \ X)) = X`. -/
theorem lemma_bip_to_shade_set {E : Type*} {X Y Z : Set E} (hXY : X ⊆ Y) (hYZ : Y ⊆ Z) :
    Y ∪ (Z \ X) = Z ∧ Y ∩ (Set.univ \ (Z \ X)) = X :=
  lemma_bip_to_shade_sub hXY hYZ (Set.subset_univ Z)

/-- The map `shadeOfBip P` induced by a Boolean interval partition `P`, sending `F` to
`Set.univ \ (Set.upperPart P F \ Set.lowerPart P F)`. -/
def shadeOfBip (P : Set (Set (Set E))) (F : Set E) : Set E :=
  Set.univ \ (Set.upperPart P F \ Set.lowerPart P F)

/-- Definitional equality for `shadeOfBip`. -/
theorem shadeOfBip_def (P : Set (Set (Set E))) :
    shadeOfBip P = fun F ↦ Set.univ \ (Set.upperPart P F \ Set.lowerPart P F) := by rfl

/-- Pointwise evaluation of `shadeOfBip`. -/
theorem shadeOfBip_apply (P : Set (Set (Set E))) (F : Set E) :
    shadeOfBip P F = Set.univ \ (Set.upperPart P F \ Set.lowerPart P F) := by rfl

/-- Membership characterization for `shadeOfBip`. -/
@[simp, grind =]
theorem mem_shadeOfBip_iff {P : Set (Set (Set E))} {F : Set E} {x : E} :
    x ∈ shadeOfBip P F ↔ x ∉ Set.upperPart P F \ Set.lowerPart P F := by
  simp [shadeOfBip_apply]

/-- Complement of `shadeOfBip P F` in `Set.univ`. -/
theorem compl_shadeOfBip (P : Set (Set (Set E))) (F : Set E) :
    Set.univ \ shadeOfBip P F = Set.upperPart P F \ Set.lowerPart P F := by
  rw [shadeOfBip_apply, Set.sdiff_sdiff_cancel_left (Set.subset_univ _)]

/-- For any Boolean interval partition `P`, the map `shadeOfBip P` is a shade map. -/
theorem isShadeMap_shadeOfBip {P : Set (Set (Set E))}
    (hP : Set.IsBooleanIntervalPartition P) : IsShadeMap (shadeOfBip P) := by
  rw [isShadeMap_iff]
  refine ⟨fun F u hu ↦ ?_, fun F u hu ↦ ?_⟩
  · have hu_diff : u ∈ Set.upperPart P F \ Set.lowerPart P F := by
      simpa [shadeOfBip_apply] using hu
    have hF' : F ∪ {u} ∈ Set.boolInterval (Set.lowerPart P F) (Set.upperPart P F) :=
      Set.mem_boolInterval_iff.mpr
        ⟨(hP.lowerPart_subset F).trans Set.subset_union_left,
          Set.union_subset (hP.subset_upperPart F) (Set.singleton_subset_iff.mpr hu_diff.1)⟩
    rw [shadeOfBip_apply, shadeOfBip_apply,
      hP.upperPart_eq_of_mem_lowerPart_upperPart hF',
      hP.lowerPart_eq_of_mem_lowerPart_upperPart hF']
  · have hu_diff : u ∈ Set.upperPart P F \ Set.lowerPart P F := by
      simpa [shadeOfBip_apply] using hu
    have hF' : F \ {u} ∈ Set.boolInterval (Set.lowerPart P F) (Set.upperPart P F) :=
      Set.mem_boolInterval_iff.mpr
        ⟨Set.subset_sdiff_singleton (hP.lowerPart_subset F) hu_diff.2,
          Set.sdiff_subset.trans (hP.subset_upperPart F)⟩
    rw [shadeOfBip_apply, shadeOfBip_apply,
      hP.upperPart_eq_of_mem_lowerPart_upperPart hF',
      hP.lowerPart_eq_of_mem_lowerPart_upperPart hF']

/-- Recovering the lower block endpoint from `shadeOfBip P`: `lowerPart P F = F ∩ shadeOfBip P F`.
-/
theorem lowerPart_eq_inter_shadeOfBip {P : Set (Set (Set E))}
    (hP : Set.IsBooleanIntervalPartition P) (F : Set E) :
    Set.lowerPart P F = F ∩ shadeOfBip P F := by
  rw [shadeOfBip_apply]
  exact (lemma_bip_to_shade_set (hP.lowerPart_subset F) (hP.subset_upperPart F)).2.symm

/-- Recovering the upper block endpoint from `shadeOfBip P`:
`upperPart P F = F ∪ (Set.univ \ shadeOfBip P F)`. -/
theorem upperPart_eq_union_compl_shadeOfBip {P : Set (Set (Set E))}
    (hP : Set.IsBooleanIntervalPartition P) (F : Set E) :
    Set.upperPart P F = F ∪ (Set.univ \ shadeOfBip P F) := by
  rw [compl_shadeOfBip]
  exact (lemma_bip_to_shade_set (hP.lowerPart_subset F) (hP.subset_upperPart F)).1.symm

/-- Recovering the Boolean interval partition `P` from its block endpoint selectors. -/
theorem bip_eq_range_boolInterval_lowerPart_upperPart {P : Set (Set (Set E))}
    (hP : Set.IsBooleanIntervalPartition P) :
    P = Set.range (fun F ↦ Set.boolInterval (Set.lowerPart P F) (Set.upperPart P F)) :=
  hP.sUnion_range_boolInterval_lowerPart_upperPart.symm

/-- The `4`-block partition on `Fin 3` induces a shade map. -/
theorem isShadeMap_shadeOfBip_fourBlockPartitionFin3 :
    IsShadeMap (shadeOfBip Set.fourBlockPartitionFin3) :=
  isShadeMap_shadeOfBip Set.isBooleanIntervalPartition_fourBlockPartitionFin3

/-- The `5`-block partition on `Fin 3` induces a shade map. -/
theorem isShadeMap_shadeOfBip_fiveBlockPartitionFin3 :
    IsShadeMap (shadeOfBip Set.fiveBlockPartitionFin3) :=
  isShadeMap_shadeOfBip Set.isBooleanIntervalPartition_fiveBlockPartitionFin3

/-- Explicit value of `shadeOfBip Set.fourBlockPartitionFin3` on `{0}`: `{0, 1}`. -/
theorem shadeOfBip_fourBlockPartitionFin3_singleton_zero :
    shadeOfBip Set.fourBlockPartitionFin3 ({0} : Set (Fin 3)) = {0, 1} := by
  have hP := Set.isBooleanIntervalPartition_fourBlockPartitionFin3
  have hB : ({{0}, {0, 2}} : Set (Set (Fin 3))) ∈ Set.fourBlockPartitionFin3 :=
    Set.mem_fourBlockPartitionFin3_iff.mpr (Or.inr (Or.inl rfl))
  have hUV : ({0} : Set (Fin 3)) ⊆ {0, 2} := fun x hx ↦ Or.inl hx
  have hBeq : ({{0}, {0, 2}} : Set (Set (Fin 3))) = Set.boolInterval {0} {0, 2} :=
    boolInterval_singleton_zero_zero_two_fin3.symm
  have hlow := hP.lowerPart_eq_of_mem hB hUV hBeq (Or.inl rfl)
  have hupp := hP.upperPart_eq_of_mem hB hUV hBeq (Or.inl rfl)
  rw [shadeOfBip_apply, hlow, hupp]
  ext x
  fin_cases x <;> simp

/-- Explicit value of `shadeOfBip Set.fiveBlockPartitionFin3` on `∅`: `{1, 2}`. -/
theorem shadeOfBip_fiveBlockPartitionFin3_empty :
    shadeOfBip Set.fiveBlockPartitionFin3 (∅ : Set (Fin 3)) = {1, 2} := by
  have hP := Set.isBooleanIntervalPartition_fiveBlockPartitionFin3
  have hB : ({∅, {0}} : Set (Set (Fin 3))) ∈ Set.fiveBlockPartitionFin3 :=
    Set.mem_fiveBlockPartitionFin3_iff.mpr (Or.inl rfl)
  have hBeq : ({∅, {0}} : Set (Set (Fin 3))) = Set.boolInterval ∅ {0} := by
    ext F
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_boolInterval_iff,
      Set.empty_subset, true_and]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl) <;> [exact Set.empty_subset _; exact Set.Subset.rfl]
    · intro hF
      by_cases h0 : (0 : Fin 3) ∈ F
      · right; ext x; by_cases hx0 : x = 0
        · simp [hx0, h0]
        · exact ⟨fun hx ↦ absurd (hF hx) hx0, fun hx ↦ absurd hx hx0⟩
      · left; ext x; exact ⟨fun hx ↦ h0 (hF hx ▸ hx), False.elim⟩
  have hlow := hP.lowerPart_eq_of_mem hB (Set.empty_subset _) hBeq (Or.inl rfl)
  have hupp := hP.upperPart_eq_of_mem hB (Set.empty_subset _) hBeq (Or.inl rfl)
  rw [shadeOfBip_apply, hlow, hupp]
  ext x
  fin_cases x <;> simp

end BipToShade

/-! ### Shade-to-partition construction -/

section ShadeToBip

variable {E : Type*}

/-- Subset-ambient identity: if `X ⊆ E`, then `E \ Y = (X ∪ (E \ Y)) \ (X ∩ Y)`. -/
theorem lemma_shade_to_bip_sub {U : Type*} {X Y E : Set U} (hXE : X ⊆ E) :
    E \ Y = (X ∪ (E \ Y)) \ (X ∩ Y) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, not_and]
  refine ⟨fun ⟨hxE, hnxY⟩ ↦ ⟨Or.inr ⟨hxE, hnxY⟩, fun _ ↦ hnxY⟩, fun ⟨h, hnot⟩ ↦ ?_⟩
  rcases h with hxX | ⟨hxE, hnxY⟩
  · exact ⟨hXE hxX, hnot hxX⟩
  · exact ⟨hxE, hnxY⟩

/-- Ambient-universe identity: `Set.univ \ Y = (X ∪ (Set.univ \ Y)) \ (X ∩ Y)`. -/
theorem lemma_shade_to_bip_set (X Y : Set E) :
    Set.univ \ Y = (X ∪ (Set.univ \ Y)) \ (X ∩ Y) :=
  lemma_shade_to_bip_sub (Set.subset_univ X)

/-- Lower endpoint map `α(F) = F ∩ Shade F` constructed from a shade map. -/
def lowerOfShade (Shade : Set E → Set E) (F : Set E) : Set E := F ∩ Shade F

/-- Definitional equality for `lowerOfShade`. -/
theorem lowerOfShade_def (Shade : Set E → Set E) :
    lowerOfShade Shade = fun F ↦ F ∩ Shade F := by rfl

/-- Pointwise evaluation of `lowerOfShade`. -/
theorem lowerOfShade_apply (Shade : Set E → Set E) (F : Set E) :
    lowerOfShade Shade F = F ∩ Shade F := by rfl

/-- Membership characterization for `lowerOfShade`. -/
theorem mem_lowerOfShade_iff {Shade : Set E → Set E} {F : Set E} {x : E} :
    x ∈ lowerOfShade Shade F ↔ x ∈ F ∧ x ∈ Shade F := Iff.rfl

/-- Upper endpoint map `τ(F) = F ∪ (Set.univ \ Shade F)` constructed from a shade map. -/
def upperOfShade (Shade : Set E → Set E) (F : Set E) : Set E := F ∪ (Set.univ \ Shade F)

/-- Definitional equality for `upperOfShade`. -/
theorem upperOfShade_def (Shade : Set E → Set E) :
    upperOfShade Shade = fun F ↦ F ∪ (Set.univ \ Shade F) := by rfl

/-- Pointwise evaluation of `upperOfShade`. -/
theorem upperOfShade_apply (Shade : Set E → Set E) (F : Set E) :
    upperOfShade Shade F = F ∪ (Set.univ \ Shade F) := by rfl

/-- Membership characterization for `upperOfShade`. -/
@[simp, grind =]
theorem mem_upperOfShade_iff {Shade : Set E → Set E} {F : Set E} {x : E} :
    x ∈ upperOfShade Shade F ↔ x ∈ F ∨ x ∉ Shade F := by
  simp [upperOfShade_apply]

/-- Family of Boolean intervals `{[lowerOfShade Shade F, upperOfShade Shade F] | F : Set E}`
constructed from a shade map `Shade`. -/
def bipOfShade (Shade : Set E → Set E) : Set (Set (Set E)) :=
  Set.range (fun F ↦ Set.boolInterval (lowerOfShade Shade F) (upperOfShade Shade F))

/-- Definitional equality for `bipOfShade`. -/
theorem bipOfShade_def (Shade : Set E → Set E) :
    bipOfShade Shade =
      Set.range (fun F ↦ Set.boolInterval (lowerOfShade Shade F) (upperOfShade Shade F)) := by
  rfl

/-- Membership characterization for `bipOfShade`. -/
theorem mem_bipOfShade_iff {Shade : Set E → Set E} {B : Set (Set E)} :
    B ∈ bipOfShade Shade ↔
      ∃ F : Set E, Set.boolInterval (lowerOfShade Shade F) (upperOfShade Shade F) = B := Iff.rfl

/-- For every `F`, `lowerOfShade Shade F ⊆ upperOfShade Shade F`. -/
theorem lowerOfShade_subset_upperOfShade (Shade : Set E → Set E) (F : Set E) :
    lowerOfShade Shade F ⊆ upperOfShade Shade F := by
  rw [lowerOfShade_apply, upperOfShade_apply]
  exact Set.inter_subset_left.trans Set.subset_union_left

/-- Membership of `F` in `[lowerOfShade Shade F, upperOfShade Shade F]`. -/
theorem mem_boolInterval_lowerOfShade_upperOfShade (Shade : Set E → Set E) (F : Set E) :
    F ∈ Set.boolInterval (lowerOfShade Shade F) (upperOfShade Shade F) := by
  rw [Set.mem_boolInterval_iff, lowerOfShade_apply, upperOfShade_apply]
  exact ⟨Set.inter_subset_left, Set.subset_union_left⟩

private lemma sdiff_inter_shade_eq_empty_of_mem_interval {Shade : Set E → Set E} {F G : Set E}
    (hG : G ∈ Set.boolInterval (lowerOfShade Shade F) (upperOfShade Shade F)) :
    (G \ F) ∩ Shade F = ∅ ∧ (F \ G) ∩ Shade F = ∅ := by
  rw [Set.mem_boolInterval_iff] at hG
  refine ⟨Set.ext fun x ↦ ?_, Set.ext fun x ↦ ?_⟩
  · simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ⟨hxG, hnxF⟩ hxS
    exact ((mem_upperOfShade_iff).mp (hG.2 hxG)).elim hnxF (fun h ↦ h hxS)
  · simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ⟨hxF, hnxG⟩ hxS
    exact hnxG (hG.1 (mem_lowerOfShade_iff.mpr ⟨hxF, hxS⟩))

/-- Any `G ∈ [lowerOfShade Shade F, upperOfShade Shade F]` has the same shade `Shade G = Shade F`
when `E` is finite and `Shade` is a shade map. -/
theorem shade_eq_of_mem_boolInterval_lowerOfShade_upperOfShade [Finite E]
    {Shade : Set E → Set E} (hS : IsShadeMap Shade) {F G : Set E}
    (hG : G ∈ Set.boolInterval (lowerOfShade Shade F) (upperOfShade Shade F)) :
    Shade G = Shade F := by
  obtain ⟨hGF_disj, hFG_disj⟩ := sdiff_inter_shade_eq_empty_of_mem_interval hG
  have hInter : Shade (F ∩ G) = Shade F := by
    rw [← Set.sdiff_sdiff_right_self F G]
    exact hS.sdiff_eq_of_finite_disjoint (Set.toFinite (F \ G)) hFG_disj
  have hGF_disj' : (G \ F) ∩ Shade (F ∩ G) = ∅ := hInter ▸ hGF_disj
  have hUnion : Shade G = Shade (F ∩ G) := by
    have hG_eq : (F ∩ G) ∪ (G \ F) = G := by
      rw [Set.inter_comm]
      exact Set.inter_union_sdiff G F
    have hU := hS.union_eq_of_finite_disjoint (Set.toFinite (G \ F)) hGF_disj'
    rwa [hG_eq] at hU
  exact hUnion.trans hInter

/-- Any `G ∈ [lowerOfShade Shade F, upperOfShade Shade F]` determines the exact same Boolean
interval `[lowerOfShade Shade G, upperOfShade Shade G]`. -/
theorem boolInterval_lowerOfShade_upperOfShade_eq_of_mem [Finite E]
    {Shade : Set E → Set E} (hS : IsShadeMap Shade) {F G : Set E}
    (hG : G ∈ Set.boolInterval (lowerOfShade Shade F) (upperOfShade Shade F)) :
    Set.boolInterval (lowerOfShade Shade F) (upperOfShade Shade F) =
      Set.boolInterval (lowerOfShade Shade G) (upperOfShade Shade G) := by
  obtain ⟨hGF_disj, hFG_disj⟩ := sdiff_inter_shade_eq_empty_of_mem_interval hG
  have hShade : Shade G = Shade F :=
    shade_eq_of_mem_boolInterval_lowerOfShade_upperOfShade hS hG
  have hFG_mem : ∀ {x : E}, x ∈ Shade F → (x ∈ F ↔ x ∈ G) := fun {x} hxS ↦
    ⟨fun hxF ↦ by_contra fun hnxG ↦
      Set.eq_empty_iff_forall_notMem.mp hFG_disj x ⟨⟨hxF, hnxG⟩, hxS⟩,
     fun hxG ↦ by_contra fun hnxF ↦
      Set.eq_empty_iff_forall_notMem.mp hGF_disj x ⟨⟨hxG, hnxF⟩, hxS⟩⟩
  have hlow : lowerOfShade Shade F = lowerOfShade Shade G := by
    ext x
    simp only [mem_lowerOfShade_iff, hShade]
    exact ⟨fun ⟨hxF, hxS⟩ ↦ ⟨(hFG_mem hxS).mp hxF, hxS⟩,
      fun ⟨hxG, hxS⟩ ↦ ⟨(hFG_mem hxS).mpr hxG, hxS⟩⟩
  have hupp : upperOfShade Shade F = upperOfShade Shade G := by
    classical
    ext x
    simp only [mem_upperOfShade_iff, hShade]
    by_cases hxS : x ∈ Shade F
    · simp [hxS, hFG_mem hxS]
    · simp [hxS]
  rw [hlow, hupp]

/-- On a finite ground set `E`, `bipOfShade Shade` is a Boolean interval partition of `Set E` for
every shade map `Shade`. -/
theorem isBooleanIntervalPartition_bipOfShade [Finite E] {Shade : Set E → Set E}
    (hS : IsShadeMap Shade) : Set.IsBooleanIntervalPartition (bipOfShade Shade) := by
  rw [Set.isBooleanIntervalPartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases mem_bipOfShade_iff.mp hB with ⟨F, rfl⟩
    exact Set.isBooleanInterval_boolInterval (lowerOfShade_subset_upperOfShade Shade F)
  · intro B₁ hB₁ B₂ hB₂ hne
    rw [Function.onFun, id, Set.disjoint_left]
    intro G hGB₁ hGB₂
    rcases mem_bipOfShade_iff.mp hB₁ with ⟨F₁, rfl⟩
    rcases mem_bipOfShade_iff.mp hB₂ with ⟨F₂, rfl⟩
    exact hne ((boolInterval_lowerOfShade_upperOfShade_eq_of_mem hS hGB₁).trans
      (boolInterval_lowerOfShade_upperOfShade_eq_of_mem hS hGB₂).symm)
  · ext F
    simp only [Set.mem_sUnion, mem_bipOfShade_iff, Set.mem_univ, iff_true]
    exact ⟨Set.boolInterval (lowerOfShade Shade F) (upperOfShade Shade F), ⟨F, rfl⟩,
      mem_boolInterval_lowerOfShade_upperOfShade Shade F⟩

/-- Recovery of `Shade F` as `Set.univ \ (upperOfShade Shade F \ lowerOfShade Shade F)`. -/
theorem shade_eq_compl_upperOfShade_sdiff_lowerOfShade (Shade : Set E → Set E) (F : Set E) :
    Shade F = Set.univ \ (upperOfShade Shade F \ lowerOfShade Shade F) := by
  rw [upperOfShade_apply, lowerOfShade_apply, ← lemma_shade_to_bip_set F (Shade F),
    Set.sdiff_sdiff_cancel_left (Set.subset_univ _)]

/-- Round-trip identity: `shadeOfBip (bipOfShade Shade) = Shade` for any shade map on finite
`E`. -/
theorem shadeOfBip_bipOfShade [Finite E] {Shade : Set E → Set E} (hS : IsShadeMap Shade) :
    shadeOfBip (bipOfShade Shade) = Shade := by
  have hP := isBooleanIntervalPartition_bipOfShade hS
  ext F x
  have hB : Set.boolInterval (lowerOfShade Shade F) (upperOfShade Shade F) ∈ bipOfShade Shade :=
    mem_bipOfShade_iff.mpr ⟨F, rfl⟩
  have hlow : Set.lowerPart (bipOfShade Shade) F = lowerOfShade Shade F :=
    hP.lowerPart_eq_of_mem hB (lowerOfShade_subset_upperOfShade Shade F) rfl
      (mem_boolInterval_lowerOfShade_upperOfShade Shade F)
  have hupp : Set.upperPart (bipOfShade Shade) F = upperOfShade Shade F :=
    hP.upperPart_eq_of_mem hB (lowerOfShade_subset_upperOfShade Shade F) rfl
      (mem_boolInterval_lowerOfShade_upperOfShade Shade F)
  rw [shadeOfBip_apply, hlow, hupp, ← shade_eq_compl_upperOfShade_sdiff_lowerOfShade Shade F]

/-- Round-trip identity: `bipOfShade (shadeOfBip P) = P` for any Boolean interval partition `P`.
-/
theorem bipOfShade_shadeOfBip {P : Set (Set (Set E))}
    (hP : Set.IsBooleanIntervalPartition P) : bipOfShade (shadeOfBip P) = P := by
  rw [bipOfShade_def]
  have hfun : (fun F ↦ Set.boolInterval (lowerOfShade (shadeOfBip P) F)
      (upperOfShade (shadeOfBip P) F)) =
      fun F ↦ Set.boolInterval (Set.lowerPart P F) (Set.upperPart P F) := by
    ext F B
    rw [lowerOfShade_apply, upperOfShade_apply,
      ← lowerPart_eq_inter_shadeOfBip hP F,
      ← upperPart_eq_union_compl_shadeOfBip hP F]
  rw [hfun]
  exact hP.sUnion_range_boolInterval_lowerPart_upperPart

end ShadeToBip

/-! ### Cryptomorphism bijection -/

section Cryptomorphism

/-- Canonical cryptomorphism bijection between shade maps on a finite ground set `E` and
Boolean interval partitions of `Set E`. -/
def shadeMapEquivBooleanIntervalPartition (E : Type*) [Finite E] :
    {S : Set E → Set E // IsShadeMap S} ≃
      {P : Set (Set (Set E)) // Set.IsBooleanIntervalPartition P} where
  toFun S := ⟨bipOfShade S.1, isBooleanIntervalPartition_bipOfShade S.2⟩
  invFun P := ⟨shadeOfBip P.1, isShadeMap_shadeOfBip P.2⟩
  left_inv S := Subtype.ext (shadeOfBip_bipOfShade S.2)
  right_inv P := Subtype.ext (bipOfShade_shadeOfBip P.2)

/-- Definitional equality for `shadeMapEquivBooleanIntervalPartition`. -/
theorem shadeMapEquivBooleanIntervalPartition_def (E : Type*) [Finite E]
    (S : {S : Set E → Set E // IsShadeMap S}) :
    (shadeMapEquivBooleanIntervalPartition E S).1 = bipOfShade S.1 := by rfl

/-- Forward evaluation of `shadeMapEquivBooleanIntervalPartition`. -/
@[simp, grind =]
theorem coe_shadeMapEquivBooleanIntervalPartition_apply {E : Type*} [Finite E]
    (S : {S : Set E → Set E // IsShadeMap S}) :
    (shadeMapEquivBooleanIntervalPartition E S : Set (Set (Set E))) = bipOfShade S.1 := by rfl

/-- Inverse evaluation of `shadeMapEquivBooleanIntervalPartition`. -/
@[simp, grind =]
theorem coe_shadeMapEquivBooleanIntervalPartition_symm_apply {E : Type*} [Finite E]
    (P : {P : Set (Set (Set E)) // Set.IsBooleanIntervalPartition P}) :
    ((shadeMapEquivBooleanIntervalPartition E).symm P : Set E → Set E) = shadeOfBip P.1 := by
  rfl

end Cryptomorphism

end Papers.arxiv_2009_11527
