module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Tamás Schwarcz, "Rainbow
   and monochromatic circuits and cuts in binary matroids", arXiv:2012.05037,
   https://arxiv.org/abs/2012.05037v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidColoring.BaseOrderable
public import PaperLib.Combinatorics.MatroidColoring.GraphicReduction
public import PaperLib.Combinatorics.MatroidColoring.ListColoring
public import PaperLib.Combinatorics.MatroidColoring.RankPreservingReduction
public import PaperLib.Combinatorics.Polymatroid.MatroidMinor
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Standard Matroid Colorings, Minor Lemmas, and Circuit-Family Color Bounds

Foundational definitions and structural lemmas formalized under standard Lean axioms for rainbow
and monochromatic circuits and cuts in matroids, unit-capacity partition-matroid reductions,
standard colorings and their four-way equivalence, minor permanence of non-standard colorings, the
non-binary existence direction of the standard-coloring characterization of binary matroids, and
circuit-family bounds on the number of colors in bounded-multiplicity rainbow circuit-free
colorings.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2012_05037`:

* **Colorings and partition-matroid reductions**: `IsRainbowSet`, `IsMonochromaticSet`,
  `colorClass`, `numColors`, `IsRainbowCircuitFree`, `IsRainbowCutFree`, `IsRankPreservingColoring`,
  `coloringPartitionMatroid`, `isRainbowCircuitFree_iff_coloringPartitionMatroid_isReduction`,
  `exists_coloring_of_isUnitPartitionMatroid_isReduction`, and
  `exists_rankPreserving_coloring_of_isUnitPartitionMatroid_isReduction`.
* **Standard partitions and standard colorings**: `IsStandardPartition`, `IsStandardColoring`,
  `standardPartition_tfae`, `isStandardColoring_tfae`, `exists_isStandardPartition`, and
  `exists_isStandardColoring`.
* **Restriction/minor lemmas and non-binary direction**: `IsStandardColoring.restrict`,
  `exists_nonstandard_coloring_of_isFlat_restrict_or_contract`,
  `unif_two_four_exists_nonstandard_coloring`, and `exists_nonstandard_coloring_of_not_isBinary`.
* **Circuit-family bounds**: `numColors_bounds_of_isRainbowCircuitFree`.

## Source correspondence

In `binary_matroids.tex`:  and
 (`IsRainbowSet`, `IsMonochromaticSet`, `colorClass`, `numColors`,
`IsRainbowCircuitFree`, `IsRainbowCutFree`, `IsRankPreservingColoring`, `coloringPartitionMatroid`,
`isRainbowCircuitFree_iff_coloringPartitionMatroid_isReduction`,
`exists_coloring_of_isUnitPartitionMatroid_isReduction`, `exists_isStandardColoring`,
`unif_two_four_exists_nonstandard_coloring`);  and
(`IsStandardPartition`, `IsStandardColoring`, `standardPartition_tfae`, `isStandardColoring_tfae`,
and `_iff_{rk,isFlat,parallel}`); , ,
, and  (`IsStandardColoring.restrict`,
`exists_nonstandard_coloring_of_isFlat_{restrict,contract,restrict_or_contract}`,
`exists_nonstandard_coloring_of_not_isBinary`);
(`numColors_bounds_of_isRainbowCircuitFree`).

## Formalization Notes

None.
-/

@[expose] public section

open Set Function
open scoped Matroid

namespace Papers.arxiv_2012_05037

/-! ### 1. Colorings, Rainbow/Monochromatic Sets, and Partition-Matroid Reductions -/

section ColoringsAndReductions
variable {α γ δ : Type*}

/-- A subset `X : Set α` is *rainbow colored* under `c : α → γ` if `c` is injective on `X`. -/
def IsRainbowSet (c : α → γ) (X : Set α) : Prop := Set.InjOn c X
lemma isRainbowSet_def (c : α → γ) (X : Set α) : IsRainbowSet c X ↔ Set.InjOn c X := Iff.rfl
@[grind =] theorem isRainbowSet_iff {c : α → γ} {X : Set α} :
    IsRainbowSet c X ↔ ∀ ⦃x₁⦄, x₁ ∈ X → ∀ ⦃x₂⦄, x₂ ∈ X → c x₁ = c x₂ → x₁ = x₂ := Iff.rfl
lemma IsRainbowSet.mono {c : α → γ} {X Y : Set α} (hY : IsRainbowSet c Y) (hXY : X ⊆ Y) :
    IsRainbowSet c X := Set.InjOn.mono hXY hY
@[simp] lemma isRainbowSet_empty (c : α → γ) : IsRainbowSet c ∅ := Set.injOn_empty c
@[simp] lemma isRainbowSet_singleton (c : α → γ) (e : α) : IsRainbowSet c {e} :=
  Set.injOn_singleton c e
lemma isRainbowSet_comp_iff_of_injOn {c : α → γ} {f : γ → δ} {X : Set α}
    (hf : Set.InjOn f (c '' X)) : IsRainbowSet (f ∘ c) X ↔ IsRainbowSet c X :=
  ⟨fun h _ hx₁ _ hx₂ heq ↦ h hx₁ hx₂ (congr_arg f heq),
   fun h _ hx₁ _ hx₂ heq ↦ h hx₁ hx₂ (hf (mem_image_of_mem c hx₁) (mem_image_of_mem c hx₂) heq)⟩

/-- A subset `X : Set α` is *monochromatic* under `c : α → γ` if one color is assigned on `X`. -/
def IsMonochromaticSet (c : α → γ) (X : Set α) : Prop := ∃ k : γ, ∀ x ∈ X, c x = k
lemma isMonochromaticSet_def (c : α → γ) (X : Set α) :
    IsMonochromaticSet c X ↔ ∃ k : γ, ∀ x ∈ X, c x = k := Iff.rfl
@[grind =] theorem isMonochromaticSet_iff {c : α → γ} {X : Set α} :
    IsMonochromaticSet c X ↔ ∃ k : γ, ∀ x ∈ X, c x = k := Iff.rfl
lemma IsMonochromaticSet.mono {c : α → γ} {X Y : Set α} (hY : IsMonochromaticSet c Y)
    (hXY : X ⊆ Y) : IsMonochromaticSet c X := let ⟨k, hk⟩ := hY; ⟨k, fun x hx ↦ hk x (hXY hx)⟩
@[simp] lemma isMonochromaticSet_singleton (c : α → γ) (e : α) : IsMonochromaticSet c {e} :=
  ⟨c e, fun _ hx ↦ congr_arg c (mem_singleton_iff.mp hx)⟩
lemma isMonochromaticSet_iff_of_nonempty {c : α → γ} {X : Set α} (hne : X.Nonempty) :
    IsMonochromaticSet c X ↔ ∀ x ∈ X, ∀ y ∈ X, c x = c y :=
  ⟨fun ⟨_, hk⟩ x hx y hy ↦ (hk x hx).trans (hk y hy).symm,
   fun h ↦ ⟨c hne.some, fun x hx ↦ h x hx hne.some hne.some_mem⟩⟩

/-- The `k`-th color class `{e ∈ M.E | c e = k}` of a coloring `c : α → γ` on `M : Matroid α`. -/
def colorClass (M : Matroid α) (c : α → γ) (k : γ) : Set α := {e ∈ M.E | c e = k}
lemma colorClass_def (M : Matroid α) (c : α → γ) (k : γ) :
    colorClass M c k = {e ∈ M.E | c e = k} := rfl
@[simp, grind =] lemma mem_colorClass_iff {M : Matroid α} {c : α → γ} {k : γ} {e : α} :
    e ∈ colorClass M c k ↔ e ∈ M.E ∧ c e = k := Iff.rfl
lemma colorClass_subset_ground (M : Matroid α) (c : α → γ) (k : γ) :
    colorClass M c k ⊆ M.E := fun _ h ↦ h.1
@[simp, grind =] lemma colorClass_dual (M : Matroid α) (c : α → γ) (k : γ) :
    colorClass M✶ c k = colorClass M c k := rfl
@[simp, grind =] lemma colorClass_restrict (M : Matroid α) (R : Set α) (c : α → γ) (k : γ) :
    colorClass (M ↾ R) c k = {e ∈ R | c e = k} := rfl
lemma colorClass_isMonochromaticSet (M : Matroid α) (c : α → γ) (k : γ) :
    IsMonochromaticSet c (colorClass M c k) := ⟨k, fun _ h ↦ h.2⟩
lemma isMonochromaticSet_iff_exists_subset_colorClass {M : Matroid α} {c : α → γ} {X : Set α}
    (hXE : X ⊆ M.E) : IsMonochromaticSet c X ↔ ∃ k : γ, X ⊆ colorClass M c k :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, fun x hx ↦ ⟨hXE hx, hk x hx⟩⟩, fun ⟨k, hk⟩ ↦ ⟨k, fun _ hx ↦ (hk hx).2⟩⟩
lemma pairwise_disjoint_colorClass (M : Matroid α) (c : α → γ) :
    Pairwise (Disjoint on colorClass M c) :=
  fun _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
@[simp] lemma iUnion_colorClass (M : Matroid α) (c : α → γ) :
    (⋃ k, colorClass M c k) = M.E := by ext e; simp
lemma colorClass_nonempty_iff {M : Matroid α} {c : α → γ} {k : γ} :
    (colorClass M c k).Nonempty ↔ k ∈ c '' M.E :=
  ⟨fun ⟨e, he, hce⟩ ↦ ⟨e, he, hce⟩, fun ⟨e, he, hce⟩ ↦ ⟨e, he, hce⟩⟩

/-- Number of distinct colors `(c '' M.E).ncard` used by `c` on the ground set of `M`. -/
noncomputable def numColors (M : Matroid α) (c : α → γ) : ℕ := (c '' M.E).ncard
lemma numColors_def (M : Matroid α) (c : α → γ) : numColors M c = (c '' M.E).ncard := rfl
@[simp, grind =] lemma numColors_dual (M : Matroid α) (c : α → γ) :
    numColors M✶ c = numColors M c := rfl
@[simp, grind =] lemma numColors_restrict (M : Matroid α) (R : Set α) (c : α → γ) :
    numColors (M ↾ R) c = (c '' R).ncard := rfl
lemma numColors_comp_of_injOn {M : Matroid α} {c : α → γ} {f : γ → δ}
    (hf : Set.InjOn f (c '' M.E)) : numColors M (f ∘ c) = numColors M c := by
  rw [numColors_def, numColors_def, Set.image_comp, hf.ncard_image]

/-- A coloring `c : α → γ` of `M` is *rainbow circuit-free* if `M` has no rainbow circuit. -/
def IsRainbowCircuitFree (M : Matroid α) (c : α → γ) : Prop :=
  ∀ ⦃C : Set α⦄, M.IsCircuit C → ¬ IsRainbowSet c C
lemma isRainbowCircuitFree_def (M : Matroid α) (c : α → γ) :
    IsRainbowCircuitFree M c ↔ ∀ ⦃C : Set α⦄, M.IsCircuit C → ¬ IsRainbowSet c C := Iff.rfl
@[grind =] theorem isRainbowCircuitFree_iff {M : Matroid α} {c : α → γ} :
    IsRainbowCircuitFree M c ↔ ∀ ⦃C : Set α⦄, M.IsCircuit C → ¬ IsRainbowSet c C := Iff.rfl

/-- A coloring `c : α → γ` of `M` is *rainbow cut-free* if `M` has no rainbow cocircuit (cut). -/
def IsRainbowCutFree (M : Matroid α) (c : α → γ) : Prop :=
  ∀ ⦃K : Set α⦄, M.IsCocircuit K → ¬ IsRainbowSet c K
lemma isRainbowCutFree_def (M : Matroid α) (c : α → γ) :
    IsRainbowCutFree M c ↔ ∀ ⦃K : Set α⦄, M.IsCocircuit K → ¬ IsRainbowSet c K := Iff.rfl
@[grind =] theorem isRainbowCutFree_iff {M : Matroid α} {c : α → γ} :
    IsRainbowCutFree M c ↔ ∀ ⦃K : Set α⦄, M.IsCocircuit K → ¬ IsRainbowSet c K := Iff.rfl

/-- A coloring `c : α → γ` of `M` is *rank-preserving* if `numColors M c = M.rank`. -/
def IsRankPreservingColoring (M : Matroid α) (c : α → γ) : Prop := numColors M c = M.rank
lemma isRankPreservingColoring_def (M : Matroid α) (c : α → γ) :
    IsRankPreservingColoring M c ↔ numColors M c = M.rank := Iff.rfl
@[grind =] theorem isRankPreservingColoring_iff {M : Matroid α} {c : α → γ} :
    IsRankPreservingColoring M c ↔ numColors M c = M.rank := Iff.rfl

/-- Every matroid admitting a rainbow circuit-free coloring is loopless. -/
theorem IsRainbowCircuitFree.loopless {M : Matroid α} {c : α → γ} (h : IsRainbowCircuitFree M c) :
    M.Loopless := Matroid.loopless_iff_forall_not_isLoop.mpr fun e _ hl ↦
  h hl.isCircuit (isRainbowSet_singleton c e)

/-- Every rainbow subset of `M.E` under a rainbow circuit-free coloring is independent in `M`. -/
theorem IsRainbowCircuitFree.indep_of_isRainbowSet {M : Matroid α} {c : α → γ}
    (h : IsRainbowCircuitFree M c) {X : Set α} (hXE : X ⊆ M.E) (hrb : IsRainbowSet c X) :
    M.Indep X :=
  Matroid.indep_iff_forall_subset_not_isCircuit'.mpr ⟨fun _ hCX hC ↦ h hC (hrb.mono hCX), hXE⟩

/-- `c` is rainbow circuit-free on `M` iff every rainbow subset of `M.E` is independent in `M`. -/
theorem isRainbowCircuitFree_iff_forall_isRainbowSet_indep {M : Matroid α} {c : α → γ} :
    IsRainbowCircuitFree M c ↔ ∀ ⦃X : Set α⦄, X ⊆ M.E → IsRainbowSet c X → M.Indep X :=
  ⟨fun h _ hXE hrb ↦ h.indep_of_isRainbowSet hXE hrb,
   fun h _ hC hrb ↦ hC.not_indep (h hC.subset_ground hrb)⟩

private lemma exists_rainbow_subset_image_eq {c : α → γ} (X : Set α) :
    ∃ I ⊆ X, IsRainbowSet c I ∧ c '' I = c '' X := by
  classical
  let pick : c '' X → α := fun y ↦ Classical.choose y.2
  have hpick (y : c '' X) : pick y ∈ X ∧ c (pick y) = y.1 := Classical.choose_spec y.2
  refine ⟨Set.range pick, by rintro _ ⟨y, rfl⟩; exact (hpick y).1, ?_,
    Subset.antisymm (Set.image_mono (by rintro _ ⟨y, rfl⟩; exact (hpick y).1)) ?_⟩
  · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ heq
    exact congr_arg pick (Subtype.ext ((hpick y₁).2.symm.trans (heq.trans (hpick y₂).2)))
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨pick ⟨c x, x, hx, rfl⟩, ⟨⟨c x, x, hx, rfl⟩, rfl⟩, (hpick ⟨c x, x, hx, rfl⟩).2⟩

/-- Under a rainbow circuit-free coloring of finite `M`, `(c '' X).ncard ≤ M.rk X` for `X ⊆ M.E`. -/
theorem IsRainbowCircuitFree.ncard_image_le_rk {M : Matroid α} [M.Finite] {c : α → γ}
    (h : IsRainbowCircuitFree M c) {X : Set α} (hXE : X ⊆ M.E) : (c '' X).ncard ≤ M.rk X := by
  obtain ⟨I, hIX, hrb, himg⟩ := exists_rainbow_subset_image_eq (c := c) X
  have hI := h.indep_of_isRainbowSet (hIX.trans hXE) hrb
  rw [← himg, Set.InjOn.ncard_image hrb, ← hI.rk_eq_ncard]; exact M.rk_mono hIX

/-- Every rainbow circuit-free coloring of a finite matroid uses at most `M.rank` colors. -/
theorem IsRainbowCircuitFree.numColors_le_rank {M : Matroid α} [M.Finite] {c : α → γ}
    (h : IsRainbowCircuitFree M c) : numColors M c ≤ M.rank := by
  rw [numColors_def, ← M.rk_ground]; exact h.ncard_image_le_rk Subset.rfl

/-- Restricting `M` to `R ⊆ M.E` preserves `IsRainbowCircuitFree`. -/
theorem IsRainbowCircuitFree.restrict {M : Matroid α} {c : α → γ}
    (h : IsRainbowCircuitFree M c) {R : Set α} (hR : R ⊆ M.E) : IsRainbowCircuitFree (M ↾ R) c :=
  isRainbowCircuitFree_iff_forall_isRainbowSet_indep.mpr fun _ hXR hrb ↦
    Matroid.restrict_indep_iff.mpr ⟨h.indep_of_isRainbowSet (hXR.trans hR) hrb, hXR⟩

/-- Duality between rainbow cut-free colorings of `M` and rainbow circuit-free colorings of `M✶`. -/
theorem isRainbowCutFree_iff_dual_isRainbowCircuitFree {M : Matroid α} {c : α → γ} :
    IsRainbowCutFree M c ↔ IsRainbowCircuitFree M✶ c := Iff.rfl
@[simp, grind =] theorem dual_isRainbowCircuitFree_iff_isRainbowCutFree {M : Matroid α}
    {c : α → γ} : IsRainbowCircuitFree M✶ c ↔ IsRainbowCutFree M c := Iff.rfl
/-- A coloring of `M✶` is rainbow cut-free iff it is rainbow circuit-free on `M`. -/
@[simp, grind =] theorem dual_isRainbowCutFree_iff_isRainbowCircuitFree {M : Matroid α}
    {c : α → γ} : IsRainbowCutFree M✶ c ↔ IsRainbowCircuitFree M c := by
  simp only [isRainbowCutFree_def, isRainbowCircuitFree_def, Matroid.isCocircuit_def,
    Matroid.dual_dual]

private lemma pairwise_disjoint_colorClass_image (M : Matroid α) (c : α → γ) :
    Pairwise (Disjoint on fun k : c '' M.E ↦ colorClass M c k.1) :=
  fun _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Subtype.ext (h₁.2.symm.trans h₂.2))
private lemma ground_subset_iUnion_colorClass_image (M : Matroid α) (c : α → γ) :
    M.E ⊆ ⋃ k : c '' M.E, colorClass M c k.1 :=
  fun e he ↦ mem_iUnion.mpr ⟨⟨c e, e, he, rfl⟩, he, rfl⟩

/-- The unit-capacity partition matroid on `M.E` whose blocks are the nonempty color classes. -/
def coloringPartitionMatroid (M : Matroid α) (c : α → γ) : Matroid α :=
  Matroid.partitionMatroid M.E (fun k : c '' M.E ↦ colorClass M c k.1) (fun _ ↦ 1)
    (by exact pairwise_disjoint_colorClass_image M c)
lemma coloringPartitionMatroid_def (M : Matroid α) (c : α → γ) :
    coloringPartitionMatroid M c =
      Matroid.partitionMatroid M.E (fun k : c '' M.E ↦ colorClass M c k.1) (fun _ ↦ 1)
        (by exact pairwise_disjoint_colorClass_image M c) := rfl
@[simp, grind =] theorem coloringPartitionMatroid_ground (M : Matroid α) (c : α → γ) :
    (coloringPartitionMatroid M c).E = M.E := rfl

/-- A set `I` is independent in `coloringPartitionMatroid M c` iff `I ⊆ M.E` and `I` is rainbow. -/
@[simp, grind =] theorem coloringPartitionMatroid_indep_iff {M : Matroid α} {c : α → γ}
    {I : Set α} : (coloringPartitionMatroid M c).Indep I ↔ I ⊆ M.E ∧ IsRainbowSet c I := by
  rw [coloringPartitionMatroid_def,
    Matroid.partitionMatroid_indep_iff_of_subset (ground_subset_iUnion_colorClass_image M c)]
  refine and_congr_right fun hIE ↦ ⟨fun h _ hx₁ _ hx₂ heq ↦ ?_, fun h k ↦ ?_⟩
  · have h1 := h ⟨c _, _, hIE hx₁, rfl⟩; rw [Nat.cast_one, Set.encard_le_one_iff] at h1
    exact h1 _ _ ⟨hx₁, hIE hx₁, rfl⟩ ⟨hx₂, hIE hx₂, heq.symm⟩
  · rw [Nat.cast_one, Set.encard_le_one_iff]
    exact fun _ _ hx₁ hx₂ ↦ h hx₁.1 hx₂.1 (hx₁.2.2.trans hx₂.2.2.symm)

/-- `coloringPartitionMatroid M c` is a unit-capacity partition matroid. -/
theorem coloringPartitionMatroid_isUnitPartitionMatroid (M : Matroid α) (c : α → γ) :
    (coloringPartitionMatroid M c).IsUnitPartitionMatroid :=
  Matroid.isUnitPartitionMatroid_partitionMatroid_one M.E _
    (pairwise_disjoint_colorClass_image M c) (ground_subset_iUnion_colorClass_image M c)
/-- `coloringPartitionMatroid M c` is loopless. -/
theorem coloringPartitionMatroid_loopless (M : Matroid α) (c : α → γ) :
    (coloringPartitionMatroid M c).Loopless :=
  (coloringPartitionMatroid_isUnitPartitionMatroid M c).loopless
/-- Looplessness instance for `coloringPartitionMatroid M c`. -/
instance instLooplessColoringPartitionMatroid (M : Matroid α) (c : α → γ) :
    (coloringPartitionMatroid M c).Loopless := coloringPartitionMatroid_loopless M c
/-- Finiteness instance for `coloringPartitionMatroid M c` when `M` is finite. -/
instance instFiniteColoringPartitionMatroid (M : Matroid α) [M.Finite] (c : α → γ) :
    (coloringPartitionMatroid M c).Finite := ⟨M.ground_finite⟩

/-- For finite `M` and `X ⊆ M.E`, `(coloringPartitionMatroid M c).rk X = (c '' X).ncard`. -/
theorem coloringPartitionMatroid_rk_eq {M : Matroid α} [M.Finite] {c : α → γ} {X : Set α}
    (hX : X ⊆ M.E) : (coloringPartitionMatroid M c).rk X = (c '' X).ncard := by
  apply le_antisymm
  · obtain ⟨B, hB⟩ := (coloringPartitionMatroid M c).exists_isBasis X hX
    rw [hB.rk_eq_ncard, ← Set.InjOn.ncard_image (coloringPartitionMatroid_indep_iff.mp hB.indep).2]
    exact Set.ncard_le_ncard (Set.image_mono hB.subset) ((M.set_finite X hX).image c)
  · obtain ⟨I, hIX, hrb, himg⟩ := exists_rainbow_subset_image_eq (c := c) X
    have hI := coloringPartitionMatroid_indep_iff.mpr ⟨hIX.trans hX, hrb⟩
    rw [← himg, Set.InjOn.ncard_image hrb, ← hI.rk_eq_ncard]
    exact (coloringPartitionMatroid M c).rk_mono hIX

/-- For any finite matroid `M`, `(coloringPartitionMatroid M c).rank = numColors M c`. -/
theorem coloringPartitionMatroid_rank_eq_numColors (M : Matroid α) [M.Finite] (c : α → γ) :
    (coloringPartitionMatroid M c).rank = numColors M c := by
  rw [← Matroid.rk_ground, coloringPartitionMatroid_ground,
    coloringPartitionMatroid_rk_eq Subset.rfl, numColors_def]

/-- **Colorings–Reducibility Equivalence**: `c` is rainbow circuit-free on `M` iff
`coloringPartitionMatroid M c` is a reduction of `M`. -/
theorem isRainbowCircuitFree_iff_coloringPartitionMatroid_isReduction {M : Matroid α}
    {c : α → γ} : IsRainbowCircuitFree M c ↔ (coloringPartitionMatroid M c).IsReduction M := by
  rw [isRainbowCircuitFree_iff_forall_isRainbowSet_indep, Matroid.isReduction_def,
    coloringPartitionMatroid_ground]
  exact ⟨fun h ↦ ⟨rfl, fun I hI ↦
      let ⟨hIE, hrb⟩ := coloringPartitionMatroid_indep_iff.mp hI; h hIE hrb⟩,
    fun ⟨_, h⟩ I hIE hrb ↦ h I (coloringPartitionMatroid_indep_iff.mpr ⟨hIE, hrb⟩)⟩

/-- On finite `M`, `c` is rank-preserving rainbow circuit-free iff `coloringPartitionMatroid M c`
is a rank-preserving reduction of `M`. -/
theorem isRainbowCircuitFree_and_isRankPreservingColoring_iff {M : Matroid α} [M.Finite]
    {c : α → γ} : IsRainbowCircuitFree M c ∧ IsRankPreservingColoring M c ↔
      (coloringPartitionMatroid M c).IsReduction M ∧
        (coloringPartitionMatroid M c).rank = M.rank := by
  rw [isRainbowCircuitFree_iff_coloringPartitionMatroid_isReduction,
    isRankPreservingColoring_def, coloringPartitionMatroid_rank_eq_numColors]

/-- Every reduction `N` of `M` to a unit-capacity partition matroid arises as
`coloringPartitionMatroid M c` for a rainbow circuit-free coloring `c : α → Set α`. -/
theorem exists_coloring_of_isUnitPartitionMatroid_isReduction {M N : Matroid α}
    (hU : N.IsUnitPartitionMatroid) (hred : N.IsReduction M) :
    ∃ c : α → Set α, IsRainbowCircuitFree M c ∧ N = coloringPartitionMatroid M c := by
  classical
  obtain ⟨S, hS, _, hcov, hN⟩ := hU; have hNE : N.E = M.E := hred.1
  let c : α → Set α := fun e ↦
    if he : e ∈ N.E then Classical.choose (Set.mem_sUnion.mp (hcov.symm ▸ he)) else ∅
  have hc_spec {e : α} (he : e ∈ N.E) : c e ∈ S ∧ e ∈ c e := by
    simpa [c, he] using Classical.choose_spec (Set.mem_sUnion.mp (hcov.symm ▸ he))
  have hN_eq : N = coloringPartitionMatroid M c := by
    refine Matroid.ext_indep hNE fun I (hIN : I ⊆ N.E) ↦ ?_
    have hIM : I ⊆ M.E := by rw [← hNE]; exact hIN
    conv_lhs => rw [hN]
    rw [Matroid.partitionMatroid_indep_iff_of_subset (by rw [← Set.sUnion_eq_iUnion, hcov]),
      coloringPartitionMatroid_indep_iff, and_iff_right hIN, and_iff_right hIM]
    refine ⟨fun h _ hx₁ _ hx₂ hce ↦ ?_, fun hrb B ↦ ?_⟩
    · obtain ⟨hcS₁, hx₁c⟩ := hc_spec (hIN hx₁); obtain ⟨_, hx₂c⟩ := hc_spec (hIN hx₂)
      have h1 := h ⟨_, hcS₁⟩; rw [Nat.cast_one, Set.encard_le_one_iff] at h1
      exact h1 _ _ ⟨hx₁, hx₁c⟩ ⟨hx₂, by dsimp only; rwa [hce]⟩
    · rw [Nat.cast_one, Set.encard_le_one_iff]
      rintro x₁ x₂ ⟨hx₁I, hx₁B⟩ ⟨hx₂I, hx₂B⟩
      obtain ⟨hcS₁, hx₁c⟩ := hc_spec (hIN hx₁I); obtain ⟨hcS₂, hx₂c⟩ := hc_spec (hIN hx₂I)
      have heq₁ : c x₁ = B.1 := by_contra fun hne ↦ (hS hcS₁ B.2 hne).le_bot ⟨hx₁c, hx₁B⟩
      have heq₂ : c x₂ = B.1 := by_contra fun hne ↦ (hS hcS₂ B.2 hne).le_bot ⟨hx₂c, hx₂B⟩
      exact hrb hx₁I hx₂I (heq₁.trans heq₂.symm)
  exact ⟨c, isRainbowCircuitFree_iff_coloringPartitionMatroid_isReduction.mpr (by rwa [← hN_eq]),
    hN_eq⟩

/-- Every rank-preserving reduction `N` of finite `M` to a unit-capacity partition matroid arises
from a rank-preserving rainbow circuit-free coloring `c : α → Set α`. -/
theorem exists_rankPreserving_coloring_of_isUnitPartitionMatroid_isReduction {M N : Matroid α}
    [M.Finite] (hU : N.IsUnitPartitionMatroid) (hred : N.IsReduction M) (hrank : N.rank = M.rank) :
    ∃ c : α → Set α, IsRainbowCircuitFree M c ∧ IsRankPreservingColoring M c ∧
      N = coloringPartitionMatroid M c := by
  obtain ⟨c, hrcf, hN_eq⟩ := exists_coloring_of_isUnitPartitionMatroid_isReduction hU hred
  refine ⟨c, hrcf, ?_, hN_eq⟩
  rw [isRankPreservingColoring_def, ← coloringPartitionMatroid_rank_eq_numColors, ← hN_eq, hrank]

end ColoringsAndReductions

/-! ### 2. Standard Partitions, Standard Colorings, and Four-Way Equivalences -/

section StandardColorings
variable {α γ δ : Type*}

/-- An indexed family `S : Fin M.rank → Set α` is a *standard partition* of `M` if its blocks
partition `M.E` and `S i` is a cocircuit (cut) of `M ↾ (⋃ j ≤ i, S j)` for every `i : Fin M.rank`.
-/
def IsStandardPartition (M : Matroid α) (S : Fin M.rank → Set α) : Prop :=
  Pairwise (Disjoint on S) ∧ (⋃ i, S i) = M.E ∧
    ∀ i : Fin M.rank, (M ↾ (⋃ j ≤ i, S j)).IsCocircuit (S i)
lemma isStandardPartition_def (M : Matroid α) (S : Fin M.rank → Set α) :
    IsStandardPartition M S ↔ Pairwise (Disjoint on S) ∧ (⋃ i, S i) = M.E ∧
      ∀ i : Fin M.rank, (M ↾ (⋃ j ≤ i, S j)).IsCocircuit (S i) := Iff.rfl
@[grind =] theorem isStandardPartition_iff {M : Matroid α} {S : Fin M.rank → Set α} :
    IsStandardPartition M S ↔ Pairwise (Disjoint on S) ∧ (⋃ i, S i) = M.E ∧
      ∀ i : Fin M.rank, (M ↾ (⋃ j ≤ i, S j)).IsCocircuit (S i) := Iff.rfl

/-- A coloring `c : α → γ` of `M` is *standard* if the nonempty color classes of `c` on `M.E` can
be bijectively indexed by `Fin M.rank` so as to form a standard partition of `M`. -/
def IsStandardColoring (M : Matroid α) (c : α → γ) : Prop :=
  ∃ k : Fin M.rank → γ, Function.Injective k ∧ Set.range k = c '' M.E ∧
    IsStandardPartition M (fun i ↦ colorClass M c (k i))
lemma isStandardColoring_def (M : Matroid α) (c : α → γ) :
    IsStandardColoring M c ↔ ∃ k : Fin M.rank → γ, Function.Injective k ∧ Set.range k = c '' M.E ∧
      IsStandardPartition M (fun i ↦ colorClass M c (k i)) := Iff.rfl
@[grind =] theorem isStandardColoring_iff {M : Matroid α} {c : α → γ} :
    IsStandardColoring M c ↔ ∃ k : Fin M.rank → γ, Function.Injective k ∧ Set.range k = c '' M.E ∧
      IsStandardPartition M (fun i ↦ colorClass M c (k i)) := Iff.rfl

private lemma isRankPreserving_of_range {M : Matroid α} {c : α → γ} {k : Fin M.rank → γ}
    (hkinj : Function.Injective k) (hkrange : Set.range k = c '' M.E) :
    IsRankPreservingColoring M c := by
  rw [isRankPreservingColoring_def, numColors_def, ← hkrange, Set.ncard_range_of_injective hkinj,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every standard coloring uses exactly `M.rank` colors on `M.E`. -/
theorem IsStandardColoring.isRankPreservingColoring {M : Matroid α} {c : α → γ}
    (h : IsStandardColoring M c) : IsRankPreservingColoring M c :=
  let ⟨_, hkinj, hkrange, _⟩ := h; isRankPreserving_of_range hkinj hkrange

private lemma union_sdiff_of_subset' {A B : Set α} (hAB : A ⊆ B) : A ∪ (B \ A) = B := by
  ext x; simp only [mem_union, mem_sdiff]
  exact ⟨fun h ↦ h.elim (fun hx ↦ hAB hx) And.left,
    fun hx ↦ (em (x ∈ A)).elim Or.inl fun hxA ↦ Or.inr ⟨hx, hxA⟩⟩
private lemma prefix_union_lt_union_self {r : ℕ} (S : Fin r → Set α) (i : Fin r) :
    (⋃ j < i, S j) ∪ S i = ⋃ j ≤ i, S j := by
  ext x; simp only [mem_union, mem_iUnion, exists_prop]
  exact ⟨fun h ↦ h.elim (fun ⟨j, hj, hx⟩ ↦ ⟨j, hj.le, hx⟩) (fun hx ↦ ⟨i, le_rfl, hx⟩),
    fun ⟨j, hj, hx⟩ ↦ (lt_or_eq_of_le hj).elim (fun hlt ↦ Or.inl ⟨j, hlt, hx⟩)
      (fun heq ↦ Or.inr (heq ▸ hx))⟩
private lemma disjoint_prefix_lt_self {r : ℕ} {S : Fin r → Set α}
    (hdisj : Pairwise (Disjoint on S)) (i : Fin r) : Disjoint (⋃ j < i, S j) (S i) :=
  disjoint_iUnion_left.mpr fun _ ↦ disjoint_iUnion_left.mpr fun hj ↦ hdisj hj.ne
private lemma prefix_lt_subset_le {r : ℕ} (S : Fin r → Set α) (i : Fin r) :
    (⋃ j < i, S j) ⊆ ⋃ j ≤ i, S j := by
  rw [← prefix_union_lt_union_self S i]; exact subset_union_left
private lemma prefix_le_sdiff_self {r : ℕ} {S : Fin r → Set α}
    (hdisj : Pairwise (Disjoint on S)) (i : Fin r) :
    (⋃ j ≤ i, S j) \ S i = ⋃ j < i, S j := by
  rw [← prefix_union_lt_union_self S i,
    Set.union_sdiff_cancel_right (disjoint_prefix_lt_self hdisj i).inter_eq.subset]
private lemma prefix_le_sdiff_prefix_lt {r : ℕ} {S : Fin r → Set α}
    (hdisj : Pairwise (Disjoint on S)) (i : Fin r) :
    (⋃ j ≤ i, S j) \ (⋃ j < i, S j) = S i := by
  rw [← prefix_union_lt_union_self S i, union_comm,
    Set.union_sdiff_cancel_right (disjoint_prefix_lt_self hdisj i).symm.inter_eq.subset]
private lemma prefix_lt_zero {r : ℕ} (S : Fin r → Set α) (h0 : 0 < r) :
    (⋃ j < (⟨0, h0⟩ : Fin r), S j) = ∅ := by
  ext x; simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists, Fin.lt_def]
  intro _ hj _; exact Nat.not_lt_zero _ hj
private lemma prefix_le_zero {r : ℕ} (S : Fin r → Set α) (h0 : 0 < r) :
    (⋃ j ≤ (⟨0, h0⟩ : Fin r), S j) = S ⟨0, h0⟩ := by
  rw [← prefix_union_lt_union_self S ⟨0, h0⟩, prefix_lt_zero S h0, empty_union]
private lemma prefix_lt_succ {r : ℕ} (S : Fin r → Set α) {m : ℕ} (hm : m + 1 < r) :
    (⋃ j < (⟨m + 1, hm⟩ : Fin r), S j) = ⋃ j ≤ (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin r), S j := by
  ext x; simp only [mem_iUnion, exists_prop, Fin.lt_def, Fin.le_def]
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦ Nat.lt_succ_iff
private lemma prefix_le_subset_ground {M : Matroid α} {S : Fin M.rank → Set α}
    (hunion : (⋃ i, S i) = M.E) (i : Fin M.rank) : (⋃ j ≤ i, S j) ⊆ M.E := by
  rw [← hunion]; exact iUnion₂_subset fun j _ ↦ subset_iUnion S j
private lemma prefix_lt_subset_ground {M : Matroid α} {S : Fin M.rank → Set α}
    (hunion : (⋃ i, S i) = M.E) (i : Fin M.rank) : (⋃ j < i, S j) ⊆ M.E := by
  rw [← hunion]; exact iUnion₂_subset fun j _ ↦ subset_iUnion S j

private lemma standardPartition_cocircuit_imp_rk_and_no_rainbow {M : Matroid α} [M.Finite]
    {S : Fin M.rank → Set α} (hdisj : Pairwise (Disjoint on S)) (hunion : (⋃ i, S i) = M.E)
    (hcoc : ∀ i : Fin M.rank, (M ↾ (⋃ j ≤ i, S j)).IsCocircuit (S i)) :
    (∀ ⦃C : Set α⦄, M.IsCircuit C → ¬ ∀ i, (C ∩ S i).Subsingleton) ∧
      ∀ i : Fin M.rank, M.rk (⋃ j ≤ i, S j) = i.1 + 1 := by
  have hstep : ∀ i : Fin M.rank, M.rk (⋃ j ≤ i, S j) = M.rk (⋃ j < i, S j) + 1 := fun i ↦ by
    have hU_fin : (M ↾ (⋃ j ≤ i, S j)).Finite := ⟨M.set_finite _ (prefix_le_subset_ground hunion i)⟩
    have hhyp := (Matroid.isCocircuit_iff_compl_isHyperplane.mp (hcoc i)).1
    rw [Matroid.restrict_ground_eq, prefix_le_sdiff_self hdisj i,
      Matroid.isHyperplane_iff_rk_add_one_eq_rank,
      Matroid.restrict_rk_eq M (prefix_lt_subset_le S i),
      ← Matroid.rk_ground (M := M ↾ (⋃ j ≤ i, S j)), Matroid.restrict_ground_eq,
      Matroid.restrict_rk_eq M Subset.rfl] at hhyp
    exact hhyp.2.symm
  have hrk_nat (m : ℕ) (hm : m < M.rank) : M.rk (⋃ j ≤ (⟨m, hm⟩ : Fin M.rank), S j) = m + 1 := by
    induction m with
    | zero => rw [hstep ⟨0, hm⟩, prefix_lt_zero S hm, Matroid.rk_empty, zero_add]
    | succ m ih => rw [hstep ⟨m + 1, hm⟩, prefix_lt_succ S hm, ih (Nat.lt_of_succ_lt hm)]
  refine ⟨fun C hC hsub ↦ ?_, fun i ↦ hrk_nat i.1 i.2⟩
  classical
  obtain ⟨x₀, hx₀C⟩ := hC.nonempty
  obtain ⟨j₀, hx₀j₀⟩ := mem_iUnion.mp (hunion ▸ hC.subset_ground hx₀C)
  let s : Finset (Fin M.rank) := Finset.univ.filter (fun i ↦ (C ∩ S i).Nonempty)
  have hs_ne : s.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀, hx₀C, hx₀j₀⟩⟩
  let i₀ : Fin M.rank := s.max' hs_ne
  obtain ⟨e, heCS⟩ : (C ∩ S i₀).Nonempty := (Finset.mem_filter.mp (s.max'_mem hs_ne)).2
  have hCU : C ⊆ ⋃ j ≤ i₀, S j := fun x hxC ↦ by
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hunion ▸ hC.subset_ground hxC)
    exact mem_iUnion₂.mpr
      ⟨j, s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxC, hxj⟩), hxj⟩
  have hC_res : (M ↾ (⋃ j ≤ i₀, S j)).IsCircuit C :=
    (Matroid.restrict_isCircuit_iff (prefix_le_subset_ground hunion i₀)).mpr ⟨hC, hCU⟩
  exact hC_res.inter_isCocircuit_ne_singleton (hcoc i₀) ((hsub i₀).eq_singleton_of_mem heCS)

private lemma standardPartition_rk_imp_isFlat {M : Matroid α} [M.Finite]
    {S : Fin M.rank → Set α} (hdisj : Pairwise (Disjoint on S)) (hunion : (⋃ i, S i) = M.E)
    (hrcf : ∀ ⦃C : Set α⦄, M.IsCircuit C → ¬ ∀ i, (C ∩ S i).Subsingleton)
    (hrk : ∀ i : Fin M.rank, M.rk (⋃ j ≤ i, S j) = i.1 + 1) :
    (∀ i : Fin M.rank, (S i).Nonempty) ∧ ∀ i : Fin M.rank, M.IsFlat (⋃ j ≤ i, S j) := by
  have hind_trans : ∀ ⦃I : Set α⦄, I ⊆ M.E → (∀ i, (I ∩ S i).Subsingleton) → M.Indep I :=
    fun I hIE hsub ↦ Matroid.indep_iff_forall_subset_not_isCircuit'.mpr
      ⟨fun C hCI hC ↦ hrcf hC fun i ↦ (hsub i).anti (inter_subset_inter_left _ hCI), hIE⟩
  have hne : ∀ i : Fin M.rank, (S i).Nonempty := fun ⟨m, hm⟩ ↦ by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rcases m with _ | m
    · have h0 : M.rk (⋃ j ≤ (⟨0, hm⟩ : Fin M.rank), S j) = 0 + 1 := hrk ⟨0, hm⟩
      rw [prefix_le_zero S hm, hemp, Matroid.rk_empty] at h0; omega
    · have h1 : M.rk (⋃ j ≤ (⟨m + 1, hm⟩ : Fin M.rank), S j) = (m + 1) + 1 := hrk ⟨m + 1, hm⟩
      have h2 : M.rk (⋃ j ≤ (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin M.rank), S j) = m + 1 :=
        hrk ⟨m, Nat.lt_of_succ_lt hm⟩
      rw [← prefix_union_lt_union_self S ⟨m + 1, hm⟩, prefix_lt_succ S hm, hemp, union_empty,
        h2] at h1
      omega
  refine ⟨hne, fun i ↦ ?_⟩
  rw [Matroid.isFlat_iff_closure_eq]
  refine Subset.antisymm (fun s hscl ↦ ?_)
    (M.subset_closure _ (prefix_le_subset_ground hunion i))
  have hsE : s ∈ M.E := M.mem_ground_of_mem_closure hscl
  by_contra hsU
  obtain ⟨j₀, hsj₀⟩ := mem_iUnion.mp (hunion ▸ hsE)
  have hij₀ : i < j₀ := lt_of_not_ge fun hle ↦ hsU (mem_iUnion₂.mpr ⟨j₀, hle, hsj₀⟩)
  let f : Fin (i.1 + 2) → α := fun a ↦
    if ha : a.1 ≤ i.1 then (hne ⟨a.1, lt_of_le_of_lt ha i.2⟩).some else s
  have hf_le : ∀ {a : Fin (i.1 + 2)} (ha : a.1 ≤ i.1), f a ∈ S ⟨a.1, lt_of_le_of_lt ha i.2⟩ :=
    fun ha ↦ by simp [f, ha, (hne ⟨_, lt_of_le_of_lt ha i.2⟩).some_mem]
  have hf_gt : ∀ {a : Fin (i.1 + 2)}, ¬ a.1 ≤ i.1 → f a = s := fun ha ↦ by simp [f, ha]
  have hf_inj : Function.Injective f := fun a₁ a₂ heq ↦ by
    by_cases h₁ : a₁.1 ≤ i.1 <;> by_cases h₂ : a₂.1 ≤ i.1
    · have hidx : (⟨a₁.1, lt_of_le_of_lt h₁ i.2⟩ : Fin M.rank) = ⟨a₂.1, lt_of_le_of_lt h₂ i.2⟩ :=
        by_contra fun hne' ↦ (hdisj hne').le_bot ⟨hf_le h₁, heq ▸ hf_le h₂⟩
      exact Fin.ext (Fin.mk.inj hidx)
    · exact False.elim (hsU (mem_iUnion₂.mpr
        ⟨⟨a₁.1, lt_of_le_of_lt h₁ i.2⟩, h₁, hf_gt h₂ ▸ heq ▸ hf_le h₁⟩))
    · exact False.elim (hsU (mem_iUnion₂.mpr
        ⟨⟨a₂.1, lt_of_le_of_lt h₂ i.2⟩, h₂, hf_gt h₁ ▸ heq.symm ▸ hf_le h₂⟩))
    · exact Fin.ext (by omega)
  let I : Set α := Set.range f
  have hIU : I ⊆ insert s (⋃ j ≤ i, S j) := by
    rintro _ ⟨a, rfl⟩
    exact if ha : a.1 ≤ i.1 then
      Or.inr (mem_iUnion₂.mpr ⟨⟨a.1, lt_of_le_of_lt ha i.2⟩, ha, hf_le ha⟩)
    else Or.inl (hf_gt ha)
  have hIE : I ⊆ M.E := hIU.trans (insert_subset hsE (prefix_le_subset_ground hunion i))
  have hI_sub : ∀ k : Fin M.rank, (I ∩ S k).Subsingleton := by
    rintro k _ ⟨⟨a₁, rfl⟩, ha₁k⟩ _ ⟨⟨a₂, rfl⟩, ha₂k⟩
    suffices a₁ = a₂ from congr_arg f this
    have hidx_of (a : Fin (i.1 + 2)) (hfak : f a ∈ S k) :
        (a.1 ≤ i.1 ∧ a.1 = k.1) ∨ (a.1 = i.1 + 1 ∧ k = j₀) := by
      by_cases ha : a.1 ≤ i.1
      · have heq_k : (⟨a.1, lt_of_le_of_lt ha i.2⟩ : Fin M.rank) = k :=
          by_contra fun hne' ↦ (hdisj hne').le_bot ⟨hf_le ha, hfak⟩
        exact Or.inl ⟨ha, congr_arg Fin.val heq_k⟩
      · have heq_k : k = j₀ := by_contra fun hne' ↦ (hdisj hne').le_bot ⟨hf_gt ha ▸ hfak, hsj₀⟩
        exact Or.inr ⟨by omega, heq_k⟩
    rcases hidx_of a₁ ha₁k with ⟨h₁le, h₁⟩ | ⟨h₁, hk₁⟩ <;>
      rcases hidx_of a₂ ha₂k with ⟨h₂le, h₂⟩ | ⟨h₂, hk₂⟩
    · exact Fin.ext (h₁.trans h₂.symm)
    · subst hk₂; exact False.elim (hij₀.not_ge (Fin.le_def.mpr (h₁ ▸ h₁le)))
    · subst hk₁; exact False.elim (hij₀.not_ge (Fin.le_def.mpr (h₂ ▸ h₂le)))
    · exact Fin.ext (h₁.trans h₂.symm)
  have hI_ind : M.Indep I := hind_trans hIE hI_sub
  have hI_card : I.ncard = i.1 + 2 := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hrk_ins : M.rk (insert s (⋃ j ≤ i, S j)) = M.rk (⋃ j ≤ i, S j) :=
    (Matroid.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hsE).mp hscl
  have hle : I.ncard ≤ M.rk (insert s (⋃ j ≤ i, S j)) := by
    rw [← hI_ind.rk_eq_ncard]; exact M.rk_mono hIU
  have hrki := hrk i; omega

private lemma contract_loopless_of_isFlat {M : Matroid α} {F : Set α} (hF : M.IsFlat F) :
    (M ／ F).Loopless := by
  rw [Matroid.loopless_iff_forall_not_isLoop]
  rintro e ⟨_, heF⟩ hloop
  exact heF (hF.closure ▸ (Matroid.contract_isLoop_iff_mem_closure.mp hloop).1)

private lemma standardPartition_isFlat_imp_cocircuit_and_parallel {M : Matroid α} [M.Finite]
    [M.Loopless] {S : Fin M.rank → Set α} (hdisj : Pairwise (Disjoint on S))
    (hunion : (⋃ i, S i) = M.E) (hne : ∀ i : Fin M.rank, (S i).Nonempty)
    (hflat : ∀ i : Fin M.rank, M.IsFlat (⋃ j ≤ i, S j)) :
    (∀ i : Fin M.rank, (M ↾ (⋃ j ≤ i, S j)).IsCocircuit (S i)) ∧
      ∀ i : Fin M.rank, ∃ e ∈ S i,
        S i = {f ∈ (M ／ (⋃ j < i, S j)).E | (M ／ (⋃ j < i, S j)).Parallel e f} := by
  have hflat_lt : ∀ i : Fin M.rank, M.IsFlat (⋃ j < i, S j) := fun ⟨m, hm⟩ ↦ by
    rcases m with _ | m
    · rw [prefix_lt_zero S hm, Matroid.isFlat_iff_closure_eq, M.closure_empty]
      exact M.loops_eq_empty
    · rw [prefix_lt_succ S hm]; exact hflat ⟨m, Nat.lt_of_succ_lt hm⟩
  have hinc : ∀ i : Fin M.rank, M.rk (⋃ j < i, S j) + 1 ≤ M.rk (⋃ j ≤ i, S j) := fun i ↦ by
    obtain ⟨e, heS⟩ := hne i
    have heE : e ∈ M.E := prefix_le_subset_ground hunion i (mem_iUnion₂.mpr ⟨i, le_rfl, heS⟩)
    have henot : e ∉ M.closure (⋃ j < i, S j) := by
      rw [(hflat_lt i).closure]; exact (disjoint_prefix_lt_self hdisj i).notMem_of_mem_right heS
    have hins_ne : M.rk (insert e (⋃ j < i, S j)) ≠ M.rk (⋃ j < i, S j) :=
      fun heq ↦ henot ((Matroid.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) heE).mpr heq)
    have hge : M.rk (⋃ j < i, S j) ≤ M.rk (insert e (⋃ j < i, S j)) :=
      M.rk_mono (subset_insert _ _)
    have hle_u : M.rk (insert e (⋃ j < i, S j)) ≤ M.rk (⋃ j ≤ i, S j) :=
      M.rk_mono (insert_subset (mem_iUnion₂.mpr ⟨i, le_rfl, heS⟩) (prefix_lt_subset_le S i))
    omega
  have hlow (m : ℕ) (hm : m < M.rank) : m + 1 ≤ M.rk (⋃ j ≤ (⟨m, hm⟩ : Fin M.rank), S j) := by
    induction m with
    | zero => have h := hinc ⟨0, hm⟩; rw [prefix_lt_zero S hm, Matroid.rk_empty] at h; omega
    | succ m ih =>
      have h := hinc ⟨m + 1, hm⟩; rw [prefix_lt_succ S hm] at h
      have hprev := ih (Nat.lt_of_succ_lt hm); omega
  have hup (d m : ℕ) (hm : m < M.rank) (hmd : m + d < M.rank) :
      M.rk (⋃ j ≤ (⟨m, hm⟩ : Fin M.rank), S j) + d ≤
        M.rk (⋃ j ≤ (⟨m + d, hmd⟩ : Fin M.rank), S j) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hmd' : (m + d) + 1 < M.rank := by omega
      have h1 := ih (Nat.lt_of_succ_lt hmd')
      have h2 := hinc ⟨(m + d) + 1, hmd'⟩; rw [prefix_lt_succ S hmd'] at h2
      have heq_fin : (⟨(m + d) + 1, hmd'⟩ : Fin M.rank) = ⟨m + (d + 1), hmd⟩ :=
        Fin.ext (Nat.add_assoc m d 1)
      rw [← heq_fin]; omega
  have hrk_le : ∀ i : Fin M.rank, M.rk (⋃ j ≤ i, S j) = i.1 + 1 := fun ⟨m, hm⟩ ↦ by
    have hl := hlow m hm; have hu := hup (M.rank - 1 - m) m hm (by omega)
    have hbound := M.rk_le_rank (⋃ j ≤ (⟨m + (M.rank - 1 - m), by omega⟩ : Fin M.rank), S j)
    dsimp only; omega
  have hrk_lt : ∀ i : Fin M.rank, M.rk (⋃ j < i, S j) = i.1 := fun ⟨m, hm⟩ ↦ by
    rcases m with _ | m
    · rw [prefix_lt_zero S hm, Matroid.rk_empty]
    · rw [prefix_lt_succ S hm, hrk_le ⟨m, Nat.lt_of_succ_lt hm⟩]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hUE := prefix_le_subset_ground hunion i
    have hVU := prefix_lt_subset_le S i
    have hSU : S i ⊆ ⋃ j ≤ i, S j := fun x hx ↦ mem_iUnion₂.mpr ⟨i, le_rfl, hx⟩
    have hU_fin : (M ↾ (⋃ j ≤ i, S j)).Finite := ⟨M.set_finite _ hUE⟩
    rw [Matroid.isCocircuit_iff_compl_isHyperplane, Matroid.restrict_ground_eq,
      and_iff_left hSU, prefix_le_sdiff_self hdisj i, Matroid.isHyperplane_iff_rk_add_one_eq_rank]
    exact ⟨by rw [Matroid.isFlat_iff_closure_eq, M.restrict_closure_eq hVU hUE,
        (hflat_lt i).closure, inter_eq_self_of_subset_left hVU],
      by rw [M.restrict_rk_eq hVU, ← Matroid.rk_ground (M := M ↾ (⋃ j ≤ i, S j)),
        Matroid.restrict_ground_eq, M.restrict_rk_eq Subset.rfl, hrk_lt i, hrk_le i]⟩
  · obtain ⟨e, heS⟩ := hne i
    have hUE := prefix_le_subset_ground hunion i
    have heU : e ∈ ⋃ j ≤ i, S j := mem_iUnion₂.mpr ⟨i, le_rfl, heS⟩
    have heV : e ∉ ⋃ j < i, S j := (disjoint_prefix_lt_self hdisj i).notMem_of_mem_right heS
    have heE : e ∈ M.E := hUE heU
    have hcl_ins : M.closure (insert e (⋃ j < i, S j)) = ⋃ j ≤ i, S j := by
      have hsub : M.closure (insert e (⋃ j < i, S j)) ⊆ ⋃ j ≤ i, S j := by
        rw [← (hflat i).closure]
        exact M.closure_subset_closure (insert_subset heU (prefix_lt_subset_le S i))
      have hrk_ins : M.rk (insert e (⋃ j < i, S j)) = i.1 + 1 := by
        have henot : e ∉ M.closure (⋃ j < i, S j) := by rwa [(hflat_lt i).closure]
        have hne_rk : M.rk (insert e (⋃ j < i, S j)) ≠ M.rk (⋃ j < i, S j) :=
          fun h ↦ henot ((Matroid.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) heE).mpr h)
        have h1 := M.rk_insert_le (M.isRkFinite_set (⋃ j < i, S j)) e
        have h2 := M.rk_mono (subset_insert e (⋃ j < i, S j)); have h3 := hrk_lt i; omega
      refine Subset.antisymm hsub fun x hxU ↦ ?_
      have hle1 := M.rk_mono (subset_insert x (M.closure (insert e (⋃ j < i, S j))))
      have hle2 := M.rk_mono (insert_subset hxU hsub)
      have hrk_cl : M.rk (M.closure (insert e (⋃ j < i, S j))) = M.rk (⋃ j ≤ i, S j) := by
        rw [M.rk_closure_eq, hrk_ins, hrk_le i]
      have hx_mem := (Matroid.mem_closure_iff_rk_insert_eq
        (M.isRkFinite_set (M.closure (insert e (⋃ j < i, S j)))) (hUE hxU)).mpr (by omega)
      rwa [M.closure_closure] at hx_mem
    have hV_ll : (M ／ (⋃ j < i, S j)).Loopless := contract_loopless_of_isFlat (hflat_lt i)
    have he_nl : (M ／ (⋃ j < i, S j)).IsNonloop e :=
      (M ／ (⋃ j < i, S j)).isNonloop_of_loopless ⟨heE, heV⟩
    refine ⟨e, heS, ?_⟩; ext f
    simp only [mem_sep_iff, Matroid.parallel_iff_mem_closure, Matroid.contract_closure_eq,
      singleton_union]
    rw [hcl_ins, prefix_le_sdiff_prefix_lt hdisj i]
    exact ⟨fun hfS ↦
        let hf_c : f ∈ (M ／ (⋃ j < i, S j)).E :=
          ⟨hUE (mem_iUnion₂.mpr ⟨i, le_rfl, hfS⟩),
            (disjoint_prefix_lt_self hdisj i).notMem_of_mem_right hfS⟩
        ⟨hf_c, he_nl, (M ／ (⋃ j < i, S j)).isNonloop_of_loopless hf_c, hfS⟩,
      fun ⟨_, _, _, hfS⟩ ↦ hfS⟩

private lemma standardPartition_parallel_imp_isFlat {M : Matroid α} [M.Loopless]
    {S : Fin M.rank → Set α} (hunion : (⋃ i, S i) = M.E)
    (hpar : ∀ i : Fin M.rank, ∃ e ∈ S i,
      S i = {f ∈ (M ／ (⋃ j < i, S j)).E | (M ／ (⋃ j < i, S j)).Parallel e f}) :
    (∀ i : Fin M.rank, (S i).Nonempty) ∧ ∀ i : Fin M.rank, M.IsFlat (⋃ j ≤ i, S j) := by
  refine ⟨fun i ↦ let ⟨e, he, _⟩ := hpar i; ⟨e, he⟩, ?_⟩
  suffices hall : ∀ (m : ℕ) (hm : m < M.rank), M.IsFlat (⋃ j ≤ (⟨m, hm⟩ : Fin M.rank), S j) from
    fun ⟨m, hm⟩ ↦ hall m hm
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; let i : Fin M.rank := ⟨m, hm⟩
    have hV_flat : M.IsFlat (⋃ j < i, S j) := by
      rcases m with _ | k
      · rw [prefix_lt_zero S hm, Matroid.isFlat_iff_closure_eq, M.closure_empty]
        exact M.loops_eq_empty
      · rw [prefix_lt_succ S hm]; exact ih k (Nat.lt_succ_self k) (Nat.lt_of_succ_lt hm)
    have hVE : (⋃ j < i, S j) ⊆ M.E := prefix_lt_subset_ground hunion i
    have hV_ll : (M ／ (⋃ j < i, S j)).Loopless := contract_loopless_of_isFlat hV_flat
    obtain ⟨e, heS, hSi_eq⟩ := hpar i
    have he_in : e ∈ {f ∈ (M ／ (⋃ j < i, S j)).E | (M ／ (⋃ j < i, S j)).Parallel e f} :=
      hSi_eq ▸ heS
    have he_nl : (M ／ (⋃ j < i, S j)).IsNonloop e := he_in.2.isNonloop_left
    have hSi_cl : S i = M.closure (insert e (⋃ j < i, S j)) \ (⋃ j < i, S j) := by
      rw [hSi_eq]; ext f
      simp only [mem_sep_iff, Matroid.parallel_iff_mem_closure, Matroid.contract_closure_eq,
        singleton_union, mem_sdiff]
      exact ⟨fun ⟨_, _, _, hf⟩ ↦ hf, fun ⟨hfcl, hfV⟩ ↦
        let hf_c : f ∈ (M ／ (⋃ j < i, S j)).E := ⟨M.mem_ground_of_mem_closure hfcl, hfV⟩
        ⟨hf_c, he_nl, (M ／ (⋃ j < i, S j)).isNonloop_of_loopless hf_c, hfcl, hfV⟩⟩
    have hU_eq : (⋃ j ≤ i, S j) = M.closure (insert e (⋃ j < i, S j)) := by
      rw [← prefix_union_lt_union_self S i, hSi_cl,
        union_sdiff_of_subset' ((subset_insert e _).trans
          (M.subset_closure _ (insert_subset he_in.1.1 hVE)))]
    rw [hU_eq]; exact M.isFlat_closure _

/-- **Four-Way Equivalence for Standard Partitions**: for a partition `S : Fin M.rank → Set α` of
the ground set of a finite loopless matroid `M`, the sequential cut definition, the rainbow
circuit-free prefix-rank criterion, the nonempty prefix-flat criterion, and the contracted
parallel-class characterization are all equivalent. -/
theorem standardPartition_tfae {M : Matroid α} [M.Finite] [M.Loopless]
    {S : Fin M.rank → Set α} (hdisj : Pairwise (Disjoint on S)) (hunion : (⋃ i, S i) = M.E) :
    List.TFAE
      [ ∀ i : Fin M.rank, (M ↾ (⋃ j ≤ i, S j)).IsCocircuit (S i),
        (∀ ⦃C : Set α⦄, M.IsCircuit C → ¬ ∀ i, (C ∩ S i).Subsingleton) ∧
          ∀ i : Fin M.rank, M.rk (⋃ j ≤ i, S j) = i.1 + 1,
        (∀ i : Fin M.rank, (S i).Nonempty) ∧
          ∀ i : Fin M.rank, M.IsFlat (⋃ j ≤ i, S j),
        ∀ i : Fin M.rank, ∃ e ∈ S i,
          S i = {f ∈ (M ／ (⋃ j < i, S j)).E | (M ／ (⋃ j < i, S j)).Parallel e f} ] := by
  tfae_have 1 → 2 := standardPartition_cocircuit_imp_rk_and_no_rainbow hdisj hunion
  tfae_have 2 → 3 := fun ⟨hrcf, hrk⟩ ↦ standardPartition_rk_imp_isFlat hdisj hunion hrcf hrk
  tfae_have 3 → 4 := fun ⟨hne, hflat⟩ ↦
    (standardPartition_isFlat_imp_cocircuit_and_parallel hdisj hunion hne hflat).2
  tfae_have 4 → 3 := standardPartition_parallel_imp_isFlat hunion
  tfae_have 3 → 1 := fun ⟨hne, hflat⟩ ↦
    (standardPartition_isFlat_imp_cocircuit_and_parallel hdisj hunion hne hflat).1
  tfae_finish

/-- Prefix-rank and rainbow circuit-free characterization of `IsStandardPartition`. -/
theorem isStandardPartition_iff_rk {M : Matroid α} [M.Finite] [M.Loopless]
    {S : Fin M.rank → Set α} : IsStandardPartition M S ↔ Pairwise (Disjoint on S) ∧
      (⋃ i, S i) = M.E ∧ (∀ ⦃C : Set α⦄, M.IsCircuit C → ¬ ∀ i, (C ∩ S i).Subsingleton) ∧
        ∀ i : Fin M.rank, M.rk (⋃ j ≤ i, S j) = i.1 + 1 :=
  and_congr_right fun hd ↦ and_congr_right fun hu ↦ (standardPartition_tfae hd hu).out 1 2

/-- Nonempty prefix-flat characterization of `IsStandardPartition`. -/
theorem isStandardPartition_iff_isFlat {M : Matroid α} [M.Finite] [M.Loopless]
    {S : Fin M.rank → Set α} : IsStandardPartition M S ↔ Pairwise (Disjoint on S) ∧
      (⋃ i, S i) = M.E ∧ (∀ i : Fin M.rank, (S i).Nonempty) ∧
        ∀ i : Fin M.rank, M.IsFlat (⋃ j ≤ i, S j) :=
  and_congr_right fun hd ↦ and_congr_right fun hu ↦ (standardPartition_tfae hd hu).out 1 3

/-- Contracted parallel-class characterization of `IsStandardPartition`. -/
theorem isStandardPartition_iff_parallel {M : Matroid α} [M.Finite] [M.Loopless]
    {S : Fin M.rank → Set α} : IsStandardPartition M S ↔ Pairwise (Disjoint on S) ∧
      (⋃ i, S i) = M.E ∧ ∀ i : Fin M.rank, ∃ e ∈ S i,
        S i = {f ∈ (M ／ (⋃ j < i, S j)).E | (M ／ (⋃ j < i, S j)).Parallel e f} :=
  and_congr_right fun hd ↦ and_congr_right fun hu ↦ (standardPartition_tfae hd hu).out 1 4

private lemma indexed_colorClass_partition {M : Matroid α} {c : α → γ} {k : Fin M.rank → γ}
    (hkinj : Function.Injective k) (hkrange : Set.range k = c '' M.E) :
    Pairwise (Disjoint on fun i ↦ colorClass M c (k i)) ∧ (⋃ i, colorClass M c (k i)) = M.E ∧
      ∀ i : Fin M.rank, (colorClass M c (k i)).Nonempty :=
  ⟨fun _ _ hij ↦ pairwise_disjoint_colorClass M c (hkinj.ne hij),
   Subset.antisymm (iUnion_subset fun i ↦ colorClass_subset_ground M c (k i)) fun e he ↦
     let ⟨i, hi⟩ := hkrange.symm.subset ⟨e, he, rfl⟩; mem_iUnion.mpr ⟨i, he, hi.symm⟩,
   fun i ↦ colorClass_nonempty_iff.mpr (hkrange ▸ mem_range_self i)⟩

private lemma isRainbowSet_iff_forall_subsingleton_colorClass {M : Matroid α} {c : α → γ}
    {k : Fin M.rank → γ} (hkrange : Set.range k = c '' M.E) {X : Set α} (hXE : X ⊆ M.E) :
    IsRainbowSet c X ↔ ∀ i : Fin M.rank, (X ∩ colorClass M c (k i)).Subsingleton :=
  ⟨fun hrb _ _ hx₁ _ hx₂ ↦ hrb hx₁.1 hx₂.1 (hx₁.2.2.trans hx₂.2.2.symm),
   fun hsub x₁ hx₁ _ hx₂ hce ↦ let ⟨i, hi⟩ := hkrange.symm.subset ⟨x₁, hXE hx₁, rfl⟩
     hsub i ⟨hx₁, hXE hx₁, hi.symm⟩ ⟨hx₂, hXE hx₂, hce.symm.trans hi.symm⟩⟩

/-- Every standard coloring of a finite matroid is rainbow circuit-free. -/
theorem IsStandardColoring.isRainbowCircuitFree {M : Matroid α} [M.Finite] {c : α → γ}
    (h : IsStandardColoring M c) : IsRainbowCircuitFree M c :=
  let ⟨_, _, hkrange, hdisj, hunion, hcoc⟩ := h
  let ⟨hno, _⟩ := standardPartition_cocircuit_imp_rk_and_no_rainbow hdisj hunion hcoc
  fun _ hC hrb ↦
    hno hC ((isRainbowSet_iff_forall_subsingleton_colorClass hkrange hC.subset_ground).mp hrb)

/-- Every finite matroid admitting a standard coloring is loopless. -/
theorem IsStandardColoring.loopless {M : Matroid α} [M.Finite] {c : α → γ}
    (h : IsStandardColoring M c) : M.Loopless := h.isRainbowCircuitFree.loopless

/-- **Four-Way Equivalence for Standard Colorings**: for any coloring `c : α → γ` of a finite
loopless matroid `M`, `IsStandardColoring M c`, the rainbow circuit-free prefix-rank criterion, the
prefix-flat criterion, and the contracted parallel-class criterion are all equivalent. -/
theorem isStandardColoring_tfae (M : Matroid α) [M.Finite] [M.Loopless] (c : α → γ) : List.TFAE
    [ IsStandardColoring M c,
      IsRainbowCircuitFree M c ∧ ∃ k : Fin M.rank → γ, Function.Injective k ∧
        Set.range k = c '' M.E ∧ ∀ i : Fin M.rank, M.rk (⋃ j ≤ i, colorClass M c (k j)) = i.1 + 1,
      ∃ k : Fin M.rank → γ, Function.Injective k ∧ Set.range k = c '' M.E ∧
        ∀ i : Fin M.rank, M.IsFlat (⋃ j ≤ i, colorClass M c (k j)),
      ∃ k : Fin M.rank → γ, Function.Injective k ∧ Set.range k = c '' M.E ∧
        ∀ i : Fin M.rank, ∃ e ∈ colorClass M c (k i), colorClass M c (k i) =
          {f ∈ (M ／ (⋃ j < i, colorClass M c (k j))).E |
            (M ／ (⋃ j < i, colorClass M c (k j))).Parallel e f} ] := by
  tfae_have 1 → 2 := by
    intro hstd; have ⟨k, hkinj, hkrange, hpart⟩ := hstd
    exact ⟨IsStandardColoring.isRainbowCircuitFree hstd, k, hkinj, hkrange,
      (isStandardPartition_iff_rk.mp hpart).2.2.2⟩
  tfae_have 2 → 3 := by
    rintro ⟨hrcf, k, hkinj, hkrange, hrk⟩
    obtain ⟨hdisj, hunion, _⟩ := indexed_colorClass_partition hkinj hkrange
    have hno : ∀ ⦃C : Set α⦄, M.IsCircuit C →
        ¬ ∀ i, (C ∩ colorClass M c (k i)).Subsingleton := fun C hC hsub ↦
      hrcf hC ((isRainbowSet_iff_forall_subsingleton_colorClass hkrange hC.subset_ground).mpr hsub)
    have hpart := isStandardPartition_iff_rk.mpr ⟨hdisj, hunion, hno, hrk⟩
    exact ⟨k, hkinj, hkrange, (isStandardPartition_iff_isFlat.mp hpart).2.2.2⟩
  tfae_have 3 → 4 := by
    rintro ⟨k, hkinj, hkrange, hflat⟩
    obtain ⟨hdisj, hunion, hne⟩ := indexed_colorClass_partition hkinj hkrange
    have hpart := isStandardPartition_iff_isFlat.mpr ⟨hdisj, hunion, hne, hflat⟩
    exact ⟨k, hkinj, hkrange, (isStandardPartition_iff_parallel.mp hpart).2.2⟩
  tfae_have 4 → 1 := by
    rintro ⟨k, hkinj, hkrange, hpar⟩
    obtain ⟨hdisj, hunion, _⟩ := indexed_colorClass_partition hkinj hkrange
    exact ⟨k, hkinj, hkrange, isStandardPartition_iff_parallel.mpr ⟨hdisj, hunion, hpar⟩⟩
  tfae_finish

/-- Prefix-rank and rainbow circuit-free characterization of `IsStandardColoring`. -/
theorem isStandardColoring_iff_rk {M : Matroid α} [M.Finite] [M.Loopless] {c : α → γ} :
    IsStandardColoring M c ↔ IsRainbowCircuitFree M c ∧ ∃ k : Fin M.rank → γ,
      Function.Injective k ∧ Set.range k = c '' M.E ∧
        ∀ i : Fin M.rank, M.rk (⋃ j ≤ i, colorClass M c (k j)) = i.1 + 1 :=
  (isStandardColoring_tfae M c).out 1 2

/-- Prefix-flat characterization of `IsStandardColoring`. -/
theorem isStandardColoring_iff_isFlat {M : Matroid α} [M.Finite] [M.Loopless] {c : α → γ} :
    IsStandardColoring M c ↔ ∃ k : Fin M.rank → γ, Function.Injective k ∧ Set.range k = c '' M.E ∧
      ∀ i : Fin M.rank, M.IsFlat (⋃ j ≤ i, colorClass M c (k j)) :=
  (isStandardColoring_tfae M c).out 1 3

/-- Contracted parallel-class characterization of `IsStandardColoring`. -/
theorem isStandardColoring_iff_parallel {M : Matroid α} [M.Finite] [M.Loopless] {c : α → γ} :
    IsStandardColoring M c ↔ ∃ k : Fin M.rank → γ, Function.Injective k ∧ Set.range k = c '' M.E ∧
      ∀ i : Fin M.rank, ∃ e ∈ colorClass M c (k i), colorClass M c (k i) =
        {f ∈ (M ／ (⋃ j < i, colorClass M c (k j))).E |
          (M ／ (⋃ j < i, colorClass M c (k j))).Parallel e f} :=
  (isStandardColoring_tfae M c).out 1 4

/-- In any standard coloring of a finite loopless matroid of positive rank, at least one nonempty
color class is a parallel class of `M`. -/
theorem IsStandardColoring.exists_parallelClass_colorClass {M : Matroid α} [M.Finite] [M.Loopless]
    {c : α → γ} (h : IsStandardColoring M c) (hr : 0 < M.rank) :
    ∃ k ∈ c '' M.E, ∃ e ∈ colorClass M c k, colorClass M c k = M.parallelClass e := by
  obtain ⟨k, _, hkrange, hpar⟩ := isStandardColoring_iff_parallel.mp h
  obtain ⟨e, he, heq⟩ := hpar ⟨0, hr⟩
  rw [prefix_lt_zero (fun j ↦ colorClass M c (k j)) hr, Matroid.contract_empty] at heq
  refine ⟨k ⟨0, hr⟩, hkrange ▸ mem_range_self (f := k) ⟨0, hr⟩, e, he, heq.trans ?_⟩
  ext f; simp only [mem_sep_iff, Matroid.mem_parallelClass_iff]
  exact ⟨fun hf ↦ hf.2, fun hf ↦ ⟨hf.mem_ground_right, hf⟩⟩

/-- Every finite loopless matroid `M` admits a standard partition `S : Fin M.rank → Set α`. -/
theorem exists_isStandardPartition (M : Matroid α) [M.Finite] [M.Loopless] :
    ∃ S : Fin M.rank → Set α, IsStandardPartition M S := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hB_fin : Finite B := (M.set_finite B hB.subset_ground).to_subtype
  have hBcard : Nat.card B = M.rank := by rw [Nat.card_coe_set_eq, hB.ncard_eq_rank]
  let b : Fin M.rank ≃ B := (Finite.equivFinOfCardEq hBcard).symm
  let Ble : Fin M.rank → Set α := fun i ↦ ⋃ j ≤ i, {(b j : α)}
  let Blt : Fin M.rank → Set α := fun i ↦ ⋃ j < i, {(b j : α)}
  let S : Fin M.rank → Set α := fun i ↦ M.closure (Ble i) \ M.closure (Blt i)
  have hBlt_sub_Ble : ∀ i : Fin M.rank, Blt i ⊆ Ble i := fun _ _ hx ↦
    let ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx; mem_iUnion₂.mpr ⟨j, hj.le, hx⟩
  have hBle_lt_sub_Blt : ∀ {j i : Fin M.rank}, j < i → Ble j ⊆ Blt i := fun hj _ hx ↦
    let ⟨a, ha, hx⟩ := mem_iUnion₂.mp hx; mem_iUnion₂.mpr ⟨a, lt_of_le_of_lt ha hj, hx⟩
  have hdisj : Pairwise (Disjoint on S) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact disjoint_left.mpr fun _ hx hy ↦
        hy.2 (M.closure_subset_closure (hBle_lt_sub_Blt hlt) hx.1)
    · exact disjoint_left.mpr fun _ hx hy ↦
        hx.2 (M.closure_subset_closure (hBle_lt_sub_Blt hgt) hy.1)
  have hne : ∀ i : Fin M.rank, (S i).Nonempty := fun i ↦ by
    refine ⟨(b i : α), M.subset_closure _
      (iUnion₂_subset fun j _ ↦ singleton_subset_iff.mpr (hB.subset_ground (b j).2))
      (mem_iUnion₂.mpr ⟨i, le_rfl, rfl⟩), ?_⟩
    have hsub : Blt i ⊆ B \ {(b i : α)} := iUnion₂_subset fun j hj ↦
      singleton_subset_iff.mpr ⟨(b j).2, fun h ↦ hj.ne (b.injective (Subtype.ext h))⟩
    exact fun hcl ↦
      hB.indep.notMem_closure_sdiff_of_mem (b i).2 (M.closure_subset_closure hsub hcl)
  have hprefix_eq (m : ℕ) (hm : m < M.rank) :
      (⋃ j ≤ (⟨m, hm⟩ : Fin M.rank), S j) = M.closure (Ble ⟨m, hm⟩) := by
    induction m with
    | zero =>
      have hBlt0 : Blt ⟨0, hm⟩ = ∅ := prefix_lt_zero (fun j ↦ {(b j : α)}) hm
      rw [prefix_le_zero S hm]; simp only [S, hBlt0, M.closure_empty, M.loops_eq_empty, sdiff_empty]
    | succ m ih =>
      have hBlt_eq : Blt ⟨m + 1, hm⟩ = Ble ⟨m, Nat.lt_of_succ_lt hm⟩ :=
        prefix_lt_succ (fun j ↦ {(b j : α)}) hm
      rw [← prefix_union_lt_union_self S ⟨m + 1, hm⟩, prefix_lt_succ S hm,
        ih (Nat.lt_of_succ_lt hm)]
      simp only [S, hBlt_eq]
      exact union_sdiff_of_subset' (M.closure_subset_closure (hBlt_eq ▸ hBlt_sub_Ble ⟨m + 1, hm⟩))
  have hunion : (⋃ i, S i) = M.E := by
    rcases Nat.eq_zero_or_pos M.rank with hr0 | hrpos
    · have hB0 : B = ∅ := (Set.ncard_eq_zero (M.set_finite B hB.subset_ground)).mp
        (hB.ncard_eq_rank.trans hr0)
      have hE0 : M.E = ∅ := by rw [← hB.closure_eq, hB0, M.closure_empty, M.loops_eq_empty]
      ext x; simp only [mem_iUnion, hE0, mem_empty_iff_false, iff_false]
      rintro ⟨⟨m, hm⟩, _⟩; omega
    · let last : Fin M.rank := ⟨M.rank - 1, by omega⟩
      have hj_le_last : ∀ j : Fin M.rank, j ≤ last := fun j ↦ by
        rw [Fin.le_def]; dsimp only [last]; have := j.2; omega
      have hu_eq : (⋃ i, S i) = ⋃ j ≤ last, S j := by
        ext x; simp only [mem_iUnion, exists_prop]
        exact exists_congr fun j ↦ ⟨fun hx ↦ ⟨hj_le_last j, hx⟩, fun h ↦ h.2⟩
      have hBle_last : Ble last = B := by
        ext x; simp only [Ble, mem_iUnion, mem_singleton_iff, exists_prop]
        exact ⟨fun ⟨j, _, hxj⟩ ↦ hxj ▸ (b j).2,
          fun hxB ↦ ⟨b.symm ⟨x, hxB⟩, hj_le_last _, by simp⟩⟩
      rw [hu_eq, hprefix_eq (M.rank - 1) (by omega),
        show (⟨M.rank - 1, _⟩ : Fin M.rank) = last from rfl, hBle_last, hB.closure_eq]
  exact ⟨S, isStandardPartition_iff_isFlat.mpr
    ⟨hdisj, hunion, hne, fun ⟨m, hm⟩ ↦ hprefix_eq m hm ▸ M.isFlat_closure _⟩⟩

/-- Every finite loopless matroid `M` admits a standard coloring `c : α → ℕ` (which is rainbow
circuit-free and uses `M.rank` colors). -/
theorem exists_isStandardColoring (M : Matroid α) [M.Finite] [M.Loopless] :
    ∃ c : α → ℕ, IsStandardColoring M c := by
  classical
  obtain ⟨S, hpart⟩ := exists_isStandardPartition M
  obtain ⟨hdisj, hunion, hne, _⟩ := isStandardPartition_iff_isFlat.mp hpart
  let c : α → ℕ := fun e ↦ if h : ∃ i : Fin M.rank, e ∈ S i then (Classical.choose h).1 else 0
  have hc_on : ∀ (i : Fin M.rank) {e : α}, e ∈ S i → c e = i.1 := fun i {e} he ↦ by
    have hex : ∃ j : Fin M.rank, e ∈ S j := ⟨i, he⟩
    have hj : Classical.choose hex = i :=
      by_contra fun hne' ↦ (hdisj hne').le_bot ⟨Classical.choose_spec hex, he⟩
    simp [c, hex, hj]
  have hclass_eq : ∀ i : Fin M.rank, colorClass M c i.1 = S i := fun i ↦ by
    ext e; simp only [mem_colorClass_iff]
    refine ⟨fun ⟨heE, hce⟩ ↦ ?_, fun heS ↦ ⟨hunion ▸ mem_iUnion.mpr ⟨i, heS⟩, hc_on i heS⟩⟩
    obtain ⟨j, hej⟩ := mem_iUnion.mp (hunion ▸ heE)
    exact Fin.ext ((hc_on j hej).symm.trans hce) ▸ hej
  refine ⟨c, Fin.val, Fin.val_injective, ?_, by simpa only [funext hclass_eq] using hpart⟩
  ext n; simp only [mem_range, mem_image]
  exact ⟨fun ⟨i, hi⟩ ↦ let ⟨e, heS⟩ := hne i
      ⟨e, hunion ▸ mem_iUnion.mpr ⟨i, heS⟩, (hc_on i heS).trans hi⟩,
    fun ⟨e, heE, hce⟩ ↦ let ⟨i, heS⟩ := mem_iUnion.mp (hunion ▸ heE)
      ⟨i, (hc_on i heS).symm.trans hce⟩⟩

/-- Every finite loopless matroid `M` of positive rank admits a standard coloring valued in
`Fin M.rank`. -/
theorem exists_isStandardColoring_fin (M : Matroid α) [M.Finite] [M.Loopless]
    (hr : 0 < M.rank) : ∃ c : α → Fin M.rank, IsStandardColoring M c := by
  classical
  obtain ⟨c, k, hkinj, hkrange, hpart⟩ := exists_isStandardColoring M
  let f : ℕ → Fin M.rank := fun n ↦
    if hn : ∃ i : Fin M.rank, k i = n then Classical.choose hn else ⟨0, hr⟩
  have hfk : ∀ i : Fin M.rank, f (k i) = i := fun i ↦ by
    have hex : ∃ j : Fin M.rank, k j = k i := ⟨i, rfl⟩
    simp [f, hex, hkinj (Classical.choose_spec hex)]
  have hclass : ∀ i : Fin M.rank, colorClass M (f ∘ c) i = colorClass M c (k i) := fun i ↦ by
    ext e; simp only [mem_colorClass_iff, Function.comp_apply]
    refine ⟨fun ⟨heE, hfce⟩ ↦ ⟨heE, ?_⟩, fun ⟨heE, hce⟩ ↦ ⟨heE, by rw [hce, hfk i]⟩⟩
    obtain ⟨j, hj⟩ := hkrange.symm.subset ⟨e, heE, rfl⟩
    rw [← hj, hfk j] at hfce; exact hj.symm.trans (congr_arg k hfce)
  refine ⟨f ∘ c, id, injective_id, ?_, by simpa only [id_eq, funext hclass] using hpart⟩
  ext i; simp only [range_id, mem_univ, mem_image, Function.comp_apply, true_iff]
  obtain ⟨e, heE, hce⟩ := colorClass_nonempty_iff.mpr (hkrange ▸ mem_range_self i)
  exact ⟨e, heE, by rw [hce, hfk i]⟩

end StandardColorings

/-! ### 3. Minor Lemmas and Non-Binary Direction of Binary Characterization -/

section MinorsAndNonBinary
variable {α γ δ : Type*}

private lemma isStandardColoring_congr_of_injOn {M : Matroid α} {c : α → γ} {c' : α → δ}
    {f : γ → δ} (hfc : ∀ e ∈ M.E, c' e = f (c e)) (hf : Set.InjOn f (c '' M.E)) :
    IsStandardColoring M c' ↔ IsStandardColoring M c := by
  have himg : c' '' M.E = f '' (c '' M.E) := by rw [← Set.image_comp]; exact Set.image_congr hfc
  have hclass : ∀ x ∈ c '' M.E, colorClass M c' (f x) = colorClass M c x := fun x hx ↦ by
    ext e; simp only [mem_colorClass_iff]
    exact ⟨fun ⟨heE, hce⟩ ↦ ⟨heE, hf (mem_image_of_mem c heE) hx ((hfc e heE).symm.trans hce)⟩,
      fun ⟨heE, hce⟩ ↦ ⟨heE, (hfc e heE).trans (congr_arg f hce)⟩⟩
  refine ⟨fun ⟨k', hk'inj, hk'range, hpart'⟩ ↦ ?_, fun ⟨k, hkinj, hkrange, hpart⟩ ↦ ?_⟩
  · have hmem (i : Fin M.rank) : k' i ∈ f '' (c '' M.E) := himg ▸ hk'range ▸ mem_range_self i
    let k : Fin M.rank → γ := fun i ↦ Classical.choose (hmem i)
    have hk_spec (i : Fin M.rank) := Classical.choose_spec (hmem i)
    have hkinj : Function.Injective k := fun i j hij ↦
      hk'inj ((hk_spec i).2.symm.trans ((congr_arg f hij).trans (hk_spec j).2))
    have hkrange : Set.range k = c '' M.E :=
      Subset.antisymm (by rintro _ ⟨i, rfl⟩; exact (hk_spec i).1) fun y hy ↦
        let ⟨i, hi⟩ := hk'range.symm.subset (himg.symm ▸ mem_image_of_mem f hy)
        ⟨i, hf (hk_spec i).1 hy ((hk_spec i).2.trans hi)⟩
    have hS : (fun i ↦ colorClass M c (k i)) = fun i ↦ colorClass M c' (k' i) :=
      funext fun i ↦ by rw [← (hk_spec i).2, hclass (k i) (hk_spec i).1]
    exact ⟨k, hkinj, hkrange, hS.symm ▸ hpart'⟩
  · refine ⟨f ∘ k, fun i j hij ↦ hkinj (hf (hkrange ▸ mem_range_self i)
      (hkrange ▸ mem_range_self j) hij), by rw [Set.range_comp, hkrange, himg], ?_⟩
    have hS : (fun i ↦ colorClass M c' ((f ∘ k) i)) = fun i ↦ colorClass M c (k i) :=
      funext fun i ↦ hclass (k i) (hkrange ▸ mem_range_self i)
    exact hS.symm ▸ hpart

private lemma reindex_coloring_to_nat {M : Matroid α} [M.Finite] {c : α → γ} :
    ∃ c' : α → ℕ, (IsRainbowCircuitFree M c' ↔ IsRainbowCircuitFree M c) ∧
      (IsRankPreservingColoring M c' ↔ IsRankPreservingColoring M c) ∧
      (IsStandardColoring M c' ↔ IsStandardColoring M c) := by
  classical
  have hfin : (c '' M.E).Finite := M.ground_finite.image c
  let U : Finset γ := hfin.toFinset
  let f : γ → ℕ := fun y ↦ if hy : y ∈ U then (U.equivFin ⟨y, hy⟩).1 else 0
  have hf : Set.InjOn f (c '' M.E) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    have h₁ : y₁ ∈ U := hfin.mem_toFinset.mpr hy₁
    have h₂ : y₂ ∈ U := hfin.mem_toFinset.mpr hy₂
    simp only [f, h₁, h₂, ↓reduceDIte] at heq
    exact Subtype.ext_iff.mp (U.equivFin.injective (Fin.ext heq))
  exact ⟨f ∘ c, ⟨fun h _ hC hrb ↦ h hC ((isRainbowSet_comp_iff_of_injOn
      (hf.mono (Set.image_mono hC.subset_ground))).mpr hrb),
    fun h _ hC hrb ↦ h hC ((isRainbowSet_comp_iff_of_injOn
      (hf.mono (Set.image_mono hC.subset_ground))).mp hrb)⟩,
    by rw [isRankPreservingColoring_def, isRankPreservingColoring_def, numColors_comp_of_injOn hf],
    isStandardColoring_congr_of_injOn (fun _ _ ↦ rfl) hf⟩

/-- Restricting a standard coloring `c` of a finite loopless matroid `M` to a ground subset
`Z ⊆ M.E` on which `M.rk Z` colors appear yields a standard coloring of `M ↾ Z`. -/
theorem IsStandardColoring.restrict {M : Matroid α} [M.Finite] [M.Loopless] {c : α → γ}
    (hstd : IsStandardColoring M c) {Z : Set α} (hZ : Z ⊆ M.E)
    (hcol : (c '' Z).ncard = M.rk Z) : IsStandardColoring (M ↾ Z) c := by
  classical
  have hZ_fin : (M ↾ Z).Finite := ⟨M.set_finite Z hZ⟩
  have hZ_ll : (M ↾ Z).Loopless := Matroid.loopless_iff_forall_isNonloop.mpr fun e he ↦
    Matroid.restrict_isNonloop_iff.mpr ⟨M.isNonloop_of_loopless (hZ he), he⟩
  have hrkZ : (M ↾ Z).rank = M.rk Z := by
    rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, M.restrict_rk_eq Subset.rfl]
  obtain ⟨k, hkinj, hkrange, hflat⟩ := isStandardColoring_iff_isFlat.mp hstd
  let s : Finset (Fin M.rank) := Finset.univ.filter (fun i ↦ k i ∈ c '' Z)
  have hs_img : (s.image k : Set γ) = c '' Z := by
    ext y; simp only [s, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hy, hky⟩ ↦ hky ▸ hy, fun hy ↦
      let ⟨i, hi⟩ := hkrange.symm.subset (Set.image_mono hZ hy); ⟨i, hi.symm ▸ hy, hi⟩⟩
  have hs_card : s.card = (M ↾ Z).rank := by
    rw [← Finset.card_image_of_injective s hkinj, ← Set.ncard_coe_finset, hs_img, hcol, hrkZ]
  let φ : Fin (M ↾ Z).rank ≃o s := s.orderIsoOfFin hs_card
  let k' : Fin (M ↾ Z).rank → γ := fun a ↦ k (φ a).1
  refine isStandardColoring_iff_isFlat.mpr ⟨k', hkinj.comp (Subtype.val_injective.comp φ.injective),
    ?_, fun a ↦ ?_⟩
  · rw [Matroid.restrict_ground_eq, ← hs_img]
    ext y; simp only [k', mem_range, Finset.coe_image, mem_image, Finset.mem_coe]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨(φ a).1, (φ a).2, ha⟩,
      fun ⟨i, hi, hky⟩ ↦ ⟨φ.symm ⟨i, hi⟩, by simpa using hky⟩⟩
  · have hpref_eq : (⋃ b ≤ a, colorClass (M ↾ Z) c (k' b)) =
        (⋃ j ≤ (φ a).1, colorClass M c (k j)) ∩ Z := by
      ext x; simp only [mem_iUnion, exists_prop, colorClass_restrict, mem_sep_iff, mem_inter_iff,
        mem_colorClass_iff, k']
      refine ⟨fun ⟨b, hba, hxZ, hcx⟩ ↦
          ⟨⟨(φ b).1, Subtype.coe_le_coe.mpr (φ.monotone hba), hZ hxZ, hcx⟩, hxZ⟩,
        fun ⟨⟨j, hja, _, hcx⟩, hxZ⟩ ↦ ?_⟩
      have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxZ, hcx⟩
      have hle_b : φ.symm ⟨j, hjs⟩ ≤ a := by
        rw [← φ.le_iff_le, OrderIso.apply_symm_apply]; exact Subtype.mk_le_mk.mpr hja
      exact ⟨φ.symm ⟨j, hjs⟩, hle_b, hxZ, by simpa using hcx⟩
    rw [hpref_eq, Matroid.isFlat_iff_closure_eq, M.restrict_closure_eq inter_subset_right hZ]
    refine Subset.antisymm (inter_subset_inter_left Z ?_)
      (fun e he ↦ ⟨M.subset_closure _ (inter_subset_right.trans hZ) he, he.2⟩)
    exact (M.closure_subset_closure inter_subset_left).trans_eq (hflat (φ a).1).closure

private lemma disjoint_restrict_contract_ground (M : Matroid α) (F : Set α) :
    Disjoint (M ↾ F).E (M ／ F).E := by
  rw [Matroid.restrict_ground_eq, Matroid.contract_ground]; exact disjoint_sdiff_right

private lemma disjointSum_restrict_contract_isReduction {M : Matroid α} {F : Set α}
    (hFE : F ⊆ M.E) :
    ((M ↾ F).disjointSum (M ／ F) (disjoint_restrict_contract_ground M F)).IsReduction M := by
  refine ⟨by rw [Matroid.disjointSum_ground_eq, Matroid.restrict_ground_eq,
      Matroid.contract_ground, Set.union_sdiff_cancel hFE], fun I hI ↦ ?_⟩
  rw [Matroid.disjointSum_indep_iff, Matroid.restrict_ground_eq, Matroid.contract_ground] at hI
  obtain ⟨hI₁, hI₂, hIU⟩ := hI; rw [Set.union_sdiff_cancel hFE] at hIU
  obtain ⟨BF, hBF, hIBF⟩ := hI₁.exists_isBase_superset
  refine (((Matroid.isBase_restrict_iff hFE).mp hBF).contract_indep_iff.mp hI₂).1.subset fun x hxI ↦
    (em (x ∈ F)).elim (fun hxF ↦ Or.inr (hIBF ⟨hxI, hxF⟩)) (fun hxF ↦ Or.inl ⟨hxI, hIU hxI, hxF⟩)

private lemma rk_le_of_isReduction {N M : Matroid α} [Matroid.RankFinite M]
    (hred : N.IsReduction M) (X : Set α) : N.rk X ≤ M.rk X := by
  obtain ⟨I, hI⟩ := N.exists_isBasis' X
  rw [hI.rk_eq_ncard, ← (hred.2 I hI.indep).rk_eq_ncard]; exact M.rk_mono hI.subset

private lemma glue_flat_colorings {γ₁ γ₂ : Type*} {M : Matroid α} [M.Finite] [M.Loopless]
    {F : Set α} (hF : M.IsFlat F) {c₁ : α → γ₁} {c₂ : α → γ₂}
    (hrcf₁ : IsRainbowCircuitFree (M ↾ F) c₁) (hrp₁ : IsRankPreservingColoring (M ↾ F) c₁)
    (hrcf₂ : IsRainbowCircuitFree (M ／ F) c₂) (hrp₂ : IsRankPreservingColoring (M ／ F) c₂) :
    ∃ c' : α → γ₁ ⊕ γ₂, IsRainbowCircuitFree M c' ∧ IsRankPreservingColoring M c' ∧
      (IsStandardColoring M c' →
        IsStandardColoring (M ↾ F) c₁ ∧ IsStandardColoring (M ／ F) c₂) := by
  classical
  have hFE := hF.subset_ground; have hdisjF := disjoint_restrict_contract_ground M F
  let N : Matroid α := (M ↾ F).disjointSum (M ／ F) hdisjF
  have hred := disjointSum_restrict_contract_isReduction hFE
  have hNE : N.E = M.E := hred.1
  have hN_fin : N.Finite := ⟨hNE.symm ▸ M.ground_finite⟩
  have hMF_fin : (M ↾ F).Finite := ⟨M.set_finite F hFE⟩
  have hMC_fin : (M ／ F).Finite := ⟨M.ground_finite.sdiff⟩
  let c' : α → γ₁ ⊕ γ₂ := fun e ↦ if e ∈ F then Sum.inl (c₁ e) else Sum.inr (c₂ e)
  have hc'_F : ∀ e ∈ F, c' e = Sum.inl (c₁ e) := fun e he ↦ by simp [c', he]
  have hc'_compl : ∀ e ∈ M.E \ F, c' e = Sum.inr (c₂ e) := fun e he ↦ by simp [c', he.2]
  have hrcfN : IsRainbowCircuitFree N c' :=
    isRainbowCircuitFree_iff_forall_isRainbowSet_indep.mpr fun I hIN hrb ↦ by
      dsimp only [N]
      rw [Matroid.disjointSum_indep_iff, Matroid.restrict_ground_eq, Matroid.contract_ground]
      refine ⟨hrcf₁.indep_of_isRainbowSet inter_subset_right fun x hx y hy hxy ↦
          hrb hx.1 hy.1 ((hc'_F x hx.2).trans ((congr_arg Sum.inl hxy).trans (hc'_F y hy.2).symm)),
        hrcf₂.indep_of_isRainbowSet inter_subset_right fun x hx y hy hxy ↦
          hrb hx.1 hy.1 ((hc'_compl x hx.2).trans
            ((congr_arg Sum.inr hxy).trans (hc'_compl y hy.2).symm)), ?_⟩
      rw [Set.union_sdiff_cancel hFE]; exact hNE ▸ hIN
  have hN_ll : N.Loopless := hrcfN.loopless
  have hrcfM : IsRainbowCircuitFree M c' :=
    isRainbowCircuitFree_iff_forall_isRainbowSet_indep.mpr fun I hIM hrb ↦
      hred.2 I (hrcfN.indep_of_isRainbowSet (hNE.symm ▸ hIM) hrb)
  have himg_F : c' '' F = Sum.inl '' (c₁ '' F) := by
    rw [← Set.image_comp]; exact Set.image_congr hc'_F
  have himg_compl : c' '' (M.E \ F) = Sum.inr '' (c₂ '' (M.E \ F)) := by
    rw [← Set.image_comp]; exact Set.image_congr hc'_compl
  have hncard_F : (c' '' F).ncard = M.rk F := by
    have hr1 : (c₁ '' F).ncard = (M ↾ F).rank := hrp₁
    rw [himg_F, Set.ncard_image_of_injective _ Sum.inl_injective, hr1,
      ← Matroid.rk_ground, Matroid.restrict_ground_eq, M.restrict_rk_eq Subset.rfl]
  have hncard_compl : (c' '' (M.E \ F)).ncard = (M ／ F).rank := by
    have hr2 : (c₂ '' (M ／ F).E).ncard = (M ／ F).rank := hrp₂
    rw [Matroid.contract_ground] at hr2
    rw [himg_compl, Set.ncard_image_of_injective _ Sum.inr_injective, hr2]
  have hrk_sum : M.rk F + (M ／ F).rank = M.rank := by
    have h := M.contract_rk_add_rk_eq F (M.E \ F)
    rw [Set.union_comm, Set.union_sdiff_cancel hFE, Matroid.rk_ground,
      ← Matroid.contract_ground (M := M) (C := F), Matroid.rk_ground, add_comm] at h; exact h
  have hN_rank : N.rank = M.rank := by
    dsimp only [N]
    rw [Matroid.disjointSum_rank, ← Matroid.rk_ground (M := M ↾ F), Matroid.restrict_ground_eq,
      M.restrict_rk_eq Subset.rfl, hrk_sum]
  have hrpM : IsRankPreservingColoring M c' := by
    rw [isRankPreservingColoring_def, numColors_def]
    have hE_split : c' '' M.E = c' '' F ∪ c' '' (M.E \ F) := by
      rw [← Set.image_union, Set.union_sdiff_cancel hFE]
    have hdisj_img : Disjoint (c' '' F) (c' '' (M.E \ F)) := by
      rw [himg_F, himg_compl]; exact disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h)
    rw [hE_split, Set.ncard_union_eq hdisj_img ((M.set_finite F hFE).image c')
      (M.ground_finite.sdiff.image c'), hncard_F, hncard_compl, hrk_sum]
  refine ⟨c', hrcfM, hrpM, fun hstdM ↦ ?_⟩
  obtain ⟨_, k, hkinj, hkrange, hrkM⟩ := isStandardColoring_iff_rk.mp hstdM
  let kN : Fin N.rank → γ₁ ⊕ γ₂ := k ∘ Fin.cast hN_rank
  have hkN_inj : Function.Injective kN := hkinj.comp (Fin.castOrderIso hN_rank).injective
  have hkN_range : Set.range kN = c' '' N.E := by
    rw [hNE, ← hkrange]; ext y; simp only [kN, Function.comp_apply, mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hN_rank i, hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨Fin.cast hN_rank.symm j, by simpa using hj⟩⟩
  have hstdN : IsStandardColoring N c' := by
    refine isStandardColoring_iff_rk.mpr ⟨hrcfN, kN, hkN_inj, hkN_range, fun i ↦ ?_⟩
    let i' : Fin M.rank := Fin.cast hN_rank i
    have hU_eq : (⋃ j ≤ i, colorClass N c' (kN j)) = ⋃ j ≤ i', colorClass M c' (k j) := by
      ext x; simp only [mem_iUnion, exists_prop, mem_colorClass_iff, hNE, kN, Function.comp_apply]
      exact ⟨fun ⟨j, hji, hx⟩ ↦ ⟨Fin.cast hN_rank j, Fin.le_def.mpr hji, hx⟩,
        fun ⟨j, hji', hx⟩ ↦ ⟨Fin.cast hN_rank.symm j, Fin.le_def.mpr hji', by simpa using hx⟩⟩
    rw [hU_eq]; apply le_antisymm
    · exact (rk_le_of_isReduction hred _).trans_eq (by rw [hrkM i']; rfl)
    · have hUE : (⋃ j ≤ i', colorClass M c' (k j)) ⊆ N.E := by
        rw [hNE]; exact iUnion₂_subset fun j _ ↦ colorClass_subset_ground M c' (k j)
      refine le_trans ?_ (hrcfN.ncard_image_le_rk hUE)
      let g : Fin (i.1 + 1) → γ₁ ⊕ γ₂ :=
        fun a ↦ k ⟨a.1, lt_of_le_of_lt (Nat.le_of_lt_succ a.2) i'.2⟩
      have hg_inj : Function.Injective g := fun a₁ a₂ h ↦ Fin.ext (Fin.mk.inj (hkinj h))
      have hg_sub : Set.range g ⊆ c' '' (⋃ j ≤ i', colorClass M c' (k j)) := by
        rintro _ ⟨a, rfl⟩
        let j : Fin M.rank := ⟨a.1, lt_of_le_of_lt (Nat.le_of_lt_succ a.2) i'.2⟩
        obtain ⟨e, heE, hce⟩ := colorClass_nonempty_iff.mpr (hkrange ▸ mem_range_self j)
        exact ⟨e, mem_iUnion₂.mpr ⟨j, Fin.le_def.mpr (Nat.le_of_lt_succ a.2), heE, hce⟩, hce⟩
      rw [← Fintype.card_fin (i.1 + 1), ← Nat.card_eq_fintype_card,
        ← Set.ncard_range_of_injective hg_inj]
      exact Set.ncard_le_ncard hg_sub
        ((M.ground_finite.image c').subset (Set.image_mono (hNE ▸ hUE)))
  have hNR_F : N ↾ F = M ↾ F := by
    have h := Matroid.disjointSum_restrict_left (M ↾ F) (M ／ F) hdisjF
    rwa [Matroid.restrict_ground_eq] at h
  have hNrk_F : (c' '' F).ncard = N.rk F := by
    rw [← N.restrict_rk_eq (X := F) Subset.rfl, hNR_F, M.restrict_rk_eq Subset.rfl, hncard_F]
  have hNR_C : N ↾ (M.E \ F) = M ／ F := by
    have h := Matroid.disjointSum_restrict_right (M ↾ F) (M ／ F) hdisjF
    rwa [Matroid.contract_ground] at h
  have hNrk_C : (c' '' (M.E \ F)).ncard = N.rk (M.E \ F) := by
    rw [← N.restrict_rk_eq (X := M.E \ F) Subset.rfl, hNR_C,
      ← Matroid.contract_ground (M := M) (C := F), Matroid.rk_ground,
      Matroid.contract_ground, hncard_compl]
  exact ⟨(isStandardColoring_congr_of_injOn (fun e he ↦ hc'_F e he) Sum.inl_injective.injOn).mp
      (hNR_F ▸ hstdN.restrict (hNE.symm ▸ hFE) hNrk_F),
    (isStandardColoring_congr_of_injOn (fun e he ↦ hc'_compl e he) Sum.inr_injective.injOn).mp
      (hNR_C ▸ hstdN.restrict (hNE.symm ▸ sdiff_subset) hNrk_C)⟩

/-- If `F` is a flat of a finite loopless matroid `M` and `M ↾ F` admits a non-standard
rank-preserving rainbow circuit-free coloring `c : α → γ`, then `M` admits a non-standard
rank-preserving rainbow circuit-free coloring `c' : α → γ ⊕ ℕ`. -/
theorem exists_nonstandard_coloring_of_isFlat_restrict {M : Matroid α} [M.Finite] [M.Loopless]
    {F : Set α} (hF : M.IsFlat F)
    (h : ∃ c : α → γ, IsRainbowCircuitFree (M ↾ F) c ∧
      IsRankPreservingColoring (M ↾ F) c ∧ ¬ IsStandardColoring (M ↾ F) c) :
    ∃ c' : α → γ ⊕ ℕ, IsRainbowCircuitFree M c' ∧
      IsRankPreservingColoring M c' ∧ ¬ IsStandardColoring M c' := by
  obtain ⟨c₁, hrcf₁, hrp₁, hnstd₁⟩ := h
  have hMC_fin : (M ／ F).Finite := ⟨M.ground_finite.sdiff⟩
  have hMC_ll : (M ／ F).Loopless := contract_loopless_of_isFlat hF
  obtain ⟨c₂, hstd₂⟩ := exists_isStandardColoring (M ／ F)
  obtain ⟨c', hrcfM, hrpM, himp⟩ :=
    glue_flat_colorings hF hrcf₁ hrp₁ hstd₂.isRainbowCircuitFree hstd₂.isRankPreservingColoring
  exact ⟨c', hrcfM, hrpM, fun hstdM ↦ hnstd₁ (himp hstdM).1⟩

/-- If `F` is a flat of a finite loopless matroid `M` and `M ／ F` admits a non-standard
rank-preserving rainbow circuit-free coloring `c : α → γ`, then `M` admits a non-standard
rank-preserving rainbow circuit-free coloring `c' : α → γ ⊕ ℕ`. -/
theorem exists_nonstandard_coloring_of_isFlat_contract {M : Matroid α} [M.Finite] [M.Loopless]
    {F : Set α} (hF : M.IsFlat F)
    (h : ∃ c : α → γ, IsRainbowCircuitFree (M ／ F) c ∧
      IsRankPreservingColoring (M ／ F) c ∧ ¬ IsStandardColoring (M ／ F) c) :
    ∃ c' : α → γ ⊕ ℕ, IsRainbowCircuitFree M c' ∧
      IsRankPreservingColoring M c' ∧ ¬ IsStandardColoring M c' := by
  obtain ⟨c₂, hrcf₂, hrp₂, hnstd₂⟩ := h; have hFE := hF.subset_ground
  have hMF_fin : (M ↾ F).Finite := ⟨M.set_finite F hFE⟩
  have hMF_ll : (M ↾ F).Loopless := Matroid.loopless_iff_forall_isNonloop.mpr fun e he ↦
    Matroid.restrict_isNonloop_iff.mpr ⟨M.isNonloop_of_loopless (hFE he), he⟩
  obtain ⟨c₁, hstd₁⟩ := exists_isStandardColoring (M ↾ F)
  obtain ⟨c₀, hrcfM, hrpM, himp⟩ :=
    glue_flat_colorings hF hstd₁.isRainbowCircuitFree hstd₁.isRankPreservingColoring hrcf₂ hrp₂
  let sw : ℕ ⊕ γ ≃ γ ⊕ ℕ := Equiv.sumComm ℕ γ
  exact ⟨sw ∘ c₀,
    fun _ hC hrb ↦ hrcfM hC ((isRainbowSet_comp_iff_of_injOn sw.injective.injOn).mp hrb),
    by rw [isRankPreservingColoring_def, numColors_comp_of_injOn sw.injective.injOn]; exact hrpM,
    fun hstd_sw ↦ hnstd₂ (himp ((isStandardColoring_congr_of_injOn
      (M := M) (c := c₀) (c' := sw ∘ c₀) (f := sw) (fun _ _ ↦ rfl)
      sw.injective.injOn).mp hstd_sw)).2⟩

/-- **Minor Permanence of Non-Standard Colorings**: if `F` is a flat of a finite loopless matroid
`M` and either `M ↾ F` or `M ／ F` admits a non-standard rank-preserving rainbow circuit-free
coloring, then `M` admits a non-standard rank-preserving rainbow circuit-free `ℕ`-coloring. -/
theorem exists_nonstandard_coloring_of_isFlat_restrict_or_contract {M : Matroid α}
    [M.Finite] [M.Loopless] {F : Set α} (hF : M.IsFlat F)
    (h : (∃ c : α → γ, IsRainbowCircuitFree (M ↾ F) c ∧
            IsRankPreservingColoring (M ↾ F) c ∧ ¬ IsStandardColoring (M ↾ F) c) ∨
          (∃ c : α → γ, IsRainbowCircuitFree (M ／ F) c ∧
            IsRankPreservingColoring (M ／ F) c ∧ ¬ IsStandardColoring (M ／ F) c)) :
    ∃ c' : α → ℕ, IsRainbowCircuitFree M c' ∧
      IsRankPreservingColoring M c' ∧ ¬ IsStandardColoring M c' := by
  obtain ⟨c₀, hrcf, hrp, hnstd⟩ := h.elim (exists_nonstandard_coloring_of_isFlat_restrict hF)
    (exists_nonstandard_coloring_of_isFlat_contract hF)
  obtain ⟨c', h₁, h₂, h₃⟩ := reindex_coloring_to_nat (M := M) (c := c₀)
  exact ⟨c', h₁.mpr hrcf, h₂.mpr hrp, fun hs ↦ hnstd (h₃.mp hs)⟩

/-- Explicit non-standard rank-preserving rainbow circuit-free coloring of `Matroid.unif 2 4`:
partitioning the four elements into two color classes of size two avoids rainbow `3`-element
circuits while having no monochromatic `3`-element cocircuit. -/
theorem unif_two_four_exists_nonstandard_coloring :
    ∃ c : Fin 4 → ℕ, IsRainbowCircuitFree (Matroid.unif 2 4) c ∧
      IsRankPreservingColoring (Matroid.unif 2 4) c ∧
      ¬ IsStandardColoring (Matroid.unif 2 4) c := by
  let U := Matroid.unif 2 4
  let c : Fin 4 → ℕ := fun i ↦ if i.1 < 2 then 0 else 1
  have hc_img : c '' U.E = {0, 1} := by
    ext n; simp only [U, Matroid.unif_ground, image_univ, mem_range, mem_insert_iff,
      mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [c] at hi <;> omega,
      fun hn ↦ hn.elim (fun h ↦ ⟨0, by simp [c, h]⟩) (fun h ↦ ⟨2, by simp [c, h]⟩)⟩
  have hrcf : IsRainbowCircuitFree U c :=
    isRainbowCircuitFree_iff_forall_isRainbowSet_indep.mpr fun X hXE hrb ↦ by
      have hX_le : X.ncard ≤ 2 := by
        rw [← Set.InjOn.ncard_image hrb]
        exact (Set.ncard_le_ncard (hc_img ▸ Set.image_mono hXE) (by simp)).trans (by simp)
      exact U.indep_of_encard_le_two hXE
        (X.toFinite.cast_ncard_eq.symm.trans_le (Nat.cast_le.mpr hX_le))
  have hrp : IsRankPreservingColoring U c := by
    rw [isRankPreservingColoring_def, numColors_def, hc_img, Matroid.unif_rank_eq 2 4]; simp
  have hnstd : ¬ IsStandardColoring U c := fun hstd ↦ by
    obtain ⟨k, hk_mem, e, he, heq⟩ :=
      hstd.exists_parallelClass_colorClass (by simp [U, Matroid.unif_rank_eq])
    rw [Matroid.parallelClass_eq_singleton_of_simple he.1] at heq
    have hne_pair (a b : Fin 4) (hab : a ≠ b) (ha : c a = k) (hb : c b = k) : False := by
      have hae : a ∈ ({e} : Set (Fin 4)) := heq ▸ mem_colorClass_iff.mpr ⟨trivial, ha⟩
      have hbe : b ∈ ({e} : Set (Fin 4)) := heq ▸ mem_colorClass_iff.mpr ⟨trivial, hb⟩
      exact hab ((mem_singleton_iff.mp hae).trans (mem_singleton_iff.mp hbe).symm)
    rcases hc_img ▸ hk_mem with rfl | rfl
    · exact hne_pair 0 1 (by decide) (by simp [c]) (by simp [c])
    · exact hne_pair 2 3 (by decide) (by simp [c]) (by simp [c])
  exact ⟨c, hrcf, hrp, hnstd⟩

private lemma iso_simple_of_simple {β : Type*} {K : Matroid α} {L : Matroid β}
    (g : K.Iso L) [L.Simple] : K.Simple :=
  ⟨fun I hIE hI ↦ (g.indep_image_iff hIE).mp
    (L.indep_of_encard_le_two (g.image_subset_ground I) (by rwa [g.encard_image hIE]))⟩

/-- **Non-Binary Existence of Non-Standard Colorings**: every finite loopless non-binary matroid
`M` admits a rainbow circuit-free coloring `c : α → ℕ` with `M.rank` colors that is not standard. -/
theorem exists_nonstandard_coloring_of_not_isBinary {M : Matroid α} [M.Finite] [M.Loopless]
    (hnb : ¬ M.IsBinary) :
    ∃ c : α → ℕ, IsRainbowCircuitFree M c ∧
      IsRankPreservingColoring M c ∧ ¬ IsStandardColoring M c := by
  classical
  obtain ⟨M₀, hM₀_min, ⟨iso⟩⟩ : M.HasIsoMinor (Matroid.unif 2 4) :=
    by_contra fun h ↦ hnb (Matroid.isBinary_iff_not_hasIsoMinor_unif_two_four.mpr h)
  have hM₀_simple : M₀.Simple := iso_simple_of_simple iso
  obtain ⟨C, D, hCE, _, _, hM₀_eq⟩ := hM₀_min.exists_eq_contract_delete_disjoint
  let T : Set α := M₀.E
  have hM₀_res : M₀ = (M ／ C) ↾ T := by
    rw [hM₀_eq, Matroid.delete_eq_restrict]; congr 1
    exact (show T = (M ／ C).E \ D from by rw [← Matroid.delete_ground, ← hM₀_eq]).symm
  let F : Set α := M.closure C
  have hF : M.IsFlat F := M.isFlat_closure C
  have hTF_disj : T ⊆ M.E \ F := fun x hxT ↦ by
    have hx_con : (M ／ C).IsNonloop x := (hM₀_res ▸ M₀.isNonloop_of_loopless hxT).of_restrict
    exact ⟨hx_con.mem_ground.1, fun hxF ↦
      hx_con.not_isLoop (Matroid.contract_isLoop_iff_mem_closure.mpr ⟨hxF, hx_con.mem_ground.2⟩)⟩
  have hM₀_F : M₀ = (M ／ F) ↾ T := by
    rw [hM₀_res]; obtain ⟨BC, hBC⟩ := M.exists_isBasis C hCE
    have hBF : M.IsBasis BC F := hBC.isBasis_closure_right
    refine Matroid.ext_indep rfl fun I (hIT : I ⊆ T) ↦ ?_
    have hdC := disjoint_sdiff_right.mono (M.subset_closure C hCE) (hIT.trans hTF_disj)
    have hdF := disjoint_sdiff_right.mono_right (hIT.trans hTF_disj)
    rw [Matroid.restrict_indep_iff, Matroid.restrict_indep_iff, and_iff_left hIT,
      and_iff_left hIT, hBC.contract_indep_iff, hBF.contract_indep_iff,
      and_iff_left hdC, and_iff_left hdF]
  let M₁ : Matroid α := M ／ F
  have hM₁_fin : M₁.Finite := ⟨M.ground_finite.sdiff⟩
  have hM₁_ll : M₁.Loopless := contract_loopless_of_isFlat hF
  let G : Set α := M₁.closure T
  have hG : M₁.IsFlat G := M₁.isFlat_closure T
  have hTG : T ⊆ G := M₁.subset_closure T hTF_disj
  let N : Matroid α := M₁ ↾ G
  have hN_fin : N.Finite := ⟨M₁.set_finite G hG.subset_ground⟩
  have hN_ll : N.Loopless := Matroid.loopless_iff_forall_isNonloop.mpr fun e he ↦
    Matroid.restrict_isNonloop_iff.mpr ⟨M₁.isNonloop_of_loopless (hG.subset_ground he), he⟩
  have hNT : N ↾ T = M₀ := by rw [hM₀_F, Matroid.restrict_restrict_eq _ hTG]
  have hN_rank : N.rank = 2 := by
    rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, M₁.restrict_rk_eq Subset.rfl,
      M₁.rk_closure_eq, ← M₁.restrict_rk_eq (X := T) Subset.rfl, ← hM₀_F,
      show T = M₀.E from rfl, Matroid.rk_ground, iso.rank_eq, Matroid.unif_rank_eq 2 4]; norm_num
  let t : Fin 4 → α := fun i ↦ (iso.toEquiv.symm ⟨i, trivial⟩).1
  have ht_mem : ∀ i : Fin 4, t i ∈ T := fun i ↦ (iso.toEquiv.symm ⟨i, trivial⟩).2
  have ht_inj : Function.Injective t := fun i j hij ↦
    congr_arg Subtype.val (iso.toEquiv.symm.injective (Subtype.ext hij))
  have ht_not_par : ∀ {i j : Fin 4}, i ≠ j → ¬ N.Parallel (t i) (t j) := fun hij hpar ↦ by
    have hpT : (N ↾ T).Parallel (t _) (t _) :=
      (Matroid.restrict_parallel_iff hTG).mpr ⟨ht_mem _, ht_mem _, hpar⟩
    rw [hNT] at hpT; exact hij (ht_inj hpT.eq_of_simple)
  let cN : α → ℕ := fun x ↦ if N.Parallel x (t 0) ∨ N.Parallel x (t 1) then 0 else 1
  have hcN_par : ∀ {x y : α}, N.Parallel x y → cN x = cN y := fun hxy ↦ by
    have h0 : N.Parallel _ (t 0) ↔ N.Parallel _ (t 0) := ⟨hxy.symm.trans, hxy.trans⟩
    have h1 : N.Parallel _ (t 1) ↔ N.Parallel _ (t 1) := ⟨hxy.symm.trans, hxy.trans⟩
    simp only [cN, h0, h1]
  have hcN_t0 : cN (t 0) = 0 := by
    dsimp only [cN]; split_ifs with hp
    · rfl
    · exact False.elim (hp (Or.inl (N.isNonloop_of_loopless (hTG (ht_mem 0))).parallel_refl))
  have hcN_t1 : cN (t 1) = 0 := by
    dsimp only [cN]; split_ifs with hp
    · rfl
    · exact False.elim (hp (Or.inr (N.isNonloop_of_loopless (hTG (ht_mem 1))).parallel_refl))
  have hcN_t2 : cN (t 2) = 1 := by
    simp [cN, ht_not_par (by decide : (2 : Fin 4) ≠ 0), ht_not_par (by decide : (2 : Fin 4) ≠ 1)]
  have hcN_t3 : cN (t 3) = 1 := by
    simp [cN, ht_not_par (by decide : (3 : Fin 4) ≠ 0), ht_not_par (by decide : (3 : Fin 4) ≠ 1)]
  have hcN_img : cN '' N.E = {0, 1} := by
    refine Subset.antisymm (by rintro _ ⟨x, _, rfl⟩; simp only [cN]; split_ifs <;> simp) ?_
    rintro n (rfl | rfl)
    · exact ⟨t 0, hTG (ht_mem 0), hcN_t0⟩
    · exact ⟨t 2, hTG (ht_mem 2), hcN_t2⟩
  have hrcfN : IsRainbowCircuitFree N cN :=
    isRainbowCircuitFree_iff_forall_isRainbowSet_indep.mpr fun X hXG hrb ↦ by
      have hXfin : X.Finite := N.set_finite X hXG
      have hX_le : X.ncard ≤ 2 := by
        rw [← Set.InjOn.ncard_image hrb]
        exact (Set.ncard_le_ncard (hcN_img ▸ Set.image_mono hXG) (by simp)).trans (by simp)
      rcases le_or_gt X.ncard 1 with h1 | h2
      · exact Matroid.subsingleton_indep ((Set.ncard_le_one hXfin).mp h1) hXG
      · obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp (by omega : X.ncard = 2)
        have hnpar : ¬ N.Parallel x y := fun hp ↦
          hxy (hrb (mem_insert x _) (mem_insert_of_mem x (mem_singleton y)) (hcN_par hp))
        have hx_nl := N.isNonloop_of_loopless (hXG (mem_insert x _))
        have hy_nl := N.isNonloop_of_loopless (hXG (mem_insert_of_mem x (mem_singleton y)))
        by_contra hnot_ind
        exact hnpar ⟨hx_nl, hy_nl,
          (hx_nl.closure_eq_closure_iff_eq_or_dep hy_nl).mpr (Or.inr hnot_ind)⟩
  have hrpN : IsRankPreservingColoring N cN := by
    rw [isRankPreservingColoring_def, numColors_def, hcN_img, hN_rank]; simp
  have hnstdN : ¬ IsStandardColoring N cN := fun hstdN ↦ by
    obtain ⟨_, k, _, hkrange, hrk0⟩ := isStandardColoring_iff_rk.mp hstdN
    let i₀ : Fin N.rank := ⟨0, by omega⟩
    have hrk_class : N.rk (colorClass N cN (k i₀)) = 1 := by
      have h0 := hrk0 i₀; rwa [prefix_le_zero (fun j ↦ colorClass N cN (k j)) (by omega)] at h0
    have hcontra (i j : Fin 4) (hij : i ≠ j) {n : ℕ} (hi : cN (t i) = n) (hj : cN (t j) = n)
        (hrkn : N.rk (colorClass N cN n) = 1) : False := by
      have hm0 : M₀.Indep {t i, t j} := Matroid.pair_indep (ht_mem i) (ht_mem j)
      rw [← hNT, Matroid.restrict_indep_iff] at hm0
      have hsub : ({t i, t j} : Set α) ⊆ colorClass N cN n :=
        insert_subset ⟨hTG (ht_mem i), hi⟩ (singleton_subset_iff.mpr ⟨hTG (ht_mem j), hj⟩)
      have hle := N.rk_mono hsub
      rw [hm0.1.rk_eq_ncard, Set.ncard_pair (ht_inj.ne hij), hrkn] at hle; omega
    rcases (hcN_img ▸ hkrange ▸ mem_range_self i₀ : k i₀ ∈ ({0, 1} : Set ℕ)) with hk0 | hk1
    · exact hcontra 0 1 (by decide) hcN_t0 hcN_t1 (hk0 ▸ hrk_class)
    · exact hcontra 2 3 (by decide) hcN_t2 hcN_t3 (mem_singleton_iff.mp hk1 ▸ hrk_class)
  have hexM₁ := exists_nonstandard_coloring_of_isFlat_restrict_or_contract (M := M₁) hG
    (Or.inl ⟨cN, hrcfN, hrpN, hnstdN⟩)
  exact exists_nonstandard_coloring_of_isFlat_restrict_or_contract hF (Or.inr hexM₁)

end MinorsAndNonBinary

/-! ### 4. General Color-Count Bounds for Rainbow Circuit-Free Colorings -/

section ColorCountBounds

private lemma ncard_biUnion_le_sum {β ι : Type*} {s : Finset ι} {f : ι → Set β} :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    exact (Set.ncard_union_le (f a) (⋃ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

private lemma ncard_biUnion_eq_sum_of_disjoint {β ι : Type*} {s : Finset ι} {f : ι → Set β}
    (hfin : ∀ i ∈ s, (f i).Finite)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hfa := hfin a (Finset.mem_insert_self a s)
    have hfs := s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h ↦ has (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert has, Set.ncard_union_eq hd hfa hfs,
      ih (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦
          hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- **Circuit-Family Lower and Upper Bounds on Color Counts**: if `M` is a finite matroid, `g ≥ 3`,
`𝒞` is a family of circuits of `M` such that at most `i - 1` members of `𝒞` intersect any `i`-set
`X ⊆ M.E` (`1 ≤ i ≤ g - 1`) in at least `2` elements, and `c` is a rainbow circuit-free coloring
of `M` in which every color class has size at most `g - 1`, then the number of colors used on `M.E`
lies between `𝒞.ncard / (g - 2)` and `M.E.ncard - 𝒞.ncard`. -/
theorem numColors_bounds_of_isRainbowCircuitFree {α γ : Type*} {M : Matroid α} [M.Finite]
    {g : ℕ} (hg : 3 ≤ g) {𝒞 : Set (Set α)} (h𝒞 : ∀ C ∈ 𝒞, M.IsCircuit C)
    (hcap : ∀ i, 1 ≤ i → i ≤ g - 1 → ∀ X ⊆ M.E, X.ncard = i →
      {C ∈ 𝒞 | 2 ≤ (X ∩ C).ncard}.ncard ≤ i - 1)
    {c : α → γ} (hrcf : IsRainbowCircuitFree M c)
    (hclass : ∀ k, (colorClass M c k).ncard ≤ g - 1) :
    𝒞.ncard ≤ (g - 2) * numColors M c ∧
      (𝒞.ncard : ℝ) / (g - 2 : ℝ) ≤ (numColors M c : ℝ) ∧
      numColors M c + 𝒞.ncard ≤ M.E.ncard ∧
      numColors M c ≤ M.E.ncard - 𝒞.ncard := by
  classical
  have h𝒞_fin : 𝒞.Finite := M.ground_finite.powerset.subset fun C hC ↦ (h𝒞 C hC).subset_ground
  have hK_fin : (c '' M.E).Finite := M.ground_finite.image c
  let Kf : Finset γ := hK_fin.toFinset
  have hKf_card : Kf.card = numColors M c := by
    rw [numColors_def, Set.ncard_eq_toFinset_card _ hK_fin]
  let 𝒞k : γ → Set (Set α) := fun k ↦ {C ∈ 𝒞 | 2 ≤ (colorClass M c k ∩ C).ncard}
  have h𝒞k_fin : ∀ k, (𝒞k k).Finite := fun _ ↦ h𝒞_fin.subset fun _ h ↦ h.1
  have h𝒞_cov : 𝒞 ⊆ ⋃ k ∈ Kf, 𝒞k k := fun C hC_mem ↦ by
    have hC_circ := h𝒞 C hC_mem
    have hnot_inj : ¬ Set.InjOn c C := hrcf hC_circ
    rw [Set.InjOn] at hnot_inj; push Not at hnot_inj
    obtain ⟨x₁, hx₁C, x₂, hx₂C, hce, hne⟩ := hnot_inj
    have hx₁E := hC_circ.subset_ground hx₁C; have hx₂E := hC_circ.subset_ground hx₂C
    have hpair_sub : ({x₁, x₂} : Set α) ⊆ colorClass M c (c x₁) ∩ C :=
      pair_subset ⟨⟨hx₁E, rfl⟩, hx₁C⟩ ⟨⟨hx₂E, hce.symm⟩, hx₂C⟩
    have h2 : 2 ≤ (colorClass M c (c x₁) ∩ C).ncard := by
      rw [← Set.ncard_pair hne]
      exact Set.ncard_le_ncard hpair_sub
        (M.ground_finite.subset (inter_subset_left.trans (colorClass_subset_ground M c (c x₁))))
    exact mem_iUnion₂.mpr ⟨c x₁, hK_fin.mem_toFinset.mpr ⟨x₁, hx₁E, rfl⟩, hC_mem, h2⟩
  have h𝒞_le_sum : 𝒞.ncard ≤ ∑ k ∈ Kf, (𝒞k k).ncard :=
    (Set.ncard_le_ncard h𝒞_cov (Kf.finite_toSet.biUnion fun k _ ↦ h𝒞k_fin k)).trans
      ncard_biUnion_le_sum
  have hclass_pos : ∀ k ∈ Kf, 1 ≤ (colorClass M c k).ncard := fun k hk ↦
    (Set.ncard_pos (M.ground_finite.subset (colorClass_subset_ground M c k))).mpr
      (colorClass_nonempty_iff.mpr (hK_fin.mem_toFinset.mp hk))
  have h𝒞k_bound : ∀ k ∈ Kf, (𝒞k k).ncard ≤ (colorClass M c k).ncard - 1 := fun k hk ↦
    hcap _ (hclass_pos k hk) (hclass k) _ (colorClass_subset_ground M c k) rfl
  have hlow_nat : 𝒞.ncard ≤ (g - 2) * numColors M c := by
    calc 𝒞.ncard
      _ ≤ ∑ k ∈ Kf, (𝒞k k).ncard := h𝒞_le_sum
      _ ≤ ∑ _k ∈ Kf, (g - 2) := Finset.sum_le_sum fun k hk ↦ by
          have hb := h𝒞k_bound k hk; have hc := hclass k; omega
      _ = (g - 2) * numColors M c := by rw [Finset.sum_const, smul_eq_mul, hKf_card, mul_comm]
  have hlow_real : (𝒞.ncard : ℝ) / (g - 2 : ℝ) ≤ (numColors M c : ℝ) := by
    have hg3 : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (g : ℝ) - 2)]
    have hcast : (𝒞.ncard : ℝ) ≤ ((g - 2 : ℕ) : ℝ) * (numColors M c : ℝ) := by
      exact_mod_cast hlow_nat
    rw [Nat.cast_sub (by omega : 2 ≤ g), mul_comm] at hcast; exact hcast
  have hE_union : (⋃ k ∈ Kf, colorClass M c k) = M.E :=
    Subset.antisymm (iUnion₂_subset fun k _ ↦ colorClass_subset_ground M c k) fun e he ↦
      mem_iUnion₂.mpr ⟨c e, hK_fin.mem_toFinset.mpr ⟨e, he, rfl⟩, he, rfl⟩
  have hE_sum : ∑ k ∈ Kf, (colorClass M c k).ncard = M.E.ncard := by
    rw [← ncard_biUnion_eq_sum_of_disjoint
      (fun k _ ↦ M.ground_finite.subset (colorClass_subset_ground M c k))
      (fun k₁ _ k₂ _ hne ↦ pairwise_disjoint_colorClass M c hne), hE_union]
  have hup_add : numColors M c + 𝒞.ncard ≤ M.E.ncard := by
    have hcard_eq : Kf.card = ∑ _k ∈ Kf, 1 := by simp
    have hsum_add : Kf.card + ∑ k ∈ Kf, (𝒞k k).ncard ≤ ∑ k ∈ Kf, (colorClass M c k).ncard := by
      rw [hcard_eq, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hb := h𝒞k_bound k hk; have hp := hclass_pos k hk; omega
    rw [hKf_card, hE_sum] at hsum_add; omega
  exact ⟨hlow_nat, hlow_real, hup_add, by omega⟩

end ColorCountBounds

end Papers.arxiv_2012_05037
