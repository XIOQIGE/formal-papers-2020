module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Negation and Implication
   in Partition Logic", arXiv:2007.05192 (v1), https://arxiv.org/abs/2007.05192. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Order.Setoid.Partition

/-!
# Partition Logic: Partitions, Relations, Ditsets, and Implication

Core definitions and API for partition logic on `(Setoid.Partitions U)ᵒᵈ` (the refinement order
where discrete `⊤` refines every partition and indiscrete `⊥` is coarsest), bridging blocks,
equivalence relations (`Setoid U`), complementary partition relations, ditsets, indit sets, and
the blockwise partition implication `partImp`, absolute negation `absNeg`, and relative
`π`-negation `relNeg`.

## Main declarations

- `blocks`, `toSetoid`, `ofSetoid`, `ofPartition`, `partition_ext`, `le_iff_toSetoid_le`,
  `le_iff_blocks_subset`, `mem_blocks_eq_biUnion_of_le`, `mem_blocks_top_iff`, `mem_blocks_bot_iff`,
  `mem_blocks_sup_iff`, `toSetoid_inf_eq_eqvGen`, `mem_blocks_inf_char`: refinement lattice API on
  `(Setoid.Partitions U)ᵒᵈ`.
- `IsEquivRelSet`, `isEquivRelSet_iff_equivalence`, `IsPartitionRel`,
  `isEquivRelSet_compl_iff_isPartitionRel`, `isPartitionRel_compl_iff_isEquivRelSet`:
  complementary correspondence between equivalence relations and irreflexive, symmetric,
  anti-transitive partition relations.
- `dit`, `indit`, `dit_eq_compl_indit`, `indit_eq_biUnion`, `le_iff_dit_subset`, `ofPartitionRel`,
  `partitionRelOrderIso`: ditsets, indit sets, and order isomorphism from partitions to partition
  relations ordered by inclusion.
- `impBlocks`, `partImp`, `mem_blocks_partImp_iff`, `toSetoid_partImp_iff`, `partImp_eq_top_iff`,
  `le_partImp`, `absNeg`, `relNeg`: blockwise partition implication and negations.

## Source correspondence

- `Negation-implicationInPartitionLogic2.tex` (`arXiv:2007.05192v1`):
  - Section 2 (lines 93–193): partitions, equivalence relations, partition relations, `dit`/`indit`,
    refinement order, discrete/indiscrete bounds, join, meet, and partition-relation isomorphism.
  - Section 3 (lines 214–245): set-of-blocks definition of `σ ⇒ π`, `σ ⇒ π = 1 ↔ σ ≾ π`,
    absolute negation `¬ σ := σ ⇒ 0`, and relative `π`-negation.
-/

public section

namespace Papers.arxiv_2007_05192

universe u

section LatticeBasics

variable {U : Type u}

/-- The set of blocks of a partition `π` in the refinement order `(Setoid.Partitions U)ᵒᵈ`. -/
def blocks (π : (Setoid.Partitions U)ᵒᵈ) : Set (Set U) :=
  π.ofDual.toSet

/-- Definitional unfolding of `blocks`. -/
theorem blocks_def (π : (Setoid.Partitions U)ᵒᵈ) : blocks π = π.ofDual.toSet :=
  (rfl)

/-- Every `blocks π` is a set-theoretic partition of `U`. -/
theorem isPartition_blocks (π : (Setoid.Partitions U)ᵒᵈ) : Setoid.IsPartition (blocks π) :=
  π.ofDual.isPartition

/-- Every block of `π` is nonempty. -/
theorem nonempty_of_mem_blocks {π : (Setoid.Partitions U)ᵒᵈ} {B : Set U} (hB : B ∈ blocks π) :
    B.Nonempty :=
  Setoid.nonempty_of_mem_partition (isPartition_blocks π) hB

/-- The empty set is not a block of `π`. -/
theorem empty_notMem_blocks (π : (Setoid.Partitions U)ᵒᵈ) : ∅ ∉ blocks π :=
  (isPartition_blocks π).1

/-- Distinct blocks of `π` are pairwise disjoint. -/
theorem pairwiseDisjoint_blocks (π : (Setoid.Partitions U)ᵒᵈ) : (blocks π).PairwiseDisjoint id :=
  (isPartition_blocks π).pairwiseDisjoint

/-- The union of all blocks of `π` is `Set.univ`. -/
theorem sUnion_blocks_eq_univ (π : (Setoid.Partitions U)ᵒᵈ) : ⋃₀ blocks π = Set.univ :=
  (isPartition_blocks π).sUnion_eq_univ

/-- Every element of `U` lies in a unique block of `π`. -/
theorem existsUnique_mem_blocks (π : (Setoid.Partitions U)ᵒᵈ) (x : U) :
    ∃! B ∈ blocks π, x ∈ B :=
  (isPartition_blocks π).2 x

/-- If `x` lies in two blocks `B₁, B₂ ∈ blocks π`, then `B₁ = B₂`. -/
theorem eq_of_mem_blocks {π : (Setoid.Partitions U)ᵒᵈ} {x : U} {B₁ B₂ : Set U}
    (h₁ : B₁ ∈ blocks π) (hx₁ : x ∈ B₁) (h₂ : B₂ ∈ blocks π) (hx₂ : x ∈ B₂) : B₁ = B₂ :=
  Setoid.eq_of_mem_eqv_class (isPartition_blocks π).2 h₁ hx₁ h₂ hx₂

/-- Equivalence relation (`Setoid U`) corresponding to `π : (Setoid.Partitions U)ᵒᵈ`. -/
@[instance_reducible]
def toSetoid (π : (Setoid.Partitions U)ᵒᵈ) : Setoid U :=
  (Setoid.Partition.orderIso U).symm π.ofDual

/-- Definitional unfolding of `toSetoid`. -/
theorem toSetoid_def (π : (Setoid.Partitions U)ᵒᵈ) :
    toSetoid π = (Setoid.Partition.orderIso U).symm π.ofDual :=
  (rfl)

/-- Constructs a partition in `(Setoid.Partitions U)ᵒᵈ` from an equivalence relation `r`. -/
def ofSetoid (r : Setoid U) : (Setoid.Partitions U)ᵒᵈ :=
  OrderDual.toDual (Setoid.Partition.orderIso U r)

/-- Definitional unfolding of `ofSetoid`. -/
theorem ofSetoid_def (r : Setoid U) :
    ofSetoid r = OrderDual.toDual (Setoid.Partition.orderIso U r) :=
  (rfl)

/-- Constructs a partition in `(Setoid.Partitions U)ᵒᵈ` from a set of blocks `c` satisfying
`Setoid.IsPartition c`. -/
def ofPartition {c : Set (Set U)} (hc : Setoid.IsPartition c) : (Setoid.Partitions U)ᵒᵈ :=
  OrderDual.toDual ⟨c, hc⟩

/-- Definitional unfolding of `ofPartition`. -/
theorem ofPartition_def {c : Set (Set U)} (hc : Setoid.IsPartition c) :
    ofPartition hc = OrderDual.toDual ⟨c, hc⟩ :=
  (rfl)

/-- Blocks of `ofPartition hc` are precisely `c`. -/
@[simp]
theorem blocks_ofPartition {c : Set (Set U)} (hc : Setoid.IsPartition c) :
    blocks (ofPartition hc) = c :=
  (rfl)

/-- Recovering `toSetoid` from `ofSetoid r` yields `r`. -/
@[simp]
theorem toSetoid_ofSetoid (r : Setoid U) : toSetoid (ofSetoid r) = r :=
  (Setoid.Partition.orderIso U).left_inv r

/-- Reconstructing a partition from `toSetoid π` yields `π`. -/
@[simp]
theorem ofSetoid_toSetoid (π : (Setoid.Partitions U)ᵒᵈ) : ofSetoid (toSetoid π) = π :=
  congrArg OrderDual.toDual ((Setoid.Partition.orderIso U).right_inv π.ofDual)

/-- `ofSetoid` is injective. -/
theorem ofSetoid_injective : Function.Injective (ofSetoid (U := U)) :=
  Function.LeftInverse.injective toSetoid_ofSetoid

/-- `ofSetoid r₁ = ofSetoid r₂ ↔ r₁ = r₂`. -/
@[simp]
theorem ofSetoid_inj {r₁ r₂ : Setoid U} : ofSetoid r₁ = ofSetoid r₂ ↔ r₁ = r₂ :=
  ofSetoid_injective.eq_iff

/-- `toSetoid` is injective. -/
theorem toSetoid_injective : Function.Injective (toSetoid (U := U)) :=
  Function.LeftInverse.injective ofSetoid_toSetoid

/-- `toSetoid π₁ = toSetoid π₂ ↔ π₁ = π₂`. -/
theorem toSetoid_inj {π₁ π₂ : (Setoid.Partitions U)ᵒᵈ} :
    toSetoid π₁ = toSetoid π₂ ↔ π₁ = π₂ :=
  toSetoid_injective.eq_iff

/-- Two partitions are equal iff they have the same set of blocks. -/
theorem partition_ext {π₁ π₂ : (Setoid.Partitions U)ᵒᵈ} (h : blocks π₁ = blocks π₂) :
    π₁ = π₂ :=
  congrArg OrderDual.toDual (Setoid.Partitions.ext_iff _ _ |>.mpr h)

/-- Two partitions are equal iff their sets of blocks are equal. -/
theorem ext_iff_blocks {π₁ π₂ : (Setoid.Partitions U)ᵒᵈ} : π₁ = π₂ ↔ blocks π₁ = blocks π₂ :=
  ⟨fun h ↦ h ▸ rfl, partition_ext⟩

/-- Two elements `x, y` are related by `toSetoid π` iff they lie in the same block of `π`. -/
theorem toSetoid_r_iff (π : (Setoid.Partitions U)ᵒᵈ) (x y : U) :
    toSetoid π x y ↔ ∃ B ∈ blocks π, x ∈ B ∧ y ∈ B := by
  refine ⟨fun h ↦ ?_, fun ⟨B, hB, hx, hy⟩ ↦ ?_⟩
  · obtain ⟨B, ⟨hB, hx⟩, _⟩ := existsUnique_mem_blocks π x
    have hy : y ∈ B := by
      have hsub := Setoid.eq_eqv_class_of_mem (isPartition_blocks π).2 hB hx
      change y ∈ B
      rw [hsub]
      exact (toSetoid π).symm' h
    exact ⟨B, hB, hx, hy⟩
  · intro s hs hxs
    rwa [eq_of_mem_blocks hs hxs hB hx]

/-- Equivalence between `toSetoid π x y` and block membership preservation. -/
theorem toSetoid_r_iff_forall (π : (Setoid.Partitions U)ᵒᵈ) (x y : U) :
    toSetoid π x y ↔ ∀ B ∈ blocks π, x ∈ B → y ∈ B :=
  Iff.rfl

/-- Blocks of `π` are precisely the equivalence classes of `toSetoid π`. -/
theorem mem_blocks_iff_exists_toSetoid (π : (Setoid.Partitions U)ᵒᵈ) (B : Set U) :
    B ∈ blocks π ↔ ∃ y : U, B = {x | toSetoid π x y} := by
  refine ⟨fun hB ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := nonempty_of_mem_blocks hB
    exact ⟨y, Setoid.eq_eqv_class_of_mem (isPartition_blocks π).2 hB hy⟩
  · rw [hy]
    exact Setoid.eqv_class_mem (isPartition_blocks π).2

/-- Blocks of `ofSetoid r` are precisely the equivalence classes `r.classes`. -/
@[simp]
theorem blocks_ofSetoid (r : Setoid U) : blocks (ofSetoid r) = r.classes :=
  (rfl)

/-- In `toSetoid (ofPartition hc)`, `x` and `y` are equivalent iff they share a block in `c`. -/
theorem toSetoid_ofPartition_r_iff {c : Set (Set U)} (hc : Setoid.IsPartition c) (x y : U) :
    toSetoid (ofPartition hc) x y ↔ ∃ B ∈ c, x ∈ B ∧ y ∈ B := by
  rw [toSetoid_r_iff, blocks_ofPartition]

/-- Refinement order `σ ≤ π` holds iff `toSetoid π ≤ toSetoid σ`. -/
theorem le_iff_toSetoid_le {σ π : (Setoid.Partitions U)ᵒᵈ} :
    σ ≤ π ↔ toSetoid π ≤ toSetoid σ :=
  ((Setoid.Partition.orderIso U).dual.symm.map_rel_iff).symm

/-- Refinement order `σ ≤ π` holds iff every block of `π` is contained in some block of `σ`. -/
theorem le_iff_blocks_subset {σ π : (Setoid.Partitions U)ᵒᵈ} :
    σ ≤ π ↔ ∀ B ∈ blocks π, ∃ C ∈ blocks σ, B ⊆ C := by
  rw [le_iff_toSetoid_le]
  refine ⟨fun h B hB ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨x, hx⟩ := nonempty_of_mem_blocks hB
    obtain ⟨C, ⟨hC, hxC⟩, _⟩ := existsUnique_mem_blocks σ x
    refine ⟨C, hC, fun y hy ↦ ?_⟩
    have hpi : toSetoid π x y := (toSetoid_r_iff π x y).mpr ⟨B, hB, hx, hy⟩
    exact ((toSetoid_r_iff_forall σ x y).mp (h hpi)) C hC hxC
  · obtain ⟨B, hB, hxB, hyB⟩ := (toSetoid_r_iff π x y).mp hxy
    obtain ⟨C, hC, hBC⟩ := h B hB
    exact (toSetoid_r_iff σ x y).mpr ⟨C, hC, hBC hxB, hBC hyB⟩

/-- If `σ ≤ π`, every block `C ∈ blocks σ` is the union of the blocks of `π` contained in `C`. -/
theorem mem_blocks_eq_biUnion_of_le {σ π : (Setoid.Partitions U)ᵒᵈ} (h : σ ≤ π)
    {C : Set U} (hC : C ∈ blocks σ) : C = ⋃ B ∈ {B ∈ blocks π | B ⊆ C}, B := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun hx ↦ ?_, fun ⟨B, ⟨_, hBC⟩, hxB⟩ ↦ hBC hxB⟩
  obtain ⟨B, ⟨hB, hxB⟩, _⟩ := existsUnique_mem_blocks π x
  obtain ⟨C', hC', hBC'⟩ := (le_iff_blocks_subset.mp h) B hB
  have hCC' : C = C' := eq_of_mem_blocks hC hx hC' (hBC' hxB)
  exact ⟨B, ⟨hB, hCC' ▸ hBC'⟩, hxB⟩

/-- `toSetoid ⊤` is the discrete equality setoid `⊥`. -/
@[simp]
theorem toSetoid_top : toSetoid (⊤ : (Setoid.Partitions U)ᵒᵈ) = ⊥ :=
  congrArg OrderDual.ofDual (map_top (Setoid.Partition.orderIso U).dual.symm)

/-- Two elements are related in `toSetoid ⊤` iff they are equal. -/
@[simp]
theorem toSetoid_top_r (x y : U) : toSetoid (⊤ : (Setoid.Partitions U)ᵒᵈ) x y ↔ x = y := by
  rw [toSetoid_top]
  rfl

/-- `toSetoid ⊥` is the universal setoid `⊤`. -/
@[simp]
theorem toSetoid_bot : toSetoid (⊥ : (Setoid.Partitions U)ᵒᵈ) = ⊤ :=
  congrArg OrderDual.ofDual (map_bot (Setoid.Partition.orderIso U).dual.symm)

/-- Every pair of elements is related in `toSetoid ⊥`. -/
@[simp]
theorem toSetoid_bot_r (x y : U) : toSetoid (⊥ : (Setoid.Partitions U)ᵒᵈ) x y ↔ True := by
  rw [toSetoid_bot]
  rfl

/-- `toSetoid (π ⊔ σ)` is the meet `toSetoid π ⊓ toSetoid σ`. -/
@[simp]
theorem toSetoid_sup (π σ : (Setoid.Partitions U)ᵒᵈ) :
    toSetoid (π ⊔ σ) = toSetoid π ⊓ toSetoid σ :=
  congrArg OrderDual.ofDual (map_sup (Setoid.Partition.orderIso U).dual.symm π σ)

/-- `toSetoid (π ⊓ σ)` is the join `toSetoid π ⊔ toSetoid σ`. -/
@[simp]
theorem toSetoid_inf (π σ : (Setoid.Partitions U)ᵒᵈ) :
    toSetoid (π ⊓ σ) = toSetoid π ⊔ toSetoid σ :=
  congrArg OrderDual.ofDual (map_inf (Setoid.Partition.orderIso U).dual.symm π σ)

/-- Blocks of the discrete partition `⊤` are precisely the singletons `{u}`. -/
theorem mem_blocks_top_iff {B : Set U} :
    B ∈ blocks (⊤ : (Setoid.Partitions U)ᵒᵈ) ↔ ∃ u : U, B = {u} := by
  rw [mem_blocks_iff_exists_toSetoid]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u, ?_⟩⟩
  · rw [hy]
    ext x
    simp
  · rw [hu]
    ext x
    simp

/-- Blocks of the indiscrete partition `⊥` are nonempty sets equal to `Set.univ`. -/
theorem mem_blocks_bot_iff {B : Set U} :
    B ∈ blocks (⊥ : (Setoid.Partitions U)ᵒᵈ) ↔ B = Set.univ ∧ B.Nonempty := by
  rw [mem_blocks_iff_exists_toSetoid]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨hBu, hBne⟩ ↦ ?_⟩
  · have huniv : B = Set.univ := by
      rw [hy]
      ext x
      simp
    exact ⟨huniv, huniv ▸ ⟨y, Set.mem_univ y⟩⟩
  · obtain ⟨y, _⟩ := hBne
    refine ⟨y, ?_⟩
    rw [hBu]
    ext x
    simp

/-- On a nonempty type `U`, the indiscrete partition `⊥` has `{Set.univ}` as its unique block set.
-/
theorem blocks_bot_of_nonempty [Nonempty U] :
    blocks (⊥ : (Setoid.Partitions U)ᵒᵈ) = {Set.univ} := by
  ext B
  simp only [mem_blocks_bot_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.univ_nonempty⟩⟩

/-- On an empty type `U`, every partition has empty block set. -/
theorem blocks_of_isEmpty [IsEmpty U] (π : (Setoid.Partitions U)ᵒᵈ) : blocks π = ∅ := by
  ext B
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hB
  obtain ⟨u, _⟩ := nonempty_of_mem_blocks hB
  exact isEmptyElim u

/-- Blocks of the join `π ⊔ σ` are precisely the nonempty intersections `B ∩ C` of blocks `B` of
`π` and `C` of `σ`. -/
theorem mem_blocks_sup_iff (π σ : (Setoid.Partitions U)ᵒᵈ) {D : Set U} :
    D ∈ blocks (π ⊔ σ) ↔ ∃ B ∈ blocks π, ∃ C ∈ blocks σ, D = B ∩ C ∧ D.Nonempty := by
  refine ⟨fun hD ↦ ?_, fun ⟨B, hB, C, hC, hDeq, hDne⟩ ↦ ?_⟩
  · obtain ⟨y, hyD⟩ := nonempty_of_mem_blocks hD
    obtain ⟨B, ⟨hB, hyB⟩, _⟩ := existsUnique_mem_blocks π y
    obtain ⟨C, ⟨hC, hyC⟩, _⟩ := existsUnique_mem_blocks σ y
    refine ⟨B, hB, C, hC, ?_, ⟨y, hyD⟩⟩
    ext x
    have hxD : x ∈ D ↔ toSetoid (π ⊔ σ) x y :=
      ⟨fun hx ↦ (toSetoid_r_iff (π ⊔ σ) x y).mpr ⟨D, hD, hx, hyD⟩, fun hxy ↦ by
        obtain ⟨D', hD', hxD', hyD'⟩ := (toSetoid_r_iff (π ⊔ σ) x y).mp hxy
        exact eq_of_mem_blocks hD' hyD' hD hyD ▸ hxD'⟩
    rw [hxD, toSetoid_sup, Setoid.inf_iff_and, Set.mem_inter_iff, toSetoid_r_iff,
      toSetoid_r_iff]
    constructor
    · rintro ⟨⟨B', hB', hxB', hyB'⟩, ⟨C', hC', hxC', hyC'⟩⟩
      exact ⟨eq_of_mem_blocks hB' hyB' hB hyB ▸ hxB',
        eq_of_mem_blocks hC' hyC' hC hyC ▸ hxC'⟩
    · rintro ⟨hxB, hxC⟩
      exact ⟨⟨B, hB, hxB, hyB⟩, ⟨C, hC, hxC, hyC⟩⟩
  · obtain ⟨y, hyD⟩ := hDne
    have hyBC : y ∈ B ∩ C := hDeq ▸ hyD
    have hD' : {x | toSetoid (π ⊔ σ) x y} ∈ blocks (π ⊔ σ) :=
      (mem_blocks_iff_exists_toSetoid _ _).mpr ⟨y, rfl⟩
    have hEq : D = {x | toSetoid (π ⊔ σ) x y} := by
      rw [hDeq]
      ext x
      have hxmem : x ∈ {x | toSetoid (π ⊔ σ) x y} ↔
          (∃ B' ∈ blocks π, x ∈ B' ∧ y ∈ B') ∧ (∃ C' ∈ blocks σ, x ∈ C' ∧ y ∈ C') := by
        change toSetoid (π ⊔ σ) x y ↔ _
        rw [toSetoid_sup, Setoid.inf_iff_and, toSetoid_r_iff, toSetoid_r_iff]
      rw [Set.mem_inter_iff, hxmem]
      constructor
      · rintro ⟨hxB, hxC⟩
        exact ⟨⟨B, hB, hxB, hyBC.1⟩, ⟨C, hC, hxC, hyBC.2⟩⟩
      · rintro ⟨⟨B', hB', hxB', hyB'⟩, ⟨C', hC', hxC', hyC'⟩⟩
        exact ⟨eq_of_mem_blocks hB' hyB' hB hyBC.1 ▸ hxB',
          eq_of_mem_blocks hC' hyC' hC hyBC.2 ▸ hxC'⟩
    rwa [hEq]

/-- The equivalence relation of the meet `π ⊓ σ` is the equivalence closure of
`toSetoid π x y ∨ toSetoid σ x y`. -/
theorem toSetoid_inf_eq_eqvGen (π σ : (Setoid.Partitions U)ᵒᵈ) :
    toSetoid (π ⊓ σ) = Relation.EqvGen.setoid fun x y ↦ toSetoid π x y ∨ toSetoid σ x y := by
  rw [toSetoid_inf, Setoid.sup_eq_eqvGen]

/-- Every block `D` of the meet `π ⊓ σ` is simultaneously a union of blocks of `π` and a union of
blocks of `σ`, and is minimal among nonempty subsets having both properties. -/
theorem mem_blocks_inf_char (π σ : (Setoid.Partitions U)ᵒᵈ) {D : Set U}
    (hD : D ∈ blocks (π ⊓ σ)) :
    (∀ x ∈ D, ∀ B ∈ blocks π, x ∈ B → B ⊆ D) ∧
      (∀ x ∈ D, ∀ C ∈ blocks σ, x ∈ C → C ⊆ D) ∧
      ∀ E : Set U, E.Nonempty → E ⊆ D →
        (∀ x ∈ E, ∀ B ∈ blocks π, x ∈ B → B ⊆ E) →
        (∀ x ∈ E, ∀ C ∈ blocks σ, x ∈ C → C ⊆ E) → E = D := by
  have hle1 : π ⊓ σ ≤ π := inf_le_left
  have hle2 : π ⊓ σ ≤ σ := inf_le_right
  have hUnionPi : ∀ x ∈ D, ∀ B ∈ blocks π, x ∈ B → B ⊆ D := by
    intro x hx B hB hxB y hyB
    have hrel : toSetoid (π ⊓ σ) x y :=
      (le_iff_toSetoid_le.mp hle1) ((toSetoid_r_iff π x y).mpr ⟨B, hB, hxB, hyB⟩)
    obtain ⟨D', hD', hxD', hyD'⟩ := (toSetoid_r_iff (π ⊓ σ) x y).mp hrel
    exact (eq_of_mem_blocks hD hx hD' hxD').symm ▸ hyD'
  have hUnionSigma : ∀ x ∈ D, ∀ C ∈ blocks σ, x ∈ C → C ⊆ D := by
    intro x hx C hC hxC y hyC
    have hrel : toSetoid (π ⊓ σ) x y :=
      (le_iff_toSetoid_le.mp hle2) ((toSetoid_r_iff σ x y).mpr ⟨C, hC, hxC, hyC⟩)
    obtain ⟨D', hD', hxD', hyD'⟩ := (toSetoid_r_iff (π ⊓ σ) x y).mp hrel
    exact (eq_of_mem_blocks hD hx hD' hxD').symm ▸ hyD'
  refine ⟨hUnionPi, hUnionSigma, fun E hEne hED hEPi hESigma ↦ ?_⟩
  apply Set.Subset.antisymm hED
  intro y hyD
  obtain ⟨x, hxE⟩ := hEne
  have hxD : x ∈ D := hED hxE
  have hrel : toSetoid (π ⊓ σ) x y := (toSetoid_r_iff (π ⊓ σ) x y).mpr ⟨D, hD, hxD, hyD⟩
  rw [toSetoid_inf_eq_eqvGen] at hrel
  change Relation.EqvGen (fun u v ↦ toSetoid π u v ∨ toSetoid σ u v) x y at hrel
  have hpres : ∀ u v, Relation.EqvGen (fun a b ↦ toSetoid π a b ∨ toSetoid σ a b) u v →
      (u ∈ E ↔ v ∈ E) := by
    intro u v huv
    induction huv with
    | rel a b hab =>
      rcases hab with hab | hab
      · obtain ⟨B, hB, haB, hbB⟩ := (toSetoid_r_iff π a b).mp hab
        exact ⟨fun haE ↦ hEPi a haE B hB haB hbB, fun hbE ↦ hEPi b hbE B hB hbB haB⟩
      · obtain ⟨C, hC, haC, hbC⟩ := (toSetoid_r_iff σ a b).mp hab
        exact ⟨fun haE ↦ hESigma a haE C hC haC hbC, fun hbE ↦ hESigma b hbE C hC hbC haC⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hpres x y hrel).mp hxE

end LatticeBasics

section RelationsAndDitsets

variable {U : Type u}

/-- A binary relation `E : Set (U × U)` is an equivalence relation when it is reflexive,
symmetric, and transitive. -/
def IsEquivRelSet (E : Set (U × U)) : Prop :=
  (∀ u : U, (u, u) ∈ E) ∧ (∀ u v : U, (u, v) ∈ E → (v, u) ∈ E) ∧
    (∀ u v w : U, (u, v) ∈ E → (v, w) ∈ E → (u, w) ∈ E)

/-- Definitional unfolding of `IsEquivRelSet`. -/
theorem isEquivRelSet_def (E : Set (U × U)) :
    IsEquivRelSet E = ((∀ u : U, (u, u) ∈ E) ∧ (∀ u v : U, (u, v) ∈ E → (v, u) ∈ E) ∧
      (∀ u v w : U, (u, v) ∈ E → (v, w) ∈ E → (u, w) ∈ E)) :=
  (rfl)

/-- Characterization of `IsEquivRelSet`. -/
@[simp, grind =]
theorem isEquivRelSet_iff {E : Set (U × U)} :
    IsEquivRelSet E ↔ (∀ u : U, (u, u) ∈ E) ∧ (∀ u v : U, (u, v) ∈ E → (v, u) ∈ E) ∧
      (∀ u v w : U, (u, v) ∈ E → (v, w) ∈ E → (u, w) ∈ E) :=
  Iff.rfl

/-- `IsEquivRelSet E` holds if and only if `fun u v ↦ (u, v) ∈ E` is an `Equivalence`. -/
theorem isEquivRelSet_iff_equivalence {E : Set (U × U)} :
    IsEquivRelSet E ↔ Equivalence (fun u v ↦ (u, v) ∈ E) :=
  ⟨fun ⟨hr, hs, ht⟩ ↦ ⟨hr, fun h ↦ hs _ _ h, fun h₁ h₂ ↦ ht _ _ _ h₁ h₂⟩,
    fun h ↦ ⟨h.refl, fun _ _ hxy ↦ h.symm hxy, fun _ _ _ h₁ h₂ ↦ h.trans h₁ h₂⟩⟩

/-- A binary relation `R : Set (U × U)` is a partition relation when it is irreflexive,
symmetric, and anti-transitive (`(u, v) ∈ R → ∀ a, (u, a) ∈ R ∨ (a, v) ∈ R`). -/
def IsPartitionRel (R : Set (U × U)) : Prop :=
  (∀ u : U, (u, u) ∉ R) ∧ (∀ u v : U, (u, v) ∈ R → (v, u) ∈ R) ∧
    (∀ u v : U, (u, v) ∈ R → ∀ a : U, (u, a) ∈ R ∨ (a, v) ∈ R)

/-- Definitional unfolding of `IsPartitionRel`. -/
theorem isPartitionRel_def (R : Set (U × U)) :
    IsPartitionRel R = ((∀ u : U, (u, u) ∉ R) ∧ (∀ u v : U, (u, v) ∈ R → (v, u) ∈ R) ∧
      (∀ u v : U, (u, v) ∈ R → ∀ a : U, (u, a) ∈ R ∨ (a, v) ∈ R)) :=
  (rfl)

/-- Characterization of `IsPartitionRel`. -/
@[simp, grind =]
theorem isPartitionRel_iff {R : Set (U × U)} :
    IsPartitionRel R ↔ (∀ u : U, (u, u) ∉ R) ∧ (∀ u v : U, (u, v) ∈ R → (v, u) ∈ R) ∧
      (∀ u v : U, (u, v) ∈ R → ∀ a : U, (u, a) ∈ R ∨ (a, v) ∈ R) :=
  Iff.rfl

/-- `Rᶜ` is an equivalence relation if and only if `R` is a partition relation. -/
theorem isEquivRelSet_compl_iff_isPartitionRel {R : Set (U × U)} :
    IsEquivRelSet Rᶜ ↔ IsPartitionRel R := by
  simp only [isEquivRelSet_iff, isPartitionRel_iff, Set.mem_compl_iff]
  constructor
  · rintro ⟨href, hsym, htr⟩
    refine ⟨href, fun u v huv ↦ by_contra fun hvu ↦ hsym v u hvu huv, fun u v huv a ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    exact htr u a v hnot.1 hnot.2 huv
  · rintro ⟨hirr, hsym, hant⟩
    refine ⟨hirr, fun u v huv hvu ↦ huv (hsym v u hvu), fun u v w huv hvw huw ↦ ?_⟩
    rcases hant u w huw v with h | h
    · exact huv h
    · exact hvw h

/-- `Eᶜ` is a partition relation if and only if `E` is an equivalence relation. -/
theorem isPartitionRel_compl_iff_isEquivRelSet {E : Set (U × U)} :
    IsPartitionRel Eᶜ ↔ IsEquivRelSet E := by
  rw [← isEquivRelSet_compl_iff_isPartitionRel, compl_compl]

/-- Constructs a `Setoid U` from an `IsEquivRelSet` relation `E`. -/
@[instance_reducible]
def setoidOfEquivRelSet {E : Set (U × U)} (hE : IsEquivRelSet E) : Setoid U where
  r x y := (x, y) ∈ E
  iseqv := ⟨hE.1, fun h ↦ hE.2.1 _ _ h, fun h₁ h₂ ↦ hE.2.2 _ _ _ h₁ h₂⟩

/-- Definitional unfolding of `setoidOfEquivRelSet`. -/
theorem setoidOfEquivRelSet_r_iff {E : Set (U × U)} (hE : IsEquivRelSet E) (x y : U) :
    setoidOfEquivRelSet hE x y ↔ (x, y) ∈ E :=
  Iff.rfl

/-- Underlying relation set `{(x, y) | r x y}` of a `Setoid U`. -/
def equivRelSetOfSetoid (r : Setoid U) : Set (U × U) :=
  {p | r p.1 p.2}

/-- Definitional unfolding of `equivRelSetOfSetoid`. -/
theorem equivRelSetOfSetoid_def (r : Setoid U) :
    equivRelSetOfSetoid r = {p | r p.1 p.2} :=
  (rfl)

/-- `equivRelSetOfSetoid r` satisfies `IsEquivRelSet`. -/
theorem isEquivRelSet_equivRelSetOfSetoid (r : Setoid U) :
    IsEquivRelSet (equivRelSetOfSetoid r) :=
  ⟨r.refl', fun _ _ h ↦ r.symm' h, fun _ _ _ h₁ h₂ ↦ r.trans' h₁ h₂⟩

/-- Ditset of a partition `π`: pairs `(u, u')` lying in distinct blocks of `π`. -/
def dit (π : (Setoid.Partitions U)ᵒᵈ) : Set (U × U) :=
  {p | ∃ B ∈ blocks π, ∃ B' ∈ blocks π, B ≠ B' ∧ p.1 ∈ B ∧ p.2 ∈ B'}

/-- Definitional unfolding of `dit`. -/
theorem dit_def (π : (Setoid.Partitions U)ᵒᵈ) :
    dit π = {p | ∃ B ∈ blocks π, ∃ B' ∈ blocks π, B ≠ B' ∧ p.1 ∈ B ∧ p.2 ∈ B'} :=
  (rfl)

/-- Indit set of a partition `π`: pairs `(u, u')` lying in the same block of `π`. -/
def indit (π : (Setoid.Partitions U)ᵒᵈ) : Set (U × U) :=
  {p | ∃ B ∈ blocks π, p.1 ∈ B ∧ p.2 ∈ B}

/-- Definitional unfolding of `indit`. -/
theorem indit_def (π : (Setoid.Partitions U)ᵒᵈ) :
    indit π = {p | ∃ B ∈ blocks π, p.1 ∈ B ∧ p.2 ∈ B} :=
  (rfl)

/-- Membership in `indit π` is equivalent to equivalence under `toSetoid π`. -/
@[simp, grind =]
theorem mem_indit_iff_toSetoid {π : (Setoid.Partitions U)ᵒᵈ} {p : U × U} :
    p ∈ indit π ↔ toSetoid π p.1 p.2 :=
  (toSetoid_r_iff π p.1 p.2).symm

/-- `indit π` equals `⋃ B ∈ blocks π, B ×ˢ B`. -/
theorem indit_eq_biUnion (π : (Setoid.Partitions U)ᵒᵈ) :
    indit π = ⋃ B ∈ blocks π, B ×ˢ B := by
  ext ⟨x, y⟩
  simp only [mem_indit_iff_toSetoid, toSetoid_r_iff, Set.mem_iUnion, Set.mem_prod]
  exact ⟨fun ⟨B, hB, hx, hy⟩ ↦ ⟨B, hB, hx, hy⟩, fun ⟨B, hB, hx, hy⟩ ↦ ⟨B, hB, hx, hy⟩⟩

/-- Membership in `dit π` is equivalent to `¬ toSetoid π p.1 p.2`. -/
@[simp, grind =]
theorem mem_dit_iff_not_toSetoid {π : (Setoid.Partitions U)ᵒᵈ} {p : U × U} :
    p ∈ dit π ↔ ¬ toSetoid π p.1 p.2 := by
  rw [← mem_indit_iff_toSetoid]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB, B', hB', hne, hx, hy⟩ ⟨C, hC, hxC, hyC⟩
    have hBC : B = C := eq_of_mem_blocks hB hx hC hxC
    have hB'C : B' = C := eq_of_mem_blocks hB' hy hC hyC
    exact hne (hBC.trans hB'C.symm)
  · intro hnot
    obtain ⟨B, ⟨hB, hx⟩, _⟩ := existsUnique_mem_blocks π p.1
    obtain ⟨B', ⟨hB', hy⟩, _⟩ := existsUnique_mem_blocks π p.2
    refine ⟨B, hB, B', hB', ?_, hx, hy⟩
    rintro rfl
    exact hnot ⟨B, hB, hx, hy⟩

/-- `dit π` is the complement of `indit π` in `U × U`. -/
theorem dit_eq_compl_indit (π : (Setoid.Partitions U)ᵒᵈ) : dit π = (indit π)ᶜ := by
  ext p
  simp

/-- `indit π` is the complement of `dit π` in `U × U`. -/
theorem indit_eq_compl_dit (π : (Setoid.Partitions U)ᵒᵈ) : indit π = (dit π)ᶜ := by
  rw [dit_eq_compl_indit, compl_compl]

/-- `indit π` is an equivalence relation on `U`. -/
theorem isEquivRelSet_indit (π : (Setoid.Partitions U)ᵒᵈ) : IsEquivRelSet (indit π) := by
  simp only [isEquivRelSet_iff, mem_indit_iff_toSetoid]
  exact ⟨(toSetoid π).refl', fun _ _ h ↦ (toSetoid π).symm' h,
    fun _ _ _ h₁ h₂ ↦ (toSetoid π).trans' h₁ h₂⟩

/-- `dit π` is a partition relation on `U`. -/
theorem isPartitionRel_dit (π : (Setoid.Partitions U)ᵒᵈ) : IsPartitionRel (dit π) := by
  rw [dit_eq_compl_indit]
  exact isPartitionRel_compl_iff_isEquivRelSet.mpr (isEquivRelSet_indit π)

/-- `dit ⊥ = ∅` (the indiscrete partition has no distinctions). -/
@[simp]
theorem dit_bot : dit (⊥ : (Setoid.Partitions U)ᵒᵈ) = ∅ := by
  ext ⟨x, y⟩
  simp

/-- `indit ⊥ = Set.univ`. -/
@[simp]
theorem indit_bot : indit (⊥ : (Setoid.Partitions U)ᵒᵈ) = Set.univ := by
  rw [indit_eq_compl_dit, dit_bot, Set.compl_empty]

/-- `dit ⊤` consists of all pairs `(x, y)` with `x ≠ y`. -/
theorem dit_top : dit (⊤ : (Setoid.Partitions U)ᵒᵈ) = {p : U × U | p.1 ≠ p.2} := by
  ext ⟨x, y⟩
  simp

/-- `indit ⊤` is the diagonal `{(x, y) | x = y}`. -/
theorem indit_top : indit (⊤ : (Setoid.Partitions U)ᵒᵈ) = {p : U × U | p.1 = p.2} := by
  ext ⟨x, y⟩
  simp

/-- Refinement `σ ≤ π` is equivalent to ditset inclusion `dit σ ⊆ dit π`. -/
theorem le_iff_dit_subset {σ π : (Setoid.Partitions U)ᵒᵈ} : σ ≤ π ↔ dit σ ⊆ dit π := by
  rw [le_iff_toSetoid_le]
  refine ⟨fun h p hp ↦ ?_, fun h x y hxy ↦ ?_⟩
  · rw [mem_dit_iff_not_toSetoid] at hp ⊢
    exact fun hpi ↦ hp (h hpi)
  · by_contra hnot
    have hp : (x, y) ∈ dit σ := mem_dit_iff_not_toSetoid.mpr hnot
    exact (mem_dit_iff_not_toSetoid.mp (h hp)) hxy

/-- `dit` is injective on partitions. -/
theorem dit_inj {σ π : (Setoid.Partitions U)ᵒᵈ} : dit σ = dit π ↔ σ = π :=
  ⟨fun h ↦ le_antisymm (le_iff_dit_subset.mpr h.subset) (le_iff_dit_subset.mpr h.symm.subset),
    fun h ↦ h ▸ rfl⟩

/-- `π = ⊥` if and only if `dit π = ∅`. -/
theorem eq_bot_iff_dit_eq_empty {π : (Setoid.Partitions U)ᵒᵈ} : π = ⊥ ↔ dit π = ∅ := by
  rw [← dit_bot, dit_inj]

/-- `π ≠ ⊥` if and only if `(dit π).Nonempty`. -/
theorem ne_bot_iff_dit_nonempty {π : (Setoid.Partitions U)ᵒᵈ} : π ≠ ⊥ ↔ (dit π).Nonempty := by
  rw [ne_eq, eq_bot_iff_dit_eq_empty, Set.nonempty_iff_ne_empty]

/-- Constructs a partition from a partition relation `R : Set (U × U)`. -/
def ofPartitionRel (R : Set (U × U)) (hR : IsPartitionRel R) : (Setoid.Partitions U)ᵒᵈ :=
  ofSetoid (setoidOfEquivRelSet (isEquivRelSet_compl_iff_isPartitionRel.mpr hR))

/-- Definitional unfolding of `ofPartitionRel`. -/
theorem ofPartitionRel_def (R : Set (U × U)) (hR : IsPartitionRel R) :
    ofPartitionRel R hR =
      ofSetoid (setoidOfEquivRelSet (isEquivRelSet_compl_iff_isPartitionRel.mpr hR)) :=
  (rfl)

/-- The ditset of `ofPartitionRel R hR` is `R`. -/
@[simp]
theorem dit_ofPartitionRel (R : Set (U × U)) (hR : IsPartitionRel R) :
    dit (ofPartitionRel R hR) = R := by
  ext ⟨x, y⟩
  rw [ofPartitionRel_def, mem_dit_iff_not_toSetoid, toSetoid_ofSetoid,
    setoidOfEquivRelSet_r_iff, Set.mem_compl_iff, not_not]

/-- Reconstructing a partition from `dit π` recovers `π`. -/
@[simp]
theorem ofPartitionRel_dit (π : (Setoid.Partitions U)ᵒᵈ) :
    ofPartitionRel (dit π) (isPartitionRel_dit π) = π :=
  dit_inj.mp (dit_ofPartitionRel (dit π) (isPartitionRel_dit π))

/-- Order isomorphism between the lattice of partitions `(Setoid.Partitions U)ᵒᵈ` and the poset of
partition relations ordered by inclusion. -/
def partitionRelOrderIso (U : Type u) :
    (Setoid.Partitions U)ᵒᵈ ≃o {R : Set (U × U) // IsPartitionRel R} where
  toFun π := ⟨dit π, isPartitionRel_dit π⟩
  invFun R := ofPartitionRel R.1 R.2
  left_inv π := ofPartitionRel_dit π
  right_inv R := Subtype.ext (dit_ofPartitionRel R.1 R.2)
  map_rel_iff' := le_iff_dit_subset.symm

/-- Definitional unfolding of `partitionRelOrderIso`. -/
theorem partitionRelOrderIso_apply (π : (Setoid.Partitions U)ᵒᵈ) :
    (partitionRelOrderIso U π).1 = dit π :=
  (rfl)

/-- Inverse evaluation of `partitionRelOrderIso`. -/
theorem partitionRelOrderIso_symm_apply (R : {R : Set (U × U) // IsPartitionRel R}) :
    (partitionRelOrderIso U).symm R = ofPartitionRel R.1 R.2 :=
  (rfl)

end RelationsAndDitsets

section BlockwiseImplication

variable {U : Type u}

/-- Block set defining the partition implication `σ ⇒ π`: every block `B ∈ blocks π` contained in
some block `C ∈ blocks σ` is discretized into singletons `{u}` (`u ∈ B`), while blocks of `π`
not contained in any block of `σ` remain intact. -/
def impBlocks (σ π : (Setoid.Partitions U)ᵒᵈ) : Set (Set U) :=
  {D : Set U |
    (∃ B ∈ blocks π, (∃ C ∈ blocks σ, B ⊆ C) ∧ ∃ u ∈ B, D = {u}) ∨
      (D ∈ blocks π ∧ ¬ ∃ C ∈ blocks σ, D ⊆ C)}

/-- Definitional unfolding of `impBlocks`. -/
theorem impBlocks_def (σ π : (Setoid.Partitions U)ᵒᵈ) :
    impBlocks σ π =
      {D : Set U |
        (∃ B ∈ blocks π, (∃ C ∈ blocks σ, B ⊆ C) ∧ ∃ u ∈ B, D = {u}) ∨
          (D ∈ blocks π ∧ ¬ ∃ C ∈ blocks σ, D ⊆ C)} :=
  (rfl)

/-- `impBlocks σ π` is a valid partition of `U`. -/
theorem isPartition_impBlocks (σ π : (Setoid.Partitions U)ᵒᵈ) :
    Setoid.IsPartition (impBlocks σ π) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro (⟨B, -, -, u, -, hu⟩ | ⟨hB, -⟩)
    · exact Set.singleton_ne_empty u hu.symm
    · exact empty_notMem_blocks π hB
  · obtain ⟨B, ⟨hB, hxB⟩, hBuniq⟩ := existsUnique_mem_blocks π x
    by_cases hsub : ∃ C ∈ blocks σ, B ⊆ C
    · refine ⟨{x}, ⟨Or.inl ⟨B, hB, hsub, x, hxB, rfl⟩, Set.mem_singleton x⟩, ?_⟩
      rintro D ⟨hD, hxD⟩
      rcases hD with ⟨B', hB', hsub', u, huB', rfl⟩ | ⟨hD', hnsub'⟩
      · exact congrArg singleton (Set.mem_singleton_iff.mp hxD).symm
      · exfalso
        have hEq : D = B := hBuniq D ⟨hD', hxD⟩
        exact hnsub' (hEq ▸ hsub)
    · refine ⟨B, ⟨Or.inr ⟨hB, hsub⟩, hxB⟩, ?_⟩
      rintro D ⟨hD, hxD⟩
      rcases hD with ⟨B', hB', hsub', u, huB', rfl⟩ | ⟨hD', _⟩
      · exfalso
        have hu : u = x := (Set.mem_singleton_iff.mp hxD).symm
        have hEq : B' = B := hBuniq B' ⟨hB', hu ▸ huB'⟩
        exact hsub (hEq ▸ hsub')
      · exact hBuniq D ⟨hD', hxD⟩

/-- Partition implication `σ ⇒ π` defined by the set-of-blocks construction. -/
def partImp (σ π : (Setoid.Partitions U)ᵒᵈ) : (Setoid.Partitions U)ᵒᵈ :=
  ofPartition (isPartition_impBlocks σ π)

/-- Definitional unfolding of `partImp`. -/
theorem partImp_def (σ π : (Setoid.Partitions U)ᵒᵈ) :
    partImp σ π = ofPartition (isPartition_impBlocks σ π) :=
  (rfl)

/-- Membership characterization for blocks of `partImp σ π`. -/
theorem mem_blocks_partImp_iff (σ π : (Setoid.Partitions U)ᵒᵈ) {D : Set U} :
    D ∈ blocks (partImp σ π) ↔
      (∃ B ∈ blocks π, (∃ C ∈ blocks σ, B ⊆ C) ∧ ∃ u ∈ B, D = {u}) ∨
        (D ∈ blocks π ∧ ¬ ∃ C ∈ blocks σ, D ⊆ C) :=
  Iff.rfl

/-- A block `B ∈ blocks π` is contained in some block of `σ` iff every pair in `B` is equated
by `toSetoid σ`. -/
theorem exists_mem_blocks_subset_iff {σ π : (Setoid.Partitions U)ᵒᵈ} {B : Set U}
    (hB : B ∈ blocks π) :
    (∃ C ∈ blocks σ, B ⊆ C) ↔ ∀ x ∈ B, ∀ y ∈ B, toSetoid σ x y := by
  refine ⟨fun ⟨C, hC, hBC⟩ x hx y hy ↦ (toSetoid_r_iff σ x y).mpr ⟨C, hC, hBC hx, hBC hy⟩,
    fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := nonempty_of_mem_blocks hB
  obtain ⟨C, ⟨hC, hxC⟩, _⟩ := existsUnique_mem_blocks σ x
  refine ⟨C, hC, fun y hy ↦ ?_⟩
  obtain ⟨C', hC', hxC', hyC'⟩ := (toSetoid_r_iff σ x y).mp (h x hx y hy)
  exact eq_of_mem_blocks hC hxC hC' hxC' ▸ hyC'

/-- Characterization of the equivalence relation induced by `partImp σ π`:
`u` and `v` are equated iff `u = v` or they lie in a common `π`-block containing an element
distinguished from `u` by `σ`. -/
theorem toSetoid_partImp_iff (σ π : (Setoid.Partitions U)ᵒᵈ) (u v : U) :
    toSetoid (partImp σ π) u v ↔
      u = v ∨ (toSetoid π u v ∧ ∃ x : U, toSetoid π u x ∧ ¬ toSetoid σ u x) := by
  rw [toSetoid_r_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨D, hD, huD, hvD⟩
    rcases (mem_blocks_partImp_iff σ π).mp hD with
      ⟨B, hB, -, w, -, rfl⟩ | ⟨hDπ, hnsub⟩
    · exact Or.inl ((Set.mem_singleton_iff.mp huD).trans (Set.mem_singleton_iff.mp hvD).symm)
    · refine Or.inr ⟨(toSetoid_r_iff π u v).mpr ⟨D, hDπ, huD, hvD⟩, ?_⟩
      have hnot := (exists_mem_blocks_subset_iff hDπ).not.mp hnsub
      push Not at hnot
      obtain ⟨x, hxD, y, hyD, hne⟩ := hnot
      by_cases hux : toSetoid σ u x
      · refine ⟨y, (toSetoid_r_iff π u y).mpr ⟨D, hDπ, huD, hyD⟩, fun huy ↦ ?_⟩
        exact hne ((toSetoid σ).trans' ((toSetoid σ).symm' hux) huy)
      · exact ⟨x, (toSetoid_r_iff π u x).mpr ⟨D, hDπ, huD, hxD⟩, hux⟩
  · rintro (rfl | ⟨huvπ, x, huxπ, huxσ⟩)
    · exact (toSetoid_r_iff (partImp σ π) u u).mp ((toSetoid (partImp σ π)).refl' u)
    · obtain ⟨B, hB, huB, hvB⟩ := (toSetoid_r_iff π u v).mp huvπ
      obtain ⟨B', hB', huB', hxB'⟩ := (toSetoid_r_iff π u x).mp huxπ
      have hEq : B' = B := eq_of_mem_blocks hB' huB' hB huB
      have hxB : x ∈ B := hEq ▸ hxB'
      have hnsub : ¬ ∃ C ∈ blocks σ, B ⊆ C := by
        intro hsub
        exact huxσ ((exists_mem_blocks_subset_iff hB).mp hsub u huB x hxB)
      exact ⟨B, (mem_blocks_partImp_iff σ π).mpr (Or.inr ⟨hB, hnsub⟩), huB, hvB⟩

/-- Every partition `π` is refined by `partImp σ π`. -/
theorem le_partImp (σ π : (Setoid.Partitions U)ᵒᵈ) : π ≤ partImp σ π := by
  rw [le_iff_toSetoid_le]
  intro u v huv
  rcases (toSetoid_partImp_iff σ π u v).mp huv with rfl | ⟨hpi, -⟩
  · exact (toSetoid π).refl' u
  · exact hpi

/-- `partImp σ π = ⊤` if and only if `σ ≤ π` (i.e., `π` refines `σ`). -/
theorem partImp_eq_top_iff {σ π : (Setoid.Partitions U)ᵒᵈ} :
    partImp σ π = ⊤ ↔ σ ≤ π := by
  rw [← toSetoid_inj, toSetoid_top, Setoid.eq_iff_rel_eq, le_iff_blocks_subset]
  refine ⟨fun h B hB ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnsub
    have hmem : B ∈ blocks (partImp σ π) :=
      (mem_blocks_partImp_iff σ π).mpr (Or.inr ⟨hB, hnsub⟩)
    obtain ⟨u, huB⟩ := nonempty_of_mem_blocks hB
    have hnot : ¬ ∀ x ∈ B, ∀ y ∈ B, toSetoid σ x y :=
      fun hall ↦ hnsub ((exists_mem_blocks_subset_iff hB).mpr hall)
    push Not at hnot
    obtain ⟨x, hxB, y, hyB, hne⟩ := hnot
    have hrel : toSetoid (partImp σ π) x y :=
      (toSetoid_r_iff (partImp σ π) x y).mpr ⟨B, hmem, hxB, hyB⟩
    have hbot : (⊥ : Setoid U) x y := by
      change ⇑(toSetoid (partImp σ π)) x y at hrel
      rw [h] at hrel
      exact hrel
    exact hne (hbot ▸ (toSetoid σ).refl' x)
  · ext u v
    rw [Setoid.bot_def, toSetoid_partImp_iff]
    constructor
    · rintro (rfl | ⟨huvπ, x, huxπ, huxσ⟩)
      · rfl
      · exfalso
        obtain ⟨B, hB, huB, hxB⟩ := (toSetoid_r_iff π u x).mp huxπ
        obtain ⟨C, hC, hBC⟩ := h B hB
        exact huxσ ((toSetoid_r_iff σ u x).mpr ⟨C, hC, hBC huB, hBC hxB⟩)
    · rintro rfl
      exact Or.inl rfl

/-- `partImp π π = ⊤`. -/
@[simp]
theorem partImp_self (π : (Setoid.Partitions U)ᵒᵈ) : partImp π π = ⊤ :=
  partImp_eq_top_iff.mpr le_rfl

/-- `partImp σ ⊤ = ⊤`. -/
@[simp]
theorem partImp_top (σ : (Setoid.Partitions U)ᵒᵈ) : partImp σ ⊤ = ⊤ :=
  partImp_eq_top_iff.mpr le_top

/-- `partImp ⊥ π = ⊤`. -/
@[simp]
theorem bot_partImp (π : (Setoid.Partitions U)ᵒᵈ) : partImp ⊥ π = ⊤ :=
  partImp_eq_top_iff.mpr bot_le

/-- `partImp ⊤ π = π`. -/
@[simp]
theorem top_partImp (π : (Setoid.Partitions U)ᵒᵈ) : partImp ⊤ π = π := by
  apply toSetoid_injective
  ext u v
  rw [toSetoid_partImp_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨huv, -⟩)
    · exact (toSetoid π).refl' u
    · exact huv
  · intro huv
    by_cases heq : u = v
    · exact Or.inl heq
    · refine Or.inr ⟨huv, v, huv, ?_⟩
      rw [toSetoid_top]
      exact heq

/-- Absolute negation in partition logic: `¬ σ := σ ⇒ 0` (`partImp σ ⊥`). -/
def absNeg (σ : (Setoid.Partitions U)ᵒᵈ) : (Setoid.Partitions U)ᵒᵈ :=
  partImp σ ⊥

/-- Definitional unfolding of `absNeg`. -/
theorem absNeg_def (σ : (Setoid.Partitions U)ᵒᵈ) : absNeg σ = partImp σ ⊥ :=
  (rfl)

/-- Relative `π`-negation in partition logic: `¬_π σ := σ ⇒ π` (`partImp σ π`). -/
def relNeg (π σ : (Setoid.Partitions U)ᵒᵈ) : (Setoid.Partitions U)ᵒᵈ :=
  partImp σ π

/-- Definitional unfolding of `relNeg`. -/
theorem relNeg_def (π σ : (Setoid.Partitions U)ᵒᵈ) : relNeg π σ = partImp σ π :=
  (rfl)

end BlockwiseImplication

end Papers.arxiv_2007_05192
