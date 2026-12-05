module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Negation and Implication
   in Partition Logic", arXiv:2007.05192 (v1), https://arxiv.org/abs/2007.05192. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2007_05192.CommonDits
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# The Boolean Core of Relative Negations in Partition Logic

Formalization under standard Lean axioms of the blockwise indicator API for relative `π`-negation
`relNeg π σ = partImp σ π`, the Boolean algebra `BooleanCore π` of `π`-regular partitions in the
upper segment `[π, ⊤]`, the two-element Boolean algebra `BooleanCore ⊥ ≃o Bool` of absolute
negations on nontrivial universes, and the Boolean-algebra / order isomorphisms
`Set (nonSingletonBlocks π) ≃o BooleanCore π` (`℘(π_ns) ≅ B_π`) and
`Set (blocks π) ≃o BooleanCore π × (singletonBlocks π → Bool)` (`℘(π) ≅ B_π × ∏_{{u} ∈ π} 2`).

## Main declarations

- `IsDiscretizedIn`, `relNeg_discretizes_iff`, `le_relNeg`, `relNeg_top`, `relNeg_self`,
  `relNeg_bot`, `relNeg_relNeg_block_iff`, `relNeg_relNeg_relNeg`,
  `relNeg_sup_relNeg_discretizes_iff`, `relNeg_sup_relNeg_eq`,
  `relNeg_inf_relNeg_discretizes_iff`, `relNeg_inf_relNeg_eq`: blockwise indicator characterization
  of relative `π`-negation, double/triple `π`-negation, and join/meet of `π`-negations.
- `IsPiRegular`, `BooleanCore`, `BooleanCore.instBooleanAlgebra`, `range_absNeg`,
  `isPiRegular_bot_iff`, `booleanCoreBotOrderIsoBool`: `π`-regular partitions, the Boolean algebra
  `BooleanCore π`, and the two-element Boolean algebra `BooleanCore ⊥ ≃o Bool` for absolute
  negation.
- `nonSingletonBlocks`, `singletonBlocks`, `mem_singletonBlocks_iff_exists_singleton`,
  `discretizeSubset`, `nonSingletonBlocksOrderIso`, `powersetBlocksEquivProd`,
  `powersetBlocksOrderIsoProd`: powerset isomorphism `℘(π_ns) ≅ B_π` and product decomposition
  `℘(π) ≅ B_π × ∏_{{u} ∈ π} 2`.

## Source correspondence

- `Negation-implicationInPartitionLogic2.tex` (`arXiv:2007.05192v1`):
  - Section 5 (lines 484–547): absolute-negation Boolean algebra, indicator-function behavior of
    `π`-negation, triple `π`-negation, join and meet of `π`-negations, the Boolean core `B_π` of
    `[π, 1]`, `℘(π_ns) ≅ B_π`, and `℘(π) ≅ B_π × ∏_{{u} ∈ π} 2`.
-/

public section

namespace Papers.arxiv_2007_05192

universe u

section BlockwiseIndicator

variable {U : Type u}

/-- A subset `B : Set U` is discretized in `τ` when `{u} ∈ blocks τ` for every `u ∈ B`. -/
def IsDiscretizedIn (τ : (Setoid.Partitions U)ᵒᵈ) (B : Set U) : Prop :=
  ∀ u ∈ B, {u} ∈ blocks τ

/-- Definitional unfolding of `IsDiscretizedIn`. -/
theorem isDiscretizedIn_def (τ : (Setoid.Partitions U)ᵒᵈ) (B : Set U) :
    IsDiscretizedIn τ B = (∀ u ∈ B, {u} ∈ blocks τ) := (rfl)

/-- Characterization of `IsDiscretizedIn`. -/
@[grind =]
theorem isDiscretizedIn_iff {τ : (Setoid.Partitions U)ᵒᵈ} {B : Set U} :
    IsDiscretizedIn τ B ↔ ∀ u ∈ B, {u} ∈ blocks τ := Iff.rfl

/-- Every set is discretized in the discrete partition `⊤`. -/
@[simp]
theorem isDiscretizedIn_top (B : Set U) : IsDiscretizedIn (⊤ : (Setoid.Partitions U)ᵒᵈ) B :=
  fun u _ ↦ mem_blocks_top_iff.mpr ⟨u, rfl⟩

/-- Any subsingleton block of `τ` is discretized in `τ`. -/
theorem isDiscretizedIn_of_mem_blocks_subsingleton {τ : (Setoid.Partitions U)ᵒᵈ} {B : Set U}
    (hB : B ∈ blocks τ) (hsub : B.Subsingleton) : IsDiscretizedIn τ B := by
  intro u hu; rwa [← hsub.eq_singleton_of_mem hu]

/-- If a block `B ∈ blocks τ` is discretized in `τ`, then `B` is a subsingleton. -/
theorem subsingleton_of_mem_blocks_isDiscretizedIn {τ : (Setoid.Partitions U)ᵒᵈ} {B : Set U}
    (hB : B ∈ blocks τ) (hdisc : IsDiscretizedIn τ B) : B.Subsingleton := by
  intro u hu v hv
  have hEq : B = {u} := eq_of_mem_blocks hB hu (hdisc u hu) (Set.mem_singleton u)
  exact (Set.mem_singleton_iff.mp (hEq ▸ hv)).symm

/-- When `π ≤ τ` and `B ∈ blocks π`, `B` is discretized in `τ` iff `toSetoid τ` separates all
distinct elements of `B`. -/
theorem isDiscretizedIn_iff_toSetoid_of_le {π τ : (Setoid.Partitions U)ᵒᵈ} (hle : π ≤ τ)
    {B : Set U} (hB : B ∈ blocks π) :
    IsDiscretizedIn τ B ↔ ∀ u ∈ B, ∀ v ∈ B, toSetoid τ u v → u = v := by
  refine ⟨fun hdisc u hu v hv huv ↦ ?_, fun hsep u hu ↦ ?_⟩
  · obtain ⟨C, hC, huC, hvC⟩ := (toSetoid_r_iff τ u v).mp huv
    have hEq : C = {u} := eq_of_mem_blocks hC huC (hdisc u hu) (Set.mem_singleton u)
    exact (Set.mem_singleton_iff.mp (hEq ▸ hvC)).symm
  · obtain ⟨C, ⟨hC, huC⟩, _⟩ := existsUnique_mem_blocks τ u
    obtain ⟨B', hB', hCB'⟩ := le_iff_blocks_subset.mp hle C hC
    have hBB' : B = B' := eq_of_mem_blocks hB hu hB' (hCB' huC)
    have hEq : C = {u} := by
      ext v; simp only [Set.mem_singleton_iff]
      refine ⟨fun hvC ↦ ?_, fun hv ↦ hv ▸ huC⟩
      exact (hsep u hu v (hBB' ▸ hCB' hvC) ((toSetoid_r_iff τ u v).mpr ⟨C, hC, huC, hvC⟩)).symm
    rwa [← hEq]

/-- If `τ₁ ≤ τ₂` and `B` is discretized in `τ₁`, then `B` is discretized in `τ₂`. -/
theorem isDiscretizedIn_mono {τ₁ τ₂ : (Setoid.Partitions U)ᵒᵈ} (hle : τ₁ ≤ τ₂) {B : Set U}
    (hdisc : IsDiscretizedIn τ₁ B) : IsDiscretizedIn τ₂ B := by
  intro u hu
  obtain ⟨D, ⟨hD, huD⟩, _⟩ := existsUnique_mem_blocks τ₂ u
  obtain ⟨C, hC, hDC⟩ := le_iff_blocks_subset.mp hle D hD
  have hCu : C = {u} := eq_of_mem_blocks hC (hDC huD) (hdisc u hu) (Set.mem_singleton u)
  have hEq : D = {u} := Set.Subset.antisymm (hCu ▸ hDC) (Set.singleton_subset_iff.mpr huD)
  rwa [← hEq]

/-- Block membership characterization for `relNeg π σ`. -/
theorem mem_blocks_relNeg_iff (π σ : (Setoid.Partitions U)ᵒᵈ) {D : Set U} :
    D ∈ blocks (relNeg π σ) ↔
      (∃ B ∈ blocks π, (∃ C ∈ blocks σ, B ⊆ C) ∧ ∃ u ∈ B, D = {u}) ∨
        (D ∈ blocks π ∧ ¬ ∃ C ∈ blocks σ, D ⊆ C) :=
  relNeg_def π σ ▸ mem_blocks_partImp_iff σ π

/-- Indicator characterization of `relNeg π σ`: a block `B ∈ blocks π` is discretized in
`relNeg π σ` if and only if `B` is contained in some block of `σ`. -/
theorem relNeg_discretizes_iff (π σ : (Setoid.Partitions U)ᵒᵈ) {B : Set U} (hB : B ∈ blocks π) :
    IsDiscretizedIn (relNeg π σ) B ↔ ∃ C ∈ blocks σ, B ⊆ C := by
  refine ⟨fun hdisc ↦ ?_, fun hsub u hu ↦ (mem_blocks_relNeg_iff π σ).mpr
    (Or.inl ⟨B, hB, hsub, u, hu, rfl⟩)⟩
  obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hB
  rcases (mem_blocks_relNeg_iff π σ).mp (hdisc u hu) with
    ⟨B', hB', hsub, w, hw, heq⟩ | ⟨huπ, _⟩
  · have hwu : u = w := Set.mem_singleton_iff.mp (heq ▸ Set.mem_singleton u)
    exact (eq_of_mem_blocks hB hu hB' (hwu ▸ hw)) ▸ hsub
  · have hBu : B = {u} := eq_of_mem_blocks hB hu huπ (Set.mem_singleton u)
    obtain ⟨C, ⟨hC, huC⟩, _⟩ := existsUnique_mem_blocks σ u
    exact ⟨C, hC, hBu ▸ Set.singleton_subset_iff.mpr huC⟩

/-- Every relative `π`-negation `relNeg π σ` refines `π`. -/
theorem le_relNeg (π σ : (Setoid.Partitions U)ᵒᵈ) : π ≤ relNeg π σ :=
  relNeg_def π σ ▸ le_partImp σ π

/-- `relNeg π ⊤ = π`. -/
@[simp]
theorem relNeg_top (π : (Setoid.Partitions U)ᵒᵈ) : relNeg π ⊤ = π :=
  relNeg_def π ⊤ ▸ top_partImp π

/-- `relNeg π π = ⊤`. -/
@[simp]
theorem relNeg_self (π : (Setoid.Partitions U)ᵒᵈ) : relNeg π π = ⊤ :=
  relNeg_def π π ▸ partImp_self π

/-- `relNeg π ⊥ = ⊤`. -/
@[simp]
theorem relNeg_bot (π : (Setoid.Partitions U)ᵒᵈ) : relNeg π ⊥ = ⊤ :=
  relNeg_def π ⊥ ▸ bot_partImp π

/-- `relNeg π σ = ⊤` if and only if `σ ≤ π`. -/
theorem relNeg_eq_top_iff {π σ : (Setoid.Partitions U)ᵒᵈ} : relNeg π σ = ⊤ ↔ σ ≤ π :=
  relNeg_def π σ ▸ partImp_eq_top_iff

/-- Double `π`-negation indicator law: for `B ∈ blocks π`, `B` is discretized in
`relNeg π (relNeg π σ)` iff `B` is a subsingleton or `B` is not contained in any block of `σ`. -/
theorem relNeg_relNeg_block_iff (π σ : (Setoid.Partitions U)ᵒᵈ) {B : Set U} (hB : B ∈ blocks π) :
    IsDiscretizedIn (relNeg π (relNeg π σ)) B ↔ B.Subsingleton ∨ ¬ ∃ C ∈ blocks σ, B ⊆ C := by
  rw [relNeg_discretizes_iff π (relNeg π σ) hB]
  refine ⟨fun ⟨D, hD, hBD⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (mem_blocks_relNeg_iff π σ).mp hD with ⟨_, _, _, u, _, rfl⟩ | ⟨hDπ, hnsub⟩
    · exact Or.inl (Set.subsingleton_singleton.anti hBD)
    · obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hB
      exact Or.inr ((eq_of_mem_blocks hB hu hDπ (hBD hu)) ▸ hnsub)
  · rcases h with hsub | hnsub
    · obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hB
      obtain ⟨D, ⟨hD, huD⟩, _⟩ := existsUnique_mem_blocks (relNeg π σ) u
      refine ⟨D, hD, ?_⟩
      rw [hsub.eq_singleton_of_mem hu]
      exact Set.singleton_subset_iff.mpr huD
    · exact ⟨B, (mem_blocks_relNeg_iff π σ).mpr (Or.inr ⟨hB, hnsub⟩), Set.Subset.rfl⟩

/-- A partition `τ` is blockwise-discrete relative to `π` when `π ≤ τ` and every
block `B ∈ blocks π` is either completely discretized in `τ` or remains an intact
block of `τ`. -/
def IsBlockwiseDiscreteRel (π τ : (Setoid.Partitions U)ᵒᵈ) : Prop :=
  π ≤ τ ∧ ∀ B ∈ blocks π, IsDiscretizedIn τ B ∨ B ∈ blocks τ

/-- Definitional unfolding of `IsBlockwiseDiscreteRel`. -/
theorem isBlockwiseDiscreteRel_def (π τ : (Setoid.Partitions U)ᵒᵈ) :
    IsBlockwiseDiscreteRel π τ =
      (π ≤ τ ∧ ∀ B ∈ blocks π, IsDiscretizedIn τ B ∨ B ∈ blocks τ) := (rfl)

/-- Every relative `π`-negation `relNeg π σ` is blockwise-discrete relative to `π`. -/
theorem isBlockwiseDiscreteRel_relNeg (π σ : (Setoid.Partitions U)ᵒᵈ) :
    IsBlockwiseDiscreteRel π (relNeg π σ) := by
  refine ⟨le_relNeg π σ, fun B hB ↦ ?_⟩
  by_cases hsub : ∃ C ∈ blocks σ, B ⊆ C
  · exact Or.inl ((relNeg_discretizes_iff π σ hB).mpr hsub)
  · exact Or.inr ((mem_blocks_relNeg_iff π σ).mpr (Or.inr ⟨hB, hsub⟩))

/-- Two partitions that are blockwise-discrete relative to `π` are equal whenever they discretize
the same blocks of `π`. -/
theorem eq_of_isBlockwiseDiscreteRel {π τ₁ τ₂ : (Setoid.Partitions U)ᵒᵈ}
    (h₁ : IsBlockwiseDiscreteRel π τ₁) (h₂ : IsBlockwiseDiscreteRel π τ₂)
    (hiff : ∀ B ∈ blocks π, IsDiscretizedIn τ₁ B ↔ IsDiscretizedIn τ₂ B) : τ₁ = τ₂ := by
  suffices hsub : ∀ {α₁ α₂ : (Setoid.Partitions U)ᵒᵈ},
      IsBlockwiseDiscreteRel π α₁ → IsBlockwiseDiscreteRel π α₂ →
      (∀ B ∈ blocks π, IsDiscretizedIn α₁ B ↔ IsDiscretizedIn α₂ B) →
      blocks α₁ ⊆ blocks α₂ by
    exact partition_ext (Set.Subset.antisymm (hsub h₁ h₂ hiff)
      (hsub h₂ h₁ fun B hB ↦ (hiff B hB).symm))
  intro α₁ α₂ ha₁ ha₂ haiff D hD
  obtain ⟨x, hxD⟩ := nonempty_of_mem_blocks hD
  obtain ⟨B, ⟨hB, hxB⟩, _⟩ := existsUnique_mem_blocks π x
  obtain ⟨B', hB', hDB'⟩ := le_iff_blocks_subset.mp ha₁.1 D hD
  have hBB' : B = B' := eq_of_mem_blocks hB hxB hB' (hDB' hxD)
  rcases ha₁.2 B hB with hdisc₁ | hB₁
  · rw [eq_of_mem_blocks hD hxD (hdisc₁ x hxB) (Set.mem_singleton x)]
    exact ((haiff B hB).mp hdisc₁) x hxB
  · rw [eq_of_mem_blocks hD hxD hB₁ hxB]
    rcases ha₂.2 B hB with hdisc₂ | hB₂
    · have hdisc₁ : IsDiscretizedIn α₁ B := (haiff B hB).mpr hdisc₂
      rw [eq_of_mem_blocks hB₁ hxB (hdisc₁ x hxB) (Set.mem_singleton x)]
      exact hdisc₂ x hxB
    · exact hB₂

/-- For any partition `τ` that is blockwise-discrete relative to `π`, double `π`-negation
discretizes the exact same `π`-blocks as `τ`. -/
theorem isDiscretizedIn_relNeg_relNeg_iff_of_isBlockwiseDiscreteRel
    {π τ : (Setoid.Partitions U)ᵒᵈ} (h : IsBlockwiseDiscreteRel π τ) {B : Set U}
    (hB : B ∈ blocks π) :
    IsDiscretizedIn (relNeg π (relNeg π τ)) B ↔ IsDiscretizedIn τ B := by
  rw [relNeg_relNeg_block_iff π τ hB]
  refine ⟨fun h' ↦ h'.elim (fun hsub ↦ ?_) (fun hnsub ↦ ?_), fun hdisc ↦ ?_⟩
  · rcases h.2 B hB with hd | hBτ
    · exact hd
    · exact isDiscretizedIn_of_mem_blocks_subsingleton hBτ hsub
  · exact (h.2 B hB).resolve_right fun hBτ ↦ hnsub ⟨B, hBτ, Set.Subset.rfl⟩
  · by_cases hsub : B.Subsingleton
    · exact Or.inl hsub
    · refine Or.inr fun ⟨C, hC, hBC⟩ ↦ hsub ?_
      obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hB
      have hCu : C = {u} := eq_of_mem_blocks hC (hBC hu) (hdisc u hu) (Set.mem_singleton u)
      exact Set.subsingleton_singleton.anti (hCu ▸ hBC)

/-- Triple `π`-negation equals single `π`-negation:
`relNeg π (relNeg π (relNeg π σ)) = relNeg π σ`. -/
@[simp]
theorem relNeg_relNeg_relNeg (π σ : (Setoid.Partitions U)ᵒᵈ) :
    relNeg π (relNeg π (relNeg π σ)) = relNeg π σ := by
  have hb := isBlockwiseDiscreteRel_relNeg π σ
  exact eq_of_isBlockwiseDiscreteRel (isBlockwiseDiscreteRel_relNeg π _) hb
    fun _ hB ↦ isDiscretizedIn_relNeg_relNeg_iff_of_isBlockwiseDiscreteRel hb hB

/-- If `τ₁` and `τ₂` are blockwise-discrete relative to `π`, so is their join `τ₁ ⊔ τ₂`, and a
block of `π` is discretized in `τ₁ ⊔ τ₂` iff it is discretized in `τ₁` or in `τ₂`. -/
theorem isBlockwiseDiscreteRel_sup {π τ₁ τ₂ : (Setoid.Partitions U)ᵒᵈ}
    (h₁ : IsBlockwiseDiscreteRel π τ₁) (h₂ : IsBlockwiseDiscreteRel π τ₂) :
    IsBlockwiseDiscreteRel π (τ₁ ⊔ τ₂) ∧
      ∀ B ∈ blocks π,
        IsDiscretizedIn (τ₁ ⊔ τ₂) B ↔ IsDiscretizedIn τ₁ B ∨ IsDiscretizedIn τ₂ B := by
  have hiff : ∀ B ∈ blocks π,
      IsDiscretizedIn (τ₁ ⊔ τ₂) B ↔ IsDiscretizedIn τ₁ B ∨ IsDiscretizedIn τ₂ B := by
    intro B hB
    refine ⟨fun hdisc ↦ ?_, fun h ↦ h.elim (isDiscretizedIn_mono le_sup_left)
      (isDiscretizedIn_mono le_sup_right)⟩
    by_cases hd₁ : IsDiscretizedIn τ₁ B
    · exact Or.inl hd₁
    · by_cases hd₂ : IsDiscretizedIn τ₂ B
      · exact Or.inr hd₂
      · exfalso
        have hB₁ : B ∈ blocks τ₁ := (h₁.2 B hB).resolve_left hd₁
        have hBsup : B ∈ blocks (τ₁ ⊔ τ₂) := (mem_blocks_sup_iff τ₁ τ₂).mpr
          ⟨B, hB₁, B, (h₂.2 B hB).resolve_left hd₂, (Set.inter_self B).symm,
            nonempty_of_mem_blocks hB⟩
        exact hd₁ (isDiscretizedIn_of_mem_blocks_subsingleton hB₁
          (subsingleton_of_mem_blocks_isDiscretizedIn hBsup hdisc))
  refine ⟨⟨h₁.1.trans le_sup_left, fun B hB ↦ ?_⟩, hiff⟩
  by_cases hd : IsDiscretizedIn (τ₁ ⊔ τ₂) B
  · exact Or.inl hd
  · have hnot : ¬ (IsDiscretizedIn τ₁ B ∨ IsDiscretizedIn τ₂ B) :=
      fun h ↦ hd ((hiff B hB).mpr h)
    push Not at hnot
    exact Or.inr ((mem_blocks_sup_iff τ₁ τ₂).mpr ⟨B, (h₁.2 B hB).resolve_left hnot.1, B,
      (h₂.2 B hB).resolve_left hnot.2, (Set.inter_self B).symm, nonempty_of_mem_blocks hB⟩)

/-- Indicator characterization of `relNeg π σ ⊔ relNeg π τ`. -/
theorem relNeg_sup_relNeg_discretizes_iff (π σ τ : (Setoid.Partitions U)ᵒᵈ) {B : Set U}
    (hB : B ∈ blocks π) :
    IsDiscretizedIn (relNeg π σ ⊔ relNeg π τ) B ↔
      (∃ C ∈ blocks σ, B ⊆ C) ∨ (∃ D ∈ blocks τ, B ⊆ D) := by
  rw [(isBlockwiseDiscreteRel_sup (isBlockwiseDiscreteRel_relNeg π σ)
    (isBlockwiseDiscreteRel_relNeg π τ)).2 B hB,
    relNeg_discretizes_iff π σ hB, relNeg_discretizes_iff π τ hB]

/-- The join of two relative `π`-negations is itself `π`-regular (a relative `π`-negation). -/
theorem relNeg_sup_relNeg_eq (π σ τ : (Setoid.Partitions U)ᵒᵈ) :
    relNeg π σ ⊔ relNeg π τ = relNeg π (relNeg π (relNeg π σ ⊔ relNeg π τ)) := by
  have hb := (isBlockwiseDiscreteRel_sup (isBlockwiseDiscreteRel_relNeg π σ)
    (isBlockwiseDiscreteRel_relNeg π τ)).1
  exact (eq_of_isBlockwiseDiscreteRel (isBlockwiseDiscreteRel_relNeg π _) hb
    fun _ hB ↦ isDiscretizedIn_relNeg_relNeg_iff_of_isBlockwiseDiscreteRel hb hB).symm

/-- If `τ₁` and `τ₂` are blockwise-discrete relative to `π`, so is their meet `τ₁ ⊓ τ₂`, and a
block of `π` is discretized in `τ₁ ⊓ τ₂` iff it is discretized in both `τ₁` and `τ₂`. -/
theorem isBlockwiseDiscreteRel_inf {π τ₁ τ₂ : (Setoid.Partitions U)ᵒᵈ}
    (h₁ : IsBlockwiseDiscreteRel π τ₁) (h₂ : IsBlockwiseDiscreteRel π τ₂) :
    IsBlockwiseDiscreteRel π (τ₁ ⊓ τ₂) ∧
      ∀ B ∈ blocks π,
        IsDiscretizedIn (τ₁ ⊓ τ₂) B ↔ IsDiscretizedIn τ₁ B ∧ IsDiscretizedIn τ₂ B := by
  have hle : π ≤ τ₁ ⊓ τ₂ := le_inf h₁.1 h₂.1
  have hiff : ∀ B ∈ blocks π,
      IsDiscretizedIn (τ₁ ⊓ τ₂) B ↔ IsDiscretizedIn τ₁ B ∧ IsDiscretizedIn τ₂ B := by
    intro B hB
    refine ⟨fun hdisc ↦ ⟨isDiscretizedIn_mono inf_le_left hdisc,
      isDiscretizedIn_mono inf_le_right hdisc⟩, fun ⟨hd₁, hd₂⟩ u hu ↦ ?_⟩
    obtain ⟨D, ⟨hD, huD⟩, _⟩ := existsUnique_mem_blocks (τ₁ ⊓ τ₂) u
    have hEq : ({u} : Set U) = D :=
      (mem_blocks_inf_char τ₁ τ₂ hD).2.2 {u} (Set.singleton_nonempty u)
        (Set.singleton_subset_iff.mpr huD)
        (fun x hx C hC hxC ↦ by
          rcases Set.mem_singleton_iff.mp hx with rfl
          rw [eq_of_mem_blocks hC hxC (hd₁ x hu) (Set.mem_singleton x)])
        (fun x hx C hC hxC ↦ by
          rcases Set.mem_singleton_iff.mp hx with rfl
          rw [eq_of_mem_blocks hC hxC (hd₂ x hu) (Set.mem_singleton x)])
    rwa [hEq]
  refine ⟨⟨hle, fun B hB ↦ ?_⟩, hiff⟩
  by_cases hboth : IsDiscretizedIn τ₁ B ∧ IsDiscretizedIn τ₂ B
  · exact Or.inl ((hiff B hB).mpr hboth)
  · refine Or.inr ?_
    obtain ⟨u, huB⟩ := nonempty_of_mem_blocks hB
    obtain ⟨D, ⟨hD, huD⟩, _⟩ := existsUnique_mem_blocks (τ₁ ⊓ τ₂) u
    obtain ⟨B', hB', hDB'⟩ := le_iff_blocks_subset.mp hle D hD
    have hBB' : B = B' := eq_of_mem_blocks hB huB hB' (hDB' huD)
    have hEq : D = B := by
      apply Set.Subset.antisymm (hBB' ▸ hDB')
      by_cases hd₁ : IsDiscretizedIn τ₁ B
      · exact (mem_blocks_inf_char τ₁ τ₂ hD).2.1 u huD B
          ((h₂.2 B hB).resolve_left fun hd₂ ↦ hboth ⟨hd₁, hd₂⟩) huB
      · exact (mem_blocks_inf_char τ₁ τ₂ hD).1 u huD B ((h₁.2 B hB).resolve_left hd₁) huB
    rwa [← hEq]

/-- Indicator characterization of `relNeg π σ ⊓ relNeg π τ`. -/
theorem relNeg_inf_relNeg_discretizes_iff (π σ τ : (Setoid.Partitions U)ᵒᵈ) {B : Set U}
    (hB : B ∈ blocks π) :
    IsDiscretizedIn (relNeg π σ ⊓ relNeg π τ) B ↔
      (∃ C ∈ blocks σ, B ⊆ C) ∧ (∃ D ∈ blocks τ, B ⊆ D) := by
  rw [(isBlockwiseDiscreteRel_inf (isBlockwiseDiscreteRel_relNeg π σ)
    (isBlockwiseDiscreteRel_relNeg π τ)).2 B hB,
    relNeg_discretizes_iff π σ hB, relNeg_discretizes_iff π τ hB]

/-- The meet of two relative `π`-negations is itself `π`-regular (a relative `π`-negation). -/
theorem relNeg_inf_relNeg_eq (π σ τ : (Setoid.Partitions U)ᵒᵈ) :
    relNeg π σ ⊓ relNeg π τ = relNeg π (relNeg π (relNeg π σ ⊓ relNeg π τ)) := by
  have hb := (isBlockwiseDiscreteRel_inf (isBlockwiseDiscreteRel_relNeg π σ)
    (isBlockwiseDiscreteRel_relNeg π τ)).1
  exact (eq_of_isBlockwiseDiscreteRel (isBlockwiseDiscreteRel_relNeg π _) hb
    fun _ hB ↦ isDiscretizedIn_relNeg_relNeg_iff_of_isBlockwiseDiscreteRel hb hB).symm

end BlockwiseIndicator

section BooleanCoreSection

variable {U : Type u}

/-- A partition `τ` is `π`-regular when `relNeg π (relNeg π τ) = τ`. -/
def IsPiRegular (π τ : (Setoid.Partitions U)ᵒᵈ) : Prop :=
  relNeg π (relNeg π τ) = τ

/-- Definitional unfolding of `IsPiRegular`. -/
theorem isPiRegular_def (π τ : (Setoid.Partitions U)ᵒᵈ) :
    IsPiRegular π τ = (relNeg π (relNeg π τ) = τ) := (rfl)

/-- A partition `τ` is `π`-regular iff it is the relative `π`-negation `relNeg π σ` of some
partition `σ`. -/
theorem isPiRegular_iff_exists_relNeg {π τ : (Setoid.Partitions U)ᵒᵈ} :
    IsPiRegular π τ ↔ ∃ σ, τ = relNeg π σ :=
  ⟨fun h ↦ ⟨relNeg π τ, h.symm⟩, fun ⟨σ, hσ⟩ ↦ hσ ▸ relNeg_relNeg_relNeg π σ⟩

/-- A partition `τ` is `π`-regular iff `τ` is blockwise-discrete relative to `π`. -/
theorem isPiRegular_iff_isBlockwiseDiscreteRel {π τ : (Setoid.Partitions U)ᵒᵈ} :
    IsPiRegular π τ ↔ IsBlockwiseDiscreteRel π τ := by
  refine ⟨fun h ↦ h ▸ isBlockwiseDiscreteRel_relNeg π (relNeg π τ), fun h ↦ ?_⟩
  exact eq_of_isBlockwiseDiscreteRel (isBlockwiseDiscreteRel_relNeg π (relNeg π τ)) h
    fun _ hB ↦ isDiscretizedIn_relNeg_relNeg_iff_of_isBlockwiseDiscreteRel h hB

/-- `π` is `π`-regular. -/
theorem isPiRegular_self (π : (Setoid.Partitions U)ᵒᵈ) : IsPiRegular π π :=
  isPiRegular_iff_exists_relNeg.mpr ⟨⊤, (relNeg_top π).symm⟩

/-- `⊤` is `π`-regular. -/
theorem isPiRegular_top (π : (Setoid.Partitions U)ᵒᵈ) : IsPiRegular π ⊤ :=
  isPiRegular_iff_exists_relNeg.mpr ⟨π, (relNeg_self π).symm⟩

/-- `relNeg π σ` is `π`-regular for every `σ`. -/
theorem isPiRegular_relNeg (π σ : (Setoid.Partitions U)ᵒᵈ) : IsPiRegular π (relNeg π σ) :=
  relNeg_relNeg_relNeg π σ

/-- The join of two `π`-regular partitions is `π`-regular. -/
theorem isPiRegular_sup {π τ₁ τ₂ : (Setoid.Partitions U)ᵒᵈ}
    (h₁ : IsPiRegular π τ₁) (h₂ : IsPiRegular π τ₂) : IsPiRegular π (τ₁ ⊔ τ₂) :=
  isPiRegular_iff_isBlockwiseDiscreteRel.mpr
    (isBlockwiseDiscreteRel_sup (isPiRegular_iff_isBlockwiseDiscreteRel.mp h₁)
      (isPiRegular_iff_isBlockwiseDiscreteRel.mp h₂)).1

/-- The meet of two `π`-regular partitions is `π`-regular. -/
theorem isPiRegular_inf {π τ₁ τ₂ : (Setoid.Partitions U)ᵒᵈ}
    (h₁ : IsPiRegular π τ₁) (h₂ : IsPiRegular π τ₂) : IsPiRegular π (τ₁ ⊓ τ₂) :=
  isPiRegular_iff_isBlockwiseDiscreteRel.mpr
    (isBlockwiseDiscreteRel_inf (isPiRegular_iff_isBlockwiseDiscreteRel.mp h₁)
      (isPiRegular_iff_isBlockwiseDiscreteRel.mp h₂)).1

/-- On `π`-regular consequent `τ₂`, `partImp τ₁ τ₂ = relNeg π τ₁ ⊔ τ₂`. -/
theorem partImp_eq_relNeg_sup_of_isPiRegular {π τ₁ τ₂ : (Setoid.Partitions U)ᵒᵈ}
    (h₂ : IsPiRegular π τ₂) : partImp τ₁ τ₂ = relNeg π τ₁ ⊔ τ₂ := by
  have hb₂ := isPiRegular_iff_isBlockwiseDiscreteRel.mp h₂
  have hb_sup := (isBlockwiseDiscreteRel_sup (isBlockwiseDiscreteRel_relNeg π τ₁) hb₂).1
  have hdisc_imp : ∀ B ∈ blocks π,
      IsDiscretizedIn (partImp τ₁ τ₂) B ↔ IsDiscretizedIn (relNeg π τ₁ ⊔ τ₂) B := by
    intro B hB
    rw [(isBlockwiseDiscreteRel_sup (isBlockwiseDiscreteRel_relNeg π τ₁) hb₂).2 B hB,
      relNeg_discretizes_iff π τ₁ hB]
    rcases hb₂.2 B hB with hdisc₂ | hB₂
    · exact ⟨fun _ ↦ Or.inr hdisc₂, fun _ ↦ isDiscretizedIn_mono (le_partImp τ₁ τ₂) hdisc₂⟩
    · refine ⟨fun hdisc ↦ ?_, fun h ↦ ?_⟩
      · by_cases hsub : ∃ C ∈ blocks τ₁, B ⊆ C
        · exact Or.inl hsub
        · exact Or.inr (isDiscretizedIn_of_mem_blocks_subsingleton hB₂
            (subsingleton_of_mem_blocks_isDiscretizedIn
              ((mem_blocks_partImp_iff τ₁ τ₂).mpr (Or.inr ⟨hB₂, hsub⟩)) hdisc))
      · rcases h with ⟨C, hC, hBC⟩ | hdisc₂
        · exact fun u hu ↦
            (mem_blocks_partImp_iff τ₁ τ₂).mpr (Or.inl ⟨B, hB₂, ⟨C, hC, hBC⟩, u, hu, rfl⟩)
        · exact isDiscretizedIn_mono (le_partImp τ₁ τ₂) hdisc₂
  have hb_imp : IsBlockwiseDiscreteRel π (partImp τ₁ τ₂) := by
    refine ⟨hb₂.1.trans (le_partImp τ₁ τ₂), fun B hB ↦ ?_⟩
    by_cases hd : IsDiscretizedIn (partImp τ₁ τ₂) B
    · exact Or.inl hd
    · have hnot : ¬ (IsDiscretizedIn (relNeg π τ₁) B ∨ IsDiscretizedIn τ₂ B) := by
        rw [← (isBlockwiseDiscreteRel_sup (isBlockwiseDiscreteRel_relNeg π τ₁) hb₂).2 B hB,
          ← hdisc_imp B hB]; exact hd
      push Not at hnot
      exact Or.inr ((mem_blocks_partImp_iff τ₁ τ₂).mpr (Or.inr ⟨(hb₂.2 B hB).resolve_left hnot.2,
        mt (relNeg_discretizes_iff π τ₁ hB).mpr hnot.1⟩))
  exact eq_of_isBlockwiseDiscreteRel hb_imp hb_sup hdisc_imp

/-- `partImp τ₁ τ₂` is `π`-regular whenever `τ₂` is `π`-regular. -/
theorem isPiRegular_partImp {π τ₁ τ₂ : (Setoid.Partitions U)ᵒᵈ}
    (h₂ : IsPiRegular π τ₂) : IsPiRegular π (partImp τ₁ τ₂) :=
  partImp_eq_relNeg_sup_of_isPiRegular h₂ ▸ isPiRegular_sup (isPiRegular_relNeg π τ₁) h₂

/-- The Boolean core `BooleanCore π` (`B_π`) of the upper segment `[π, ⊤]`, consisting of all
`π`-regular partitions `τ` (`relNeg π (relNeg π τ) = τ`). -/
@[ext]
structure BooleanCore (π : (Setoid.Partitions U)ᵒᵈ) : Type u where
  /-- Underlying `π`-regular partition. -/
  val : (Setoid.Partitions U)ᵒᵈ
  /-- Proof that `val` is `π`-regular. -/
  property : IsPiRegular π val

/-- Coercion from `BooleanCore π` to the ambient partition lattice `(Setoid.Partitions U)ᵒᵈ`. -/
instance BooleanCore.instCoeOut (π : (Setoid.Partitions U)ᵒᵈ) :
    CoeOut (BooleanCore π) (Setoid.Partitions U)ᵒᵈ :=
  ⟨BooleanCore.val⟩

/-- Coercion from `BooleanCore π` to `(Setoid.Partitions U)ᵒᵈ` is injective. -/
theorem BooleanCore.coe_injective (π : (Setoid.Partitions U)ᵒᵈ) :
    Function.Injective ((↑) : BooleanCore π → (Setoid.Partitions U)ᵒᵈ) :=
  fun _ _ h ↦ BooleanCore.ext h

/-- `BooleanCore π` forms a `BooleanAlgebra` with `⊥ = π`, `⊤ = ⊤`, lattice join `⊔`,
lattice meet `⊓`, complement `aᶜ = relNeg π a`, and Heyting implication `a ⇨ b = partImp a b`. -/
instance BooleanCore.instBooleanAlgebra (π : (Setoid.Partitions U)ᵒᵈ) :
    BooleanAlgebra (BooleanCore π) where
  le a b := a.1 ≤ b.1
  lt a b := a.1 < b.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hab hba := BooleanCore.ext (le_antisymm hab hba)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup a b := ⟨a.1 ⊔ b.1, isPiRegular_sup a.2 b.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ hac hbc := sup_le hac hbc
  inf a b := ⟨a.1 ⊓ b.1, isPiRegular_inf a.2 b.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ hab hac := le_inf hab hac
  le_sup_inf x y z := by
    change (x.1 ⊔ y.1) ⊓ (x.1 ⊔ z.1) ≤ x.1 ⊔ (y.1 ⊓ z.1)
    have hx := isPiRegular_iff_isBlockwiseDiscreteRel.mp x.2
    have hy := isPiRegular_iff_isBlockwiseDiscreteRel.mp y.2
    have hz := isPiRegular_iff_isBlockwiseDiscreteRel.mp z.2
    have hL := isBlockwiseDiscreteRel_inf
      (isBlockwiseDiscreteRel_sup hx hy).1 (isBlockwiseDiscreteRel_sup hx hz).1
    have hR := isBlockwiseDiscreteRel_sup hx (isBlockwiseDiscreteRel_inf hy hz).1
    have hEq : (x.1 ⊔ y.1) ⊓ (x.1 ⊔ z.1) = x.1 ⊔ (y.1 ⊓ z.1) := by
      apply eq_of_isBlockwiseDiscreteRel hL.1 hR.1
      intro B hB
      rw [hL.2 B hB, (isBlockwiseDiscreteRel_sup hx hy).2 B hB,
        (isBlockwiseDiscreteRel_sup hx hz).2 B hB, hR.2 B hB,
        (isBlockwiseDiscreteRel_inf hy hz).2 B hB]
      tauto
    exact hEq.le
  top := ⟨⊤, isPiRegular_top π⟩
  le_top _ := le_top
  bot := ⟨π, isPiRegular_self π⟩
  bot_le a :=
    (isBlockwiseDiscreteRel_def π a.val ▸ isPiRegular_iff_isBlockwiseDiscreteRel.mp a.2).1
  compl a := ⟨relNeg π a.1, isPiRegular_relNeg π a.1⟩
  sdiff a b := ⟨a.1 ⊓ relNeg π b.1, isPiRegular_inf a.2 (isPiRegular_relNeg π b.1)⟩
  himp a b := ⟨partImp a.1 b.1, isPiRegular_partImp b.2⟩
  inf_compl_le_bot a := by
    change a.1 ⊓ relNeg π a.1 ≤ π
    have ha := isPiRegular_iff_isBlockwiseDiscreteRel.mp a.2
    have hL := isBlockwiseDiscreteRel_inf ha (isBlockwiseDiscreteRel_relNeg π a.1)
    have hR := isPiRegular_iff_isBlockwiseDiscreteRel.mp (isPiRegular_self π)
    have hEq : a.1 ⊓ relNeg π a.1 = π := by
      apply eq_of_isBlockwiseDiscreteRel hL.1 hR
      intro B hB
      rw [hL.2 B hB, relNeg_discretizes_iff π a.1 hB]
      refine ⟨fun ⟨hd, C, hC, hBC⟩ ↦ ?_, fun hdisc ↦ ⟨?_, ?_⟩⟩
      · rcases ha.2 B hB with hda | hBa
        · obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hB
          have hCu : C = {u} := eq_of_mem_blocks hC (hBC hu) (hda u hu) (Set.mem_singleton u)
          exact isDiscretizedIn_of_mem_blocks_subsingleton hB
            (Set.subsingleton_singleton.anti (hCu ▸ hBC))
        · exact isDiscretizedIn_of_mem_blocks_subsingleton hB
            (subsingleton_of_mem_blocks_isDiscretizedIn hBa hd)
      · obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hB
        have hBu : B = {u} :=
          (subsingleton_of_mem_blocks_isDiscretizedIn hB hdisc).eq_singleton_of_mem hu
        rcases ha.2 B hB with hda | hBa
        · exact hda
        · exact isDiscretizedIn_of_mem_blocks_subsingleton hBa (hBu ▸ Set.subsingleton_singleton)
      · obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hB
        have hBu : B = {u} :=
          (subsingleton_of_mem_blocks_isDiscretizedIn hB hdisc).eq_singleton_of_mem hu
        obtain ⟨C, ⟨hC, huC⟩, _⟩ := existsUnique_mem_blocks a.1 u
        exact ⟨C, hC, hBu ▸ Set.singleton_subset_iff.mpr huC⟩
    exact hEq.le
  top_le_sup_compl a := by
    change ⊤ ≤ a.1 ⊔ relNeg π a.1
    have ha := isPiRegular_iff_isBlockwiseDiscreteRel.mp a.2
    have hL := isPiRegular_iff_isBlockwiseDiscreteRel.mp (isPiRegular_top π)
    have hR := isBlockwiseDiscreteRel_sup ha (isBlockwiseDiscreteRel_relNeg π a.1)
    have hEq : (⊤ : (Setoid.Partitions U)ᵒᵈ) = a.1 ⊔ relNeg π a.1 := by
      apply eq_of_isBlockwiseDiscreteRel hL hR.1
      intro B hB
      rw [hR.2 B hB, relNeg_discretizes_iff π a.1 hB]
      refine ⟨fun _ ↦ ?_, fun _ ↦ isDiscretizedIn_top B⟩
      by_cases hda : IsDiscretizedIn a.1 B
      · exact Or.inl hda
      · exact Or.inr ⟨B, (ha.2 B hB).resolve_left hda, Set.Subset.rfl⟩
    exact hEq.le
  sdiff_eq _ _ := rfl
  himp_eq a b := BooleanCore.ext
    ((partImp_eq_relNeg_sup_of_isPiRegular b.2).trans (sup_comm _ _))

@[simp] theorem BooleanCore.coe_bot (π : (Setoid.Partitions U)ᵒᵈ) :
    ((⊥ : BooleanCore π) : (Setoid.Partitions U)ᵒᵈ) = π := by rfl
@[simp] theorem BooleanCore.coe_top (π : (Setoid.Partitions U)ᵒᵈ) :
    ((⊤ : BooleanCore π) : (Setoid.Partitions U)ᵒᵈ) = ⊤ := by rfl
@[simp] theorem BooleanCore.coe_sup {π : (Setoid.Partitions U)ᵒᵈ} (a b : BooleanCore π) :
    ((a ⊔ b : BooleanCore π) : (Setoid.Partitions U)ᵒᵈ) =
      (a : (Setoid.Partitions U)ᵒᵈ) ⊔ b := by rfl
@[simp] theorem BooleanCore.coe_inf {π : (Setoid.Partitions U)ᵒᵈ} (a b : BooleanCore π) :
    ((a ⊓ b : BooleanCore π) : (Setoid.Partitions U)ᵒᵈ) =
      (a : (Setoid.Partitions U)ᵒᵈ) ⊓ b := by rfl
@[simp] theorem BooleanCore.coe_compl {π : (Setoid.Partitions U)ᵒᵈ} (a : BooleanCore π) :
    ((aᶜ : BooleanCore π) : (Setoid.Partitions U)ᵒᵈ) = relNeg π a := by rfl
@[simp] theorem BooleanCore.coe_himp {π : (Setoid.Partitions U)ᵒᵈ} (a b : BooleanCore π) :
    ((a ⇨ b : BooleanCore π) : (Setoid.Partitions U)ᵒᵈ) = partImp a b := by rfl
@[simp] theorem BooleanCore.coe_le_coe {π : (Setoid.Partitions U)ᵒᵈ} {a b : BooleanCore π} :
    (a : (Setoid.Partitions U)ᵒᵈ) ≤ b ↔ a ≤ b := Iff.rfl

/-- The range of absolute negation `absNeg` on `(Setoid.Partitions U)ᵒᵈ` is `{⊥, ⊤}`. -/
theorem range_absNeg : Set.range (absNeg (U := U)) = {⊥, ⊤} := by
  ext τ
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, ?_⟩
  · subst hσ
    by_cases h : σ = ⊥
    · exact Or.inr (h ▸ absNeg_bot)
    · exact Or.inl (absNeg_of_ne_bot h)
  · rintro (rfl | rfl)
    · by_cases hex : ∃ σ : (Setoid.Partitions U)ᵒᵈ, σ ≠ ⊥
      · obtain ⟨σ, hσ⟩ := hex
        exact ⟨σ, absNeg_of_ne_bot hσ⟩
      · push Not at hex
        exact ⟨⊥, absNeg_bot.trans (hex ⊤)⟩
    · exact ⟨⊥, absNeg_bot⟩

/-- A partition `τ` is `⊥`-regular (an absolute negation) if and only if `τ = ⊥` or `τ = ⊤`. -/
theorem isPiRegular_bot_iff {τ : (Setoid.Partitions U)ᵒᵈ} :
    IsPiRegular (⊥ : (Setoid.Partitions U)ᵒᵈ) τ ↔ τ = ⊥ ∨ τ = ⊤ := by
  rw [isPiRegular_iff_exists_relNeg]
  have hr : (∃ σ : (Setoid.Partitions U)ᵒᵈ, τ = relNeg ⊥ σ) ↔ τ ∈ Set.range (absNeg (U := U)) := by
    simp only [Set.mem_range, relNeg_def, absNeg_def, eq_comm]
  rw [hr, range_absNeg, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- On any nontrivial universe `U` (`|U| ≥ 2`), the indiscrete and discrete partitions are
distinct, and the Boolean core `BooleanCore ⊥` of absolute negations is isomorphic to the
two-element Boolean algebra `Bool`. -/
noncomputable def booleanCoreBotOrderIsoBool [Nontrivial U] :
    BooleanCore (⊥ : (Setoid.Partitions U)ᵒᵈ) ≃o Bool := by
  classical
  have hne : (⊥ : (Setoid.Partitions U)ᵒᵈ) ≠ ⊤ := fun hEq ↦ by
    obtain ⟨u, v, huv⟩ := exists_pair_ne U
    exact huv ((toSetoid_top_r u v).mp (hEq ▸ (toSetoid_bot_r u v).mpr trivial))
  have hbot_ne_top : (⊥ : BooleanCore (⊥ : (Setoid.Partitions U)ᵒᵈ)) ≠ ⊤ :=
    fun h ↦ hne (congrArg BooleanCore.val h)
  have hcases : ∀ a : BooleanCore (⊥ : (Setoid.Partitions U)ᵒᵈ), a = ⊥ ∨ a = ⊤ :=
    fun a ↦ (isPiRegular_bot_iff.mp a.2).imp (fun h ↦ BooleanCore.ext h)
      (fun h ↦ BooleanCore.ext h)
  exact
    { toFun := fun a ↦ decide (a.1 = ⊤)
      invFun := fun b ↦ if b then ⊤ else ⊥
      left_inv := fun a ↦ by
        rcases hcases a with rfl | rfl
        · simp [hne]
        · simp
      right_inv := fun b ↦ by
        cases b <;> simp [hne]
      map_rel_iff' := fun {a b} ↦ by
        rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
        · simp
        · simp
        · change decide ((⊤ : (Setoid.Partitions U)ᵒᵈ) = ⊤) ≤
              decide ((⊥ : (Setoid.Partitions U)ᵒᵈ) = ⊤) ↔
            (⊤ : BooleanCore (⊥ : (Setoid.Partitions U)ᵒᵈ)) ≤ ⊥
          rw [decide_eq_true rfl, decide_eq_false hne, top_le_iff]
          exact ⟨fun h ↦ Bool.noConfusion (top_le_iff.mp h),
            fun h ↦ False.elim (hbot_ne_top h)⟩
        · simp }

end BooleanCoreSection

section NonSingletonBlocksIso

variable {U : Type u}

/-- The set `π_ns` of non-singleton blocks of `π`. -/
def nonSingletonBlocks (π : (Setoid.Partitions U)ᵒᵈ) : Set (Set U) :=
  {B ∈ blocks π | ¬ B.Subsingleton}

/-- Definitional unfolding of `nonSingletonBlocks`. -/
theorem nonSingletonBlocks_def (π : (Setoid.Partitions U)ᵒᵈ) :
    nonSingletonBlocks π = {B ∈ blocks π | ¬ B.Subsingleton} := (rfl)

/-- Membership in `nonSingletonBlocks π`. -/
@[simp, grind =]
theorem mem_nonSingletonBlocks_iff {π : (Setoid.Partitions U)ᵒᵈ} {B : Set U} :
    B ∈ nonSingletonBlocks π ↔ B ∈ blocks π ∧ ¬ B.Subsingleton := Iff.rfl

/-- The set of singleton blocks of `π`. -/
def singletonBlocks (π : (Setoid.Partitions U)ᵒᵈ) : Set (Set U) :=
  {B ∈ blocks π | B.Subsingleton}

/-- Definitional unfolding of `singletonBlocks`. -/
theorem singletonBlocks_def (π : (Setoid.Partitions U)ᵒᵈ) :
    singletonBlocks π = {B ∈ blocks π | B.Subsingleton} := (rfl)

/-- Membership in `singletonBlocks π`. -/
@[simp, grind =]
theorem mem_singletonBlocks_iff {π : (Setoid.Partitions U)ᵒᵈ} {B : Set U} :
    B ∈ singletonBlocks π ↔ B ∈ blocks π ∧ B.Subsingleton := Iff.rfl

/-- Since every block of `π` is nonempty, `B ∈ singletonBlocks π` holds iff `B ∈ blocks π` and
`B = {u}` for some `u : U`. -/
theorem mem_singletonBlocks_iff_exists_singleton {π : (Setoid.Partitions U)ᵒᵈ} {B : Set U} :
    B ∈ singletonBlocks π ↔ B ∈ blocks π ∧ ∃ u : U, B = {u} := by
  rw [mem_singletonBlocks_iff]
  refine and_congr_right fun hB ↦ ⟨fun hsub ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ Set.subsingleton_singleton⟩
  obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hB
  exact ⟨u, hsub.eq_singleton_of_mem hu⟩

/-- Block set obtained from `π` by discretizing precisely the non-singleton blocks in `S`. -/
def discretizeBlocks (π : (Setoid.Partitions U)ᵒᵈ) (S : Set (nonSingletonBlocks π)) :
    Set (Set U) :=
  {D : Set U |
    (∃ B : nonSingletonBlocks π, B ∈ S ∧ ∃ u ∈ B.1, D = {u}) ∨
      (∃ hB : D ∈ blocks π, ∀ hns : ¬ D.Subsingleton,
        (⟨D, hB, hns⟩ : nonSingletonBlocks π) ∉ S)}

/-- `discretizeBlocks π S` is a valid set-theoretic partition of `U`. -/
theorem isPartition_discretizeBlocks (π : (Setoid.Partitions U)ᵒᵈ)
    (S : Set (nonSingletonBlocks π)) : Setoid.IsPartition (discretizeBlocks π S) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro (⟨_, _, u, _, hu⟩ | ⟨hB, _⟩)
    · exact Set.singleton_ne_empty u hu.symm
    · exact empty_notMem_blocks π hB
  · obtain ⟨B, ⟨hB, hxB⟩, hBuniq⟩ := existsUnique_mem_blocks π x
    by_cases hsub : B.Subsingleton
    · refine ⟨B, ⟨Or.inr ⟨hB, fun hns ↦ False.elim (hns hsub)⟩, hxB⟩, ?_⟩
      rintro D ⟨hD, hxD⟩
      rcases hD with ⟨_, _, u, _, rfl⟩ | ⟨hDπ, _⟩
      · rw [← Set.mem_singleton_iff.mp hxD, hsub.eq_singleton_of_mem hxB]
      · exact hBuniq D ⟨hDπ, hxD⟩
    · let B' : nonSingletonBlocks π := ⟨B, hB, hsub⟩
      by_cases hS : B' ∈ S
      · refine ⟨{x}, ⟨Or.inl ⟨B', hS, x, hxB, rfl⟩, Set.mem_singleton x⟩, ?_⟩
        rintro D ⟨hD, hxD⟩
        rcases hD with ⟨_, _, u, _, rfl⟩ | ⟨hDπ, hnotS⟩
        · exact congrArg singleton (Set.mem_singleton_iff.mp hxD).symm
        · exfalso; have hEq : D = B := hBuniq D ⟨hDπ, hxD⟩; subst hEq; exact hnotS hsub hS
      · refine ⟨B, ⟨Or.inr ⟨hB, fun _ ↦ hS⟩, hxB⟩, ?_⟩
        rintro D ⟨hD, hxD⟩
        rcases hD with ⟨B'', hB''S, u, huB'', rfl⟩ | ⟨hDπ, _⟩
        · exfalso
          have hEq : B''.1 = B := hBuniq B''.1 ⟨B''.2.1, Set.mem_singleton_iff.mp hxD ▸ huB''⟩
          exact hS ((Subtype.ext hEq : B'' = B') ▸ hB''S)
        · exact hBuniq D ⟨hDπ, hxD⟩

/-- Constructs the `π`-regular partition in `BooleanCore π` that discretizes precisely the
non-singleton blocks in `S : Set (nonSingletonBlocks π)`. -/
def discretizeSubset (π : (Setoid.Partitions U)ᵒᵈ) (S : Set (nonSingletonBlocks π)) :
    BooleanCore π where
  val := ofPartition (isPartition_discretizeBlocks π S)
  property := by
    rw [isPiRegular_iff_isBlockwiseDiscreteRel]
    refine ⟨le_iff_blocks_subset.mpr fun D hD ↦ ?_, fun B hB ↦ ?_⟩
    · rw [blocks_ofPartition] at hD
      rcases hD with ⟨B', _, u, hu, rfl⟩ | ⟨hDπ, _⟩
      · exact ⟨B'.1, B'.2.1, Set.singleton_subset_iff.mpr hu⟩
      · exact ⟨D, hDπ, Set.Subset.rfl⟩
    · by_cases hsub : B.Subsingleton
      · exact Or.inl (isDiscretizedIn_of_mem_blocks_subsingleton
          ((blocks_ofPartition _).symm ▸ Or.inr ⟨hB, fun hns ↦ False.elim (hns hsub)⟩) hsub)
      · by_cases hS : (⟨B, hB, hsub⟩ : nonSingletonBlocks π) ∈ S
        · exact Or.inl fun u hu ↦
            (blocks_ofPartition _).symm ▸ Or.inl ⟨⟨B, hB, hsub⟩, hS, u, hu, rfl⟩
        · exact Or.inr ((blocks_ofPartition _).symm ▸ Or.inr ⟨hB, fun _ ↦ hS⟩)

/-- Blocks of `discretizeSubset π S`. -/
theorem blocks_discretizeSubset (π : (Setoid.Partitions U)ᵒᵈ) (S : Set (nonSingletonBlocks π)) :
    blocks (discretizeSubset π S).val = discretizeBlocks π S :=
  blocks_ofPartition (isPartition_discretizeBlocks π S)

/-- A non-singleton block `B : nonSingletonBlocks π` is discretized in `discretizeSubset π S` if
and only if `B ∈ S`. -/
@[simp]
theorem isDiscretizedIn_discretizeSubset_iff {π : (Setoid.Partitions U)ᵒᵈ}
    (S : Set (nonSingletonBlocks π)) (B : nonSingletonBlocks π) :
    IsDiscretizedIn (discretizeSubset π S).1 B.1 ↔ B ∈ S := by
  refine ⟨fun hdisc ↦ ?_, fun hS u hu ↦
    (blocks_discretizeSubset π S).symm ▸ Or.inl ⟨B, hS, u, hu, rfl⟩⟩
  obtain ⟨u, hu⟩ := nonempty_of_mem_blocks B.2.1
  have hmem : {u} ∈ blocks (discretizeSubset π S).1 := hdisc u hu
  rw [blocks_discretizeSubset] at hmem
  rcases hmem with ⟨B', hB'S, w, hw, heq⟩ | ⟨huπ, _⟩
  · have hwu : u = w := Set.mem_singleton_iff.mp (heq ▸ Set.mem_singleton u)
    exact Subtype.ext (eq_of_mem_blocks B'.2.1 (hwu ▸ hw) B.2.1 hu) ▸ hB'S
  · exact False.elim (B.2.2 ((eq_of_mem_blocks B.2.1 hu huπ (Set.mem_singleton u)) ▸
      Set.subsingleton_singleton))

/-- Order isomorphism `Set (nonSingletonBlocks π) ≃o BooleanCore π` (`℘(π_ns) ≅ B_π`). -/
def nonSingletonBlocksOrderIso (π : (Setoid.Partitions U)ᵒᵈ) :
    Set (nonSingletonBlocks π) ≃o BooleanCore π where
  toFun := discretizeSubset π
  invFun τ := {B : nonSingletonBlocks π | IsDiscretizedIn τ.1 B.1}
  left_inv S := by ext B; rw [Set.mem_ofPred_eq, isDiscretizedIn_discretizeSubset_iff]
  right_inv τ := by
    apply BooleanCore.ext
    have hsub_disc : ∀ {α : (Setoid.Partitions U)ᵒᵈ}, IsBlockwiseDiscreteRel π α →
        ∀ {B : Set U}, B ∈ blocks π → B.Subsingleton → IsDiscretizedIn α B :=
      fun {_} hα {_} hB hsub ↦ (hα.2 _ hB).elim id fun hBα ↦
        isDiscretizedIn_of_mem_blocks_subsingleton hBα hsub
    have hb₂ := isPiRegular_iff_isBlockwiseDiscreteRel.mp τ.2
    refine eq_of_isBlockwiseDiscreteRel
      (isPiRegular_iff_isBlockwiseDiscreteRel.mp (discretizeSubset π _).2) hb₂ fun B hB ↦ ?_
    by_cases hsub : B.Subsingleton
    · exact ⟨fun _ ↦ hsub_disc hb₂ hB hsub, fun _ ↦
        hsub_disc (isPiRegular_iff_isBlockwiseDiscreteRel.mp (discretizeSubset π _).2) hB hsub⟩
    · exact isDiscretizedIn_discretizeSubset_iff _ ⟨B, hB, hsub⟩
  map_rel_iff' {S T} := by
    refine ⟨fun hle B hBS ↦ ?_, fun hsub ↦ ?_⟩
    · by_contra hBT
      have hBTmem : B.1 ∈ blocks (discretizeSubset π T).1 :=
        (blocks_discretizeSubset π T).symm ▸ Or.inr ⟨B.2.1, fun _ ↦ hBT⟩
      obtain ⟨C, hCS, hBC⟩ := le_iff_blocks_subset.mp hle B.1 hBTmem
      obtain ⟨u, hu⟩ := nonempty_of_mem_blocks B.2.1
      have huS : {u} ∈ blocks (discretizeSubset π S).1 :=
        (isDiscretizedIn_discretizeSubset_iff S B).mpr hBS u hu
      have hCu : C = {u} := eq_of_mem_blocks hCS (hBC hu) huS (Set.mem_singleton u)
      exact B.2.2 (Set.subsingleton_singleton.anti (hCu ▸ hBC))
    · rw [← BooleanCore.coe_le_coe, le_iff_blocks_subset]
      intro D hDT
      change D ∈ blocks (discretizeSubset π T).val at hDT
      change ∃ C ∈ blocks (discretizeSubset π S).val, D ⊆ C
      rw [blocks_discretizeSubset] at hDT
      rcases hDT with ⟨B, hBT, u, hu, rfl⟩ | ⟨hDπ, hnotT⟩
      · by_cases hBS : B ∈ S
        · exact ⟨{u}, (blocks_discretizeSubset π S).symm ▸ Or.inl ⟨B, hBS, u, hu, rfl⟩,
            Set.Subset.rfl⟩
        · exact ⟨B.1, (blocks_discretizeSubset π S).symm ▸ Or.inr ⟨B.2.1, fun _ ↦ hBS⟩,
            Set.singleton_subset_iff.mpr hu⟩
      · exact ⟨D, (blocks_discretizeSubset π S).symm ▸
          Or.inr ⟨hDπ, fun hns hS ↦ hnotT hns (hsub hS)⟩, Set.Subset.rfl⟩

/-- Decomposition `Set (blocks π) ≃ BooleanCore π × (singletonBlocks π → Bool)`
(`℘(π) ≅ B_π × ∏_{{u} ∈ π} 2`). -/
noncomputable def powersetBlocksEquivProd (π : (Setoid.Partitions U)ᵒᵈ) :
    Set (blocks π) ≃ BooleanCore π × (singletonBlocks π → Bool) := by
  classical
  exact
    { toFun := fun X ↦
        (discretizeSubset π
            {B : nonSingletonBlocks π |
              (⟨B.1, (mem_nonSingletonBlocks_iff.mp B.2).1⟩ : blocks π) ∈ X},
          fun B : singletonBlocks π ↦
            decide ((⟨B.1, (mem_singletonBlocks_iff.mp B.2).1⟩ : blocks π) ∈ X))
      invFun := fun p ↦
        {B : blocks π |
          if hsub : B.1.Subsingleton then
            p.2 ⟨B.1, mem_singletonBlocks_iff.mpr ⟨B.2, hsub⟩⟩ = true
          else IsDiscretizedIn p.1.1 B.1}
      left_inv := fun X ↦ by
        ext B; simp only [Set.mem_ofPred_eq]
        by_cases hsub : B.1.Subsingleton
        · simp [hsub]
        · rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hsub h)]
          exact isDiscretizedIn_discretizeSubset_iff _
            ⟨B.1, mem_nonSingletonBlocks_iff.mpr ⟨B.2, hsub⟩⟩
      right_inv := fun ⟨τ, f⟩ ↦ by
        ext1
        · dsimp only
          have hset : {B : nonSingletonBlocks π |
              (⟨B.1, (mem_nonSingletonBlocks_iff.mp B.2).1⟩ : blocks π) ∈
                {B : blocks π |
                  if hsub : B.1.Subsingleton then
                    f ⟨B.1, mem_singletonBlocks_iff.mpr ⟨B.2, hsub⟩⟩ = true
                  else IsDiscretizedIn τ.1 B.1}} =
              {B : nonSingletonBlocks π | IsDiscretizedIn τ.1 B.1} := by
            ext B; simp [(mem_nonSingletonBlocks_iff.mp B.2).2]
          rw [hset]; exact (nonSingletonBlocksOrderIso π).right_inv τ
        · funext B; simp [(mem_singletonBlocks_iff.mp B.2).2] }

/-- Boolean-algebra order isomorphism
`Set (blocks π) ≃o BooleanCore π × (singletonBlocks π → Bool)`
(`℘(π) ≅ B_π × ∏_{{u} ∈ π} 2`). -/
noncomputable def powersetBlocksOrderIsoProd (π : (Setoid.Partitions U)ᵒᵈ) :
    Set (blocks π) ≃o BooleanCore π × (singletonBlocks π → Bool) where
  toEquiv := powersetBlocksEquivProd π
  map_rel_iff' {X Y} := by
    classical
    change (nonSingletonBlocksOrderIso π
        {B : nonSingletonBlocks π |
          (⟨B.1, (mem_nonSingletonBlocks_iff.mp B.2).1⟩ : blocks π) ∈ X} ≤
      nonSingletonBlocksOrderIso π
        {B : nonSingletonBlocks π |
          (⟨B.1, (mem_nonSingletonBlocks_iff.mp B.2).1⟩ : blocks π) ∈ Y}) ∧
      (∀ B : singletonBlocks π,
        decide ((⟨B.1, (mem_singletonBlocks_iff.mp B.2).1⟩ : blocks π) ∈ X) ≤
          decide ((⟨B.1, (mem_singletonBlocks_iff.mp B.2).1⟩ : blocks π) ∈ Y)) ↔
      X ⊆ Y
    rw [(nonSingletonBlocksOrderIso π).map_rel_iff]
    refine ⟨fun ⟨hns, hs⟩ B hBX ↦ ?_, fun hXY ↦ ⟨fun B hBX ↦ hXY hBX, fun B ↦ ?_⟩⟩
    · by_cases hsub : B.1.Subsingleton
      · have hle : decide (B ∈ X) ≤ decide (B ∈ Y) :=
          hs ⟨B.1, mem_singletonBlocks_iff.mpr ⟨B.2, hsub⟩⟩
        rw [decide_eq_true hBX] at hle
        exact decide_eq_true_iff.mp (top_le_iff.mp hle)
      · exact @hns ⟨B.1, mem_nonSingletonBlocks_iff.mpr ⟨B.2, hsub⟩⟩ hBX
    · by_cases hBX : (⟨B.1, (mem_singletonBlocks_iff.mp B.2).1⟩ : blocks π) ∈ X
      · simp [hBX, hXY hBX]
      · simp [hBX]

end NonSingletonBlocksIso

end Papers.arxiv_2007_05192
