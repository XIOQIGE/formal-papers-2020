module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Negation and Implication
   in Partition Logic", arXiv:2007.05192 (v1), https://arxiv.org/abs/2007.05192. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2007_05192.BooleanCore

/-!
# Double `π`-Negation Closure, Excluded-Middle `π`-Density, and Meet Decomposition

Formalization under standard Lean axioms of the properties of single `π`-negation, double
`π`-negation (`π`-closure inside `BooleanCore π`), and the excluded-middle partition
`σ ⊔ relNeg π σ`: non-singleton block characterizations, universal property of double
`π`-negation as closure into `BooleanCore π`, strict block inclusion and `π`-density of
`σ ⊔ relNeg π σ` in `⊤`, a `Fin 3` witness showing `σ ⊔ relNeg π σ` is in general neither `⊤`
nor `π`-regular, and the meet decomposition `σ ⊔ π = (σ ⊔ relNeg π σ) ⊓ relNeg π (relNeg π σ)`.

## Main declarations

- `nonSingletonBlocks_relNeg_iff`, `nonSingletonBlocks_relNeg_iff_exists_two_blocks`,
  `nonSingletonBlocks_double_relNeg_iff`: non-singleton block characterizations of `relNeg π σ`
  and `relNeg π (relNeg π σ)`.
- `le_double_relNeg`, `partImp_double_relNeg_eq_top`, `sup_le_double_relNeg`,
  `double_relNeg_le_iff_of_isPiRegular`: refinement bounds and `π`-closure universal property of
  double `π`-negation inside `BooleanCore π`.
- `le_sup_relNeg`, `sup_le_sup_relNeg`, `blocks_sup_relNeg_strict_ssubset`,
  `relNeg_sup_relNeg_eq_self`, `double_relNeg_sup_relNeg_eq_top`,
  `exists_sup_relNeg_ne_top_and_not_isPiRegular`, `exists_sup_relNeg_ne_top`: `π`-density of the
  excluded-middle partition `σ ⊔ relNeg π σ` in `⊤` and `Fin 3` non-tautology / non-regularity
  counterexample.
- `sup_eq_inf_sup_relNeg_double_relNeg`: meet decomposition
  `σ ⊔ π = (σ ⊔ relNeg π σ) ⊓ relNeg π (relNeg π σ)`.

## Source correspondence

- `Negation-implicationInPartitionLogic2.tex` (`arXiv:2007.05192v1`):
  - Section 5 (lines 548–598): single and double `π`-negation non-singleton blocks, `π`-closure,
    excluded-middle `π`-density, non-validity / non-`B_π` membership of excluded middle, and
    `σ ∨ π = (σ ∨ ¬_π σ) ∧ ¬_π ¬_π σ`.
-/

public section

namespace Papers.arxiv_2007_05192

universe u

variable {U : Type u}

/-- Non-singleton blocks of `relNeg π σ` are precisely the non-singleton blocks of `π` that are
not contained in any block of `σ`. -/
theorem nonSingletonBlocks_relNeg_iff (π σ : (Setoid.Partitions U)ᵒᵈ) {B : Set U} :
    B ∈ nonSingletonBlocks (relNeg π σ) ↔
      B ∈ blocks π ∧ ¬ B.Subsingleton ∧ ¬ ∃ C ∈ blocks σ, B ⊆ C := by
  simp only [mem_nonSingletonBlocks_iff, mem_blocks_relNeg_iff]
  refine ⟨fun ⟨h, hns⟩ ↦ ?_, fun ⟨hB, hns, hnsub⟩ ↦ ⟨Or.inr ⟨hB, hnsub⟩, hns⟩⟩
  rcases h with ⟨_, _, _, u, _, rfl⟩ | ⟨hB, hnsub⟩
  · exact False.elim (hns Set.subsingleton_singleton)
  · exact ⟨hB, hns, hnsub⟩

/-- Equivalently, non-singleton blocks of `relNeg π σ` are the blocks of `π` intersecting at least
two distinct blocks of `σ`. -/
theorem nonSingletonBlocks_relNeg_iff_exists_two_blocks (π σ : (Setoid.Partitions U)ᵒᵈ)
    {B : Set U} :
    B ∈ nonSingletonBlocks (relNeg π σ) ↔
      B ∈ blocks π ∧ ∃ C₁ ∈ blocks σ, ∃ C₂ ∈ blocks σ,
        C₁ ≠ C₂ ∧ (B ∩ C₁).Nonempty ∧ (B ∩ C₂).Nonempty := by
  rw [nonSingletonBlocks_relNeg_iff]
  refine ⟨fun ⟨hB, _, hnsub⟩ ↦ ?_, fun ⟨hB, C₁, hC₁, C₂, hC₂, hne, hne₁, hne₂⟩ ↦ ?_⟩
  · have hnot := (exists_mem_blocks_subset_iff hB).not.mp hnsub
    push Not at hnot
    obtain ⟨x, hxB, y, hyB, hxy⟩ := hnot
    obtain ⟨C₁, ⟨hC₁, hxC₁⟩, _⟩ := existsUnique_mem_blocks σ x
    obtain ⟨C₂, ⟨hC₂, hyC₂⟩, _⟩ := existsUnique_mem_blocks σ y
    exact ⟨hB, C₁, hC₁, C₂, hC₂, fun hEq ↦
      hxy ((toSetoid_r_iff σ x y).mpr ⟨C₁, hC₁, hxC₁, hEq ▸ hyC₂⟩),
      ⟨x, hxB, hxC₁⟩, ⟨y, hyB, hyC₂⟩⟩
  · obtain ⟨x, hxB, hxC₁⟩ := hne₁
    obtain ⟨y, hyB, hyC₂⟩ := hne₂
    refine ⟨hB, fun hsub ↦ hne (eq_of_mem_blocks hC₁ hxC₁ hC₂ (hsub hxB hyB ▸ hyC₂)),
      fun ⟨C, hC, hBC⟩ ↦ hne ((eq_of_mem_blocks hC₁ hxC₁ hC (hBC hxB)).trans
        (eq_of_mem_blocks hC (hBC hyB) hC₂ hyC₂))⟩

/-- Non-singleton blocks of the double `π`-negation `relNeg π (relNeg π σ)` are precisely the
non-singleton blocks of `π` that are contained in some block of `σ`. -/
theorem nonSingletonBlocks_double_relNeg_iff (π σ : (Setoid.Partitions U)ᵒᵈ) {B : Set U} :
    B ∈ nonSingletonBlocks (relNeg π (relNeg π σ)) ↔
      B ∈ blocks π ∧ ¬ B.Subsingleton ∧ ∃ C ∈ blocks σ, B ⊆ C := by
  rw [nonSingletonBlocks_relNeg_iff]
  refine ⟨fun ⟨hB, hns, hnsub⟩ ↦ ⟨hB, hns, ?_⟩, fun ⟨hB, hns, hsub⟩ ↦ ⟨hB, hns, ?_⟩⟩
  · by_contra hnot
    exact hnsub ⟨B, (mem_blocks_relNeg_iff π σ).mpr (Or.inr ⟨hB, hnot⟩), Set.Subset.rfl⟩
  · rintro ⟨D, hD, hBD⟩
    rcases (mem_blocks_relNeg_iff π σ).mp hD with ⟨_, _, _, u, _, rfl⟩ | ⟨hDπ, hnot⟩
    · exact hns (Set.subsingleton_singleton.anti hBD)
    · obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hB
      exact hnot ((eq_of_mem_blocks hB hu hDπ (hBD hu)) ▸ hsub)

/-- Every partition `σ` is refined by its double `π`-negation `relNeg π (relNeg π σ)`. -/
theorem le_double_relNeg (π σ : (Setoid.Partitions U)ᵒᵈ) : σ ≤ relNeg π (relNeg π σ) := by
  rw [le_iff_blocks_subset]
  intro D hD
  rcases (mem_blocks_relNeg_iff π (relNeg π σ)).mp hD with
    ⟨_, _, _, u, _, rfl⟩ | ⟨hDπ, hnsub⟩
  · obtain ⟨C, ⟨hC, huC⟩, _⟩ := existsUnique_mem_blocks σ u
    exact ⟨C, hC, Set.singleton_subset_iff.mpr huC⟩
  · by_cases hsub : ∃ C ∈ blocks σ, D ⊆ C
    · exact hsub
    · exact False.elim (hnsub ⟨D, (mem_blocks_relNeg_iff π σ).mpr (Or.inr ⟨hDπ, hsub⟩),
        Set.Subset.rfl⟩)

/-- `partImp σ (relNeg π (relNeg π σ)) = ⊤`. -/
@[simp]
theorem partImp_double_relNeg_eq_top (π σ : (Setoid.Partitions U)ᵒᵈ) :
    partImp σ (relNeg π (relNeg π σ)) = ⊤ := partImp_eq_top_iff.mpr (le_double_relNeg π σ)

/-- `σ ⊔ π ≤ relNeg π (relNeg π σ)`. -/
theorem sup_le_double_relNeg (π σ : (Setoid.Partitions U)ᵒᵈ) :
    σ ⊔ π ≤ relNeg π (relNeg π σ) := sup_le (le_double_relNeg π σ) (le_relNeg π (relNeg π σ))

/-- Universal property of double `π`-negation as the `π`-closure operator inside `BooleanCore π`:
for any `π`-regular partition `τ`, `relNeg π (relNeg π σ) ≤ τ` if and only if `σ ≤ τ`. -/
theorem double_relNeg_le_iff_of_isPiRegular {π σ τ : (Setoid.Partitions U)ᵒᵈ}
    (hτ : IsPiRegular π τ) :
    relNeg π (relNeg π σ) ≤ τ ↔ σ ≤ τ := by
  refine ⟨fun hle ↦ (le_double_relNeg π σ).trans hle, fun hle ↦ ?_⟩
  have hb₁ := isBlockwiseDiscreteRel_def π (relNeg π (relNeg π σ)) ▸
    isBlockwiseDiscreteRel_relNeg π (relNeg π σ)
  have hb₂ := isBlockwiseDiscreteRel_def π τ ▸
    isPiRegular_iff_isBlockwiseDiscreteRel.mp hτ
  rw [le_iff_blocks_subset]
  intro D hD
  obtain ⟨u, huD⟩ := nonempty_of_mem_blocks hD
  obtain ⟨B, hB, hDB⟩ := le_iff_blocks_subset.mp hb₂.1 D hD
  have huB : u ∈ B := hDB huD
  rcases hb₁.2 B hB with hdisc₁ | hB₁
  · rcases (relNeg_relNeg_block_iff π σ hB).mp hdisc₁ with hsub | hnsub
    · exact ⟨{u}, isDiscretizedIn_iff.mp hdisc₁ u huB, (hsub.eq_singleton_of_mem huB) ▸ hDB⟩
    · have hdisc₂ : IsDiscretizedIn τ B :=
        (hb₂.2 B hB).resolve_right fun hBτ ↦ hnsub (le_iff_blocks_subset.mp hle B hBτ)
      have hDu : D = {u} := eq_of_mem_blocks hD huD
        (isDiscretizedIn_iff.mp hdisc₂ u huB) (Set.mem_singleton u)
      exact ⟨{u}, isDiscretizedIn_iff.mp hdisc₁ u huB, hDu.le⟩
  · exact ⟨B, hB₁, hDB⟩

/-- `π ≤ σ ⊔ relNeg π σ`. -/
theorem le_sup_relNeg (π σ : (Setoid.Partitions U)ᵒᵈ) : π ≤ σ ⊔ relNeg π σ :=
  le_sup_of_le_right (le_relNeg π σ)

/-- `σ ⊔ π ≤ σ ⊔ relNeg π σ`. -/
theorem sup_le_sup_relNeg (π σ : (Setoid.Partitions U)ᵒᵈ) : σ ⊔ π ≤ σ ⊔ relNeg π σ :=
  sup_le_sup_left (le_relNeg π σ) σ

/-- Every non-singleton block `D ∈ nonSingletonBlocks (σ ⊔ relNeg π σ)` is a strict subset `D ⊂ B`
of its ambient block `B ∈ blocks π`. -/
theorem blocks_sup_relNeg_strict_ssubset (π σ : (Setoid.Partitions U)ᵒᵈ) {D : Set U}
    (hD : D ∈ nonSingletonBlocks (σ ⊔ relNeg π σ)) : ∃ B ∈ blocks π, D ⊂ B := by
  obtain ⟨hDsup, hDns⟩ := mem_nonSingletonBlocks_iff.mp hD
  obtain ⟨B, hB, hDB⟩ := le_iff_blocks_subset.mp (le_sup_relNeg π σ) D hDsup
  refine ⟨B, hB, ssubset_of_subset_of_ne hDB fun hEq ↦ ?_⟩
  subst hEq
  obtain ⟨C, hC, E, hE, hDE, _⟩ := (mem_blocks_sup_iff σ (relNeg π σ)).mp hDsup
  rcases (mem_blocks_relNeg_iff π σ).mp hE with ⟨_, _, _, u, _, rfl⟩ | ⟨hEπ, hnsub⟩
  · exact hDns (Set.subsingleton_singleton.anti (hDE ▸ Set.inter_subset_right))
  · obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hB
    exact hnsub ⟨C, hC, (eq_of_mem_blocks hB hu hEπ ((hDE ▸ Set.inter_subset_right) hu)) ▸
      (hDE ▸ Set.inter_subset_left)⟩

/-- `relNeg π (σ ⊔ relNeg π σ) = π`. -/
@[simp]
theorem relNeg_sup_relNeg_eq_self (π σ : (Setoid.Partitions U)ᵒᵈ) :
    relNeg π (σ ⊔ relNeg π σ) = π := by
  apply partition_ext; ext D; rw [mem_blocks_relNeg_iff]
  refine ⟨fun h ↦ ?_, fun hD ↦ ?_⟩
  · rcases h with ⟨B, hB, ⟨E, hE, hBE⟩, u, hu, rfl⟩ | ⟨hDπ, _⟩
    · by_cases hsub : B.Subsingleton
      · rwa [← hsub.eq_singleton_of_mem hu]
      · exfalso
        obtain ⟨B', hB', hEB'⟩ := blocks_sup_relNeg_strict_ssubset π σ
          (mem_nonSingletonBlocks_iff.mpr ⟨hE, fun hEsub ↦ hsub (hEsub.anti hBE)⟩)
        exact hEB'.not_subset ((eq_of_mem_blocks hB hu hB' (hEB'.1 (hBE hu))) ▸ hBE)
    · exact hDπ
  · by_cases hsub : D.Subsingleton
    · obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hD
      obtain ⟨E, ⟨hE, huE⟩, _⟩ := existsUnique_mem_blocks (σ ⊔ relNeg π σ) u
      exact Or.inl ⟨D, hD, ⟨E, hE, (hsub.eq_singleton_of_mem hu).symm ▸
        Set.singleton_subset_iff.mpr huE⟩, u, hu, hsub.eq_singleton_of_mem hu⟩
    · refine Or.inr ⟨hD, fun ⟨E, hE, hDE⟩ ↦ ?_⟩
      obtain ⟨B', hB', hEB'⟩ := blocks_sup_relNeg_strict_ssubset π σ
        (mem_nonSingletonBlocks_iff.mpr ⟨hE, fun hEsub ↦ hsub (hEsub.anti hDE)⟩)
      obtain ⟨u, hu⟩ := nonempty_of_mem_blocks hD
      exact hEB'.not_subset ((eq_of_mem_blocks hD hu hB' (hEB'.1 (hDE hu))) ▸ hDE)

/-- `π`-density of excluded middle in `⊤`: `relNeg π (relNeg π (σ ⊔ relNeg π σ)) = ⊤`. -/
theorem double_relNeg_sup_relNeg_eq_top (π σ : (Setoid.Partitions U)ᵒᵈ) :
    relNeg π (relNeg π (σ ⊔ relNeg π σ)) = ⊤ := by
  rw [relNeg_sup_relNeg_eq_self, relNeg_self]

/-- Counterexample on `Fin 3` showing that the excluded-middle partition `σ ⊔ relNeg π σ` is in
general neither equal to `⊤` nor a member of `BooleanCore π` (`¬ IsPiRegular π (σ ⊔ relNeg π σ)`).
-/
theorem exists_sup_relNeg_ne_top_and_not_isPiRegular :
    ∃ (π σ : (Setoid.Partitions (Fin 3))ᵒᵈ),
      σ ⊔ relNeg π σ ≠ ⊤ ∧ ¬ IsPiRegular π (σ ⊔ relNeg π σ) := by
  let σ : (Setoid.Partitions (Fin 3))ᵒᵈ := ofSetoid (Setoid.ker fun x : Fin 3 ↦ x = 2)
  have hrel02 : ¬ toSetoid σ 0 2 := by
    rw [toSetoid_ofSetoid]; change ¬ ((0 = (2 : Fin 3)) = (2 = (2 : Fin 3))); decide
  have hrel01 : toSetoid σ 0 1 := by
    rw [toSetoid_ofSetoid]; change (0 = (2 : Fin 3)) = (1 = (2 : Fin 3)); decide
  have hσ_ne_bot : σ ≠ ⊥ := fun hbot ↦
    hrel02 (hbot ▸ (toSetoid_bot_r 0 2).mpr trivial)
  have hσ_ne_top : σ ≠ ⊤ := fun htop ↦
    absurd ((toSetoid_top_r 0 1).mp (htop ▸ hrel01)) (by decide)
  have hrn_bot : relNeg (⊥ : (Setoid.Partitions (Fin 3))ᵒᵈ) σ = ⊥ := by
    rw [relNeg_def, ← absNeg_def]
    exact absNeg_of_ne_bot hσ_ne_bot
  refine ⟨⊥, σ, ?_, ?_⟩
  · rw [hrn_bot, sup_bot_eq]
    exact hσ_ne_top
  · rw [hrn_bot, sup_bot_eq, isPiRegular_bot_iff]
    rintro (hbot | htop)
    · exact hσ_ne_bot hbot
    · exact hσ_ne_top htop

/-- Counterexample on `Fin 3` showing that `σ ⊔ relNeg π σ ≠ ⊤` in general. -/
theorem exists_sup_relNeg_ne_top :
    ∃ (π σ : (Setoid.Partitions (Fin 3))ᵒᵈ), σ ⊔ relNeg π σ ≠ ⊤ :=
  let ⟨π, σ, hne, _⟩ := exists_sup_relNeg_ne_top_and_not_isPiRegular
  ⟨π, σ, hne⟩

/-- Meet decomposition `σ ⊔ π = (σ ⊔ relNeg π σ) ⊓ relNeg π (relNeg π σ)`. -/
theorem sup_eq_inf_sup_relNeg_double_relNeg (π σ : (Setoid.Partitions U)ᵒᵈ) :
    σ ⊔ π = (σ ⊔ relNeg π σ) ⊓ relNeg π (relNeg π σ) := by
  apply le_antisymm (le_inf (sup_le_sup_relNeg π σ) (sup_le_double_relNeg π σ))
  rw [le_iff_toSetoid_le]; intro x y hxy
  rw [toSetoid_sup, Setoid.inf_iff_and] at hxy
  obtain ⟨hσ, hπ⟩ := hxy
  rw [toSetoid_inf]
  by_cases heq : x = y
  · exact heq ▸ (toSetoid (σ ⊔ relNeg π σ) ⊔ toSetoid (relNeg π (relNeg π σ))).refl' x
  · obtain ⟨B, hB, hxB, hyB⟩ := (toSetoid_r_iff π x y).mp hπ
    by_cases hsub : ∃ C ∈ blocks σ, B ⊆ C
    · apply Setoid.le_def.mp le_sup_right
      refine (toSetoid_r_iff (relNeg π (relNeg π σ)) x y).mpr
        ⟨B, (mem_blocks_relNeg_iff π (relNeg π σ)).mpr (Or.inr ⟨hB, ?_⟩), hxB, hyB⟩
      rintro ⟨D, hD, hBD⟩
      have hEq : D = {x} := eq_of_mem_blocks hD (hBD hxB)
        (isDiscretizedIn_iff.mp ((relNeg_discretizes_iff π σ hB).mpr hsub) x hxB)
        (Set.mem_singleton x)
      exact heq (Set.mem_singleton_iff.mp (hEq ▸ hBD hyB)).symm
    · apply Setoid.le_def.mp le_sup_left
      rw [toSetoid_sup, Setoid.inf_iff_and]
      exact ⟨hσ, (toSetoid_r_iff (relNeg π σ) x y).mpr
        ⟨B, (mem_blocks_relNeg_iff π σ).mpr (Or.inr ⟨hB, hsub⟩), hxB, hyB⟩⟩

end Papers.arxiv_2007_05192
