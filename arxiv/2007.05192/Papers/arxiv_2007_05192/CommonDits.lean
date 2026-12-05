module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Negation and Implication
   in Partition Logic", arXiv:2007.05192 (v1), https://arxiv.org/abs/2007.05192. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2007_05192.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Atoms

/-!
# Common-Dits Theorem, Atomic Partitions, and Absolute Negation

Formalization under standard Lean axioms of the graph-complement bridge for equivalence relations,
the Common-Dits Theorem with its three-element witness construction, atomic (two-block) partitions
and their equivalence to lattice atoms `IsAtom`, and absolute negation `absNeg` in partition logic.

## Main declarations

- `equivRelGraph`, `connected_equivRelGraph_iff`, `connected_compl_equivRelGraph_of_ne_univ`,
  `equivRelSet_union_eq_univ_iff`, `dit_inter_eq_empty_iff`, `dit_inter_eq_empty_iff_eq_bot`:
  graph-complement connectivity for equivalence relations (citing Wilson 1972) and disjoint-ditset
  characterizations.
- `exists_common_dit_witness`, `common_dits`: the Common-Dits Theorem and its three-element witness
  construction.
- `IsAtomicPartition`, `isAtomicPartition_iff_isAtom`, `common_dits_of_isAtomicPartition`,
  `common_dits_of_isAtom`: two-block atomic partitions, equivalence with `IsAtom` in
  `(Setoid.Partitions U)ᵒᵈ`, and the atomic-partition corollary of the Common-Dits Theorem.
- `absNeg_of_ne_bot`, `dit_absNeg_of_ne_bot`, `absNeg_bot`, `absNeg_eq_ite`: behavior of absolute
  negation `¬ σ := σ ⇒ 0`.

## Source correspondence

- `Negation-implicationInPartitionLogic2.tex` (`arXiv:2007.05192v1`):
  - Section 3 (lines 246–329, Figure 1): graph-complement connectivity, Common-Dits Theorem,
    atomic partitions, and absolute negation `absNeg`.
-/

public section

namespace Papers.arxiv_2007_05192

universe u

variable {U : Type u}

/-- Simple graph on `U` whose edges are distinct pairs `(u, v) ∈ E` for an equivalence relation
`E : Set (U × U)`. -/
def equivRelGraph {E : Set (U × U)} (hE : IsEquivRelSet E) : SimpleGraph U where
  Adj u v := u ≠ v ∧ (u, v) ∈ E
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (isEquivRelSet_iff.mp hE).2.1 _ _ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `equivRelGraph`. -/
@[simp, grind =]
theorem equivRelGraph_adj_iff {E : Set (U × U)} (hE : IsEquivRelSet E) (u v : U) :
    (equivRelGraph hE).Adj u v ↔ u ≠ v ∧ (u, v) ∈ E :=
  Iff.rfl

/-- Two vertices are reachable in `equivRelGraph hE` if and only if `(u, v) ∈ E`. -/
theorem reachable_equivRelGraph_iff {E : Set (U × U)} (hE : IsEquivRelSet E) (u v : U) :
    (equivRelGraph hE).Reachable u v ↔ (u, v) ∈ E := by
  refine ⟨fun h ↦ ?_, fun huv ↦ ?_⟩
  · obtain ⟨p⟩ := h
    induction p with
    | nil => exact (isEquivRelSet_iff.mp hE).1 _
    | cons hxy _ ih => exact (isEquivRelSet_iff.mp hE).2.2 _ _ _ hxy.2 ih
  · by_cases hne : u = v
    · exact hne ▸ SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable ⟨hne, huv⟩

/-- On a nonempty universe `U`, `equivRelGraph hE` is connected if and only if `E = Set.univ`. -/
theorem connected_equivRelGraph_iff [Nonempty U] {E : Set (U × U)} (hE : IsEquivRelSet E) :
    (equivRelGraph hE).Connected ↔ E = Set.univ := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨fun ⟨u₀, hu₀⟩ ↦ Set.eq_univ_of_forall fun ⟨u, v⟩ ↦ ?_, fun hUniv ↦ ?_⟩
  · have hu : (u₀, u) ∈ E := (reachable_equivRelGraph_iff hE u₀ u).mp (hu₀ u)
    have hv : (u₀, v) ∈ E := (reachable_equivRelGraph_iff hE u₀ v).mp (hu₀ v)
    have hE' := isEquivRelSet_iff.mp hE
    exact hE'.2.2 u u₀ v (hE'.2.1 u₀ u hu) hv
  · obtain ⟨u₀⟩ := ‹Nonempty U›
    exact ⟨u₀, fun v ↦ (reachable_equivRelGraph_iff hE u₀ v).mpr (hUniv ▸ Set.mem_univ _)⟩

/-- For any non-universal equivalence relation `E ≠ Set.univ` on a nonempty universe `U`, the
complement graph `(equivRelGraph hE)ᶜ` is connected (via `SimpleGraph.connected_or_connected_compl`,
Wilson 1972, p. 30). -/
theorem connected_compl_equivRelGraph_of_ne_univ [Nonempty U] {E : Set (U × U)}
    (hE : IsEquivRelSet E) (hE_ne : E ≠ Set.univ) :
    (equivRelGraph hE)ᶜ.Connected :=
  (SimpleGraph.connected_or_connected_compl (G := equivRelGraph hE)).resolve_left
    ((connected_equivRelGraph_iff hE).not.mpr hE_ne)

/-- If the union of two equivalence relations on `U` is `U × U`, then at least one of them is
`U × U`. -/
theorem equivRelSet_union_eq_univ_iff {E₁ E₂ : Set (U × U)}
    (hE₁ : IsEquivRelSet E₁) (hE₂ : IsEquivRelSet E₂) :
    E₁ ∪ E₂ = Set.univ ↔ E₁ = Set.univ ∨ E₂ = Set.univ := by
  refine ⟨fun huniv ↦ ?_, ?_⟩
  · by_cases hne : Nonempty U
    · by_cases h₁ : E₁ = Set.univ
      · exact Or.inl h₁
      · refine Or.inr ((connected_equivRelGraph_iff hE₂).mp ?_)
        have hconn₁ : (equivRelGraph hE₁)ᶜ.Connected :=
          connected_compl_equivRelGraph_of_ne_univ hE₁ h₁
        refine hconn₁.mono fun u v huv ↦ ?_
        rw [SimpleGraph.compl_adj, equivRelGraph_adj_iff] at huv
        rw [equivRelGraph_adj_iff]
        refine ⟨huv.1, ?_⟩
        have hmem : (u, v) ∈ E₁ ∪ E₂ := huniv ▸ Set.mem_univ (u, v)
        rcases hmem with hmem₁ | hmem₂
        · exact False.elim (huv.2 ⟨huv.1, hmem₁⟩)
        · exact hmem₂
    · exact Or.inl (Set.eq_univ_of_forall fun p ↦ False.elim (hne ⟨p.1⟩))
  · rintro (rfl | rfl) <;> simp

/-- Complementary form: two ditsets are disjoint if and only if at least one of them is empty. -/
theorem dit_inter_eq_empty_iff (σ π : (Setoid.Partitions U)ᵒᵈ) :
    dit σ ∩ dit π = ∅ ↔ dit σ = ∅ ∨ dit π = ∅ := by
  rw [dit_eq_compl_indit σ, dit_eq_compl_indit π, ← Set.compl_union, Set.compl_empty_iff,
    equivRelSet_union_eq_univ_iff (isEquivRelSet_indit σ) (isEquivRelSet_indit π),
    Set.compl_empty_iff, Set.compl_empty_iff]

/-- Two partitions have disjoint ditsets if and only if at least one of them is indiscrete `⊥`. -/
theorem dit_inter_eq_empty_iff_eq_bot (σ π : (Setoid.Partitions U)ᵒᵈ) :
    dit σ ∩ dit π = ∅ ↔ σ = ⊥ ∨ π = ⊥ := by
  rw [dit_inter_eq_empty_iff, eq_bot_iff_dit_eq_empty, eq_bot_iff_dit_eq_empty]

/-- Three-element witness construction for the Common-Dits Theorem: given two non-indiscrete
partitions `π` and `σ`, either some `σ`-distinction `(u, u')` is already a `π`-distinction, or else
there is a third element `u''` outside the `π`-block of `u` and `u'` such that `(u, u'')` or
`(u', u'')` lies in `dit π ∩ dit σ`. -/
theorem exists_common_dit_witness {π σ : (Setoid.Partitions U)ᵒᵈ}
    (hπ : (dit π).Nonempty) (hσ : (dit σ).Nonempty) :
    ∃ u u' : U, (u, u') ∈ dit σ ∧
      ((u, u') ∈ dit π ∨
        ∃ u'' : U, (u, u'') ∉ indit π ∧
          ((u, u'') ∈ dit π ∩ dit σ ∨ (u', u'') ∈ dit π ∩ dit σ)) := by
  obtain ⟨⟨u, u'⟩, huu'σ⟩ := hσ
  refine ⟨u, u', huu'σ, ?_⟩
  by_cases huu'π : (u, u') ∈ dit π
  · exact Or.inl huu'π
  · refine Or.inr ?_
    have huu'π_eq : toSetoid π u u' := by
      simpa [mem_dit_iff_not_toSetoid] using huu'π
    obtain ⟨⟨a, b⟩, habπ⟩ := hπ
    rw [mem_dit_iff_not_toSetoid] at habπ
    have hex : ∃ u'' : U, ¬ toSetoid π u u'' := by
      by_cases hua : toSetoid π u a
      · exact ⟨b, fun hub ↦ habπ ((toSetoid π).trans' ((toSetoid π).symm' hua) hub)⟩
      · exact ⟨a, hua⟩
    obtain ⟨u'', huu''π⟩ := hex
    have hu'u''π : ¬ toSetoid π u' u'' :=
      fun h ↦ huu''π ((toSetoid π).trans' huu'π_eq h)
    have huu'σ_neq : ¬ toSetoid σ u u' := (mem_dit_iff_not_toSetoid.mp huu'σ)
    refine ⟨u'', by simpa [mem_indit_iff_toSetoid] using huu''π, ?_⟩
    by_cases huu''σ : toSetoid σ u u''
    · refine Or.inr ⟨mem_dit_iff_not_toSetoid.mpr hu'u''π, mem_dit_iff_not_toSetoid.mpr ?_⟩
      exact fun hu'u''σ ↦ huu'σ_neq ((toSetoid σ).trans' huu''σ ((toSetoid σ).symm' hu'u''σ))
    · exact Or.inl ⟨mem_dit_iff_not_toSetoid.mpr huu''π, mem_dit_iff_not_toSetoid.mpr huu''σ⟩

/-- **Common-Dits Theorem**: any two nonempty ditsets overlap, i.e., share at least one
distinction. -/
theorem common_dits {π σ : (Setoid.Partitions U)ᵒᵈ}
    (hπ : (dit π).Nonempty) (hσ : (dit σ).Nonempty) :
    (dit π ∩ dit σ).Nonempty := by
  obtain ⟨u, u', huu'σ, hcase⟩ := exists_common_dit_witness hπ hσ
  rcases hcase with huu'π | ⟨u'', -, h1 | h2⟩
  · exact ⟨(u, u'), huu'π, huu'σ⟩
  · exact ⟨(u, u''), h1⟩
  · exact ⟨(u', u''), h2⟩

/-- A partition is *atomic* (a two-block partition) when its block set consists of exactly two
distinct blocks `B₁ ≠ B₂`. -/
def IsAtomicPartition (π : (Setoid.Partitions U)ᵒᵈ) : Prop :=
  ∃ B₁ B₂ : Set U, B₁ ≠ B₂ ∧ blocks π = {B₁, B₂}

/-- Definitional unfolding of `IsAtomicPartition`. -/
theorem isAtomicPartition_def (π : (Setoid.Partitions U)ᵒᵈ) :
    IsAtomicPartition π = (∃ B₁ B₂ : Set U, B₁ ≠ B₂ ∧ blocks π = {B₁, B₂}) :=
  (rfl)

/-- Characterization of `IsAtomicPartition`. -/
@[simp, grind =]
theorem isAtomicPartition_iff {π : (Setoid.Partitions U)ᵒᵈ} :
    IsAtomicPartition π ↔ ∃ B₁ B₂ : Set U, B₁ ≠ B₂ ∧ blocks π = {B₁, B₂} :=
  Iff.rfl

/-- Every atomic partition is distinct from the indiscrete partition `⊥`. -/
theorem IsAtomicPartition.ne_bot {π : (Setoid.Partitions U)ᵒᵈ} (hπ : IsAtomicPartition π) :
    π ≠ ⊥ := by
  rintro rfl
  obtain ⟨B₁, B₂, hne, hblocks⟩ := hπ
  have hB₁ : B₁ ∈ blocks (⊥ : (Setoid.Partitions U)ᵒᵈ) := by simp [hblocks]
  have hB₂ : B₂ ∈ blocks (⊥ : (Setoid.Partitions U)ᵒᵈ) := by simp [hblocks]
  exact hne (((mem_blocks_bot_iff.mp hB₁).1).trans (mem_blocks_bot_iff.mp hB₂).1.symm)

/-- Every atomic partition has a nonempty ditset. -/
theorem IsAtomicPartition.dit_nonempty {π : (Setoid.Partitions U)ᵒᵈ} (hπ : IsAtomicPartition π) :
    (dit π).Nonempty :=
  ne_bot_iff_dit_nonempty.mp hπ.ne_bot

/-- A partition is a two-block atomic partition `IsAtomicPartition π` if and only if it is a
lattice atom `IsAtom π` in the refinement lattice `(Setoid.Partitions U)ᵒᵈ`. -/
theorem isAtomicPartition_iff_isAtom {π : (Setoid.Partitions U)ᵒᵈ} :
    IsAtomicPartition π ↔ IsAtom π := by
  refine ⟨fun hπ ↦ ⟨hπ.ne_bot, fun τ hτ ↦ ?_⟩, fun hatom ↦ ?_⟩
  · obtain ⟨B₁, B₂, _, hblocks⟩ := hπ
    have hB₁ : B₁ ∈ blocks π := hblocks ▸ Set.mem_insert B₁ {B₂}
    have hB₂ : B₂ ∈ blocks π := hblocks ▸ Set.mem_insert_of_mem B₁ (Set.mem_singleton B₂)
    obtain ⟨C₁, hC₁, hBC₁⟩ := le_iff_blocks_subset.mp hτ.le B₁ hB₁
    obtain ⟨C₂, hC₂, hBC₂⟩ := le_iff_blocks_subset.mp hτ.le B₂ hB₂
    have hmem : ∀ x : U, x ∈ B₁ ∨ x ∈ B₂ := fun x ↦ by
      obtain ⟨B, ⟨hB, hxB⟩, _⟩ := existsUnique_mem_blocks π x
      rcases Set.mem_insert_iff.mp (hblocks ▸ hB) with rfl | hB'
      · exact Or.inl hxB
      · exact Or.inr (Set.mem_singleton_iff.mp hB' ▸ hxB)
    by_cases hCeq : C₁ = C₂
    · apply toSetoid_injective
      ext x y
      rw [toSetoid_bot_r, iff_true]
      have hxC₁ : x ∈ C₁ := (hmem x).elim (fun hx ↦ hBC₁ hx) (fun hx ↦ hCeq ▸ hBC₂ hx)
      have hyC₁ : y ∈ C₁ := (hmem y).elim (fun hy ↦ hBC₁ hy) (fun hy ↦ hCeq ▸ hBC₂ hy)
      exact (toSetoid_r_iff τ x y).mpr ⟨C₁, hC₁, hxC₁, hyC₁⟩
    · exfalso
      apply hτ.ne
      refine le_antisymm hτ.le (le_iff_toSetoid_le.mpr fun x y hxy ↦ ?_)
      obtain ⟨C, hC, hxC, hyC⟩ := (toSetoid_r_iff τ x y).mp hxy
      rcases hmem x with hx₁ | hx₂ <;> rcases hmem y with hy₁ | hy₂
      · exact (toSetoid_r_iff π x y).mpr ⟨B₁, hB₁, hx₁, hy₁⟩
      · have h₁ : C = C₁ := eq_of_mem_blocks hC hxC hC₁ (hBC₁ hx₁)
        have h₂ : C = C₂ := eq_of_mem_blocks hC hyC hC₂ (hBC₂ hy₂)
        exact False.elim (hCeq (h₁.symm.trans h₂))
      · have h₂ : C = C₂ := eq_of_mem_blocks hC hxC hC₂ (hBC₂ hx₂)
        have h₁ : C = C₁ := eq_of_mem_blocks hC hyC hC₁ (hBC₁ hy₁)
        exact False.elim (hCeq (h₁.symm.trans h₂))
      · exact (toSetoid_r_iff π x y).mpr ⟨B₂, hB₂, hx₂, hy₂⟩
  · classical
    obtain ⟨⟨u, v⟩, huv⟩ := ne_bot_iff_dit_nonempty.mp hatom.1
    rw [mem_dit_iff_not_toSetoid] at huv
    let r : Setoid U := Setoid.ker fun x : U ↦ decide (toSetoid π u x)
    let τ : (Setoid.Partitions U)ᵒᵈ := ofSetoid r
    have hτ_le : τ ≤ π := by
      rw [le_iff_toSetoid_le]
      intro x y hxy
      rw [toSetoid_ofSetoid]
      exact decide_eq_decide.mpr
        ⟨fun hux ↦ (toSetoid π).trans' hux hxy,
          fun huy ↦ (toSetoid π).trans' huy ((toSetoid π).symm' hxy)⟩
    have hτ_ne : τ ≠ ⊥ := by
      intro hbot
      have huv_τ : toSetoid τ u v := hbot ▸ (toSetoid_bot_r u v).mpr trivial
      rw [toSetoid_ofSetoid] at huv_τ
      exact huv ((decide_eq_decide.mp huv_τ).mp ((toSetoid π).refl' u))
    have hτ_eq : τ = π := (hatom.le_iff.mp hτ_le).resolve_left hτ_ne
    let B₁ : Set U := {x : U | toSetoid π x u}
    let B₂ : Set U := {x : U | ¬ toSetoid π x u}
    have hne : B₁ ≠ B₂ := fun hEq ↦ by
      have hu₁ : u ∈ B₁ := (toSetoid π).refl' u
      exact (hEq ▸ hu₁ : u ∈ B₂) ((toSetoid π).refl' u)
    refine ⟨B₁, B₂, hne, hτ_eq ▸ ?_⟩
    ext B
    rw [mem_blocks_iff_exists_toSetoid]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, ?_⟩
    · subst hy
      by_cases huy : toSetoid π u y
      · left
        ext x
        change toSetoid τ x y ↔ toSetoid π x u
        rw [toSetoid_ofSetoid]
        change (decide (toSetoid π u x) = decide (toSetoid π u y)) ↔ toSetoid π x u
        rw [decide_eq_true huy, decide_eq_true_iff]
        exact ⟨fun h ↦ (toSetoid π).symm' h, fun h ↦ (toSetoid π).symm' h⟩
      · right
        rw [Set.mem_singleton_iff]
        ext x
        change toSetoid τ x y ↔ ¬ toSetoid π x u
        rw [toSetoid_ofSetoid]
        change (decide (toSetoid π u x) = decide (toSetoid π u y)) ↔ ¬ toSetoid π x u
        rw [decide_eq_false huy, decide_eq_false_iff_not]
        exact ⟨fun h hxu ↦ h ((toSetoid π).symm' hxu), fun h hux ↦ h ((toSetoid π).symm' hux)⟩
    · rintro (rfl | hB₂)
      · refine ⟨u, ?_⟩
        ext x
        change toSetoid π x u ↔ toSetoid τ x u
        rw [toSetoid_ofSetoid]
        change toSetoid π x u ↔ (decide (toSetoid π u x) = decide (toSetoid π u u))
        rw [decide_eq_true ((toSetoid π).refl' u), decide_eq_true_iff]
        exact ⟨fun h ↦ (toSetoid π).symm' h, fun h ↦ (toSetoid π).symm' h⟩
      · rw [Set.mem_singleton_iff] at hB₂
        subst hB₂
        refine ⟨v, ?_⟩
        ext x
        change ¬ toSetoid π x u ↔ toSetoid τ x v
        rw [toSetoid_ofSetoid]
        change ¬ toSetoid π x u ↔ (decide (toSetoid π u x) = decide (toSetoid π u v))
        rw [decide_eq_false huv, decide_eq_false_iff_not]
        exact ⟨fun h hux ↦ h ((toSetoid π).symm' hux), fun h hxu ↦ h ((toSetoid π).symm' hxu)⟩

/-- Corollary of the Common-Dits Theorem: any two atomic (two-block) partitions share at least
one distinguished pair of elements. -/
theorem common_dits_of_isAtomicPartition {π σ : (Setoid.Partitions U)ᵒᵈ}
    (hπ : IsAtomicPartition π) (hσ : IsAtomicPartition σ) :
    (dit π ∩ dit σ).Nonempty :=
  common_dits hπ.dit_nonempty hσ.dit_nonempty

/-- Lattice-atom form of the atomic-partition Common-Dits corollary: any two atoms `π, σ` in
`(Setoid.Partitions U)ᵒᵈ` share at least one distinguished pair of elements. -/
theorem common_dits_of_isAtom {π σ : (Setoid.Partitions U)ᵒᵈ}
    (hπ : IsAtom π) (hσ : IsAtom σ) :
    (dit π ∩ dit σ).Nonempty :=
  common_dits_of_isAtomicPartition (isAtomicPartition_iff_isAtom.mpr hπ)
    (isAtomicPartition_iff_isAtom.mpr hσ)

/-- For any non-indiscrete partition `σ ≠ ⊥`, its absolute negation `¬ σ := σ ⇒ 0` collapses to
the indiscrete partition `⊥`. -/
theorem absNeg_of_ne_bot {σ : (Setoid.Partitions U)ᵒᵈ} (hσ : σ ≠ ⊥) :
    absNeg σ = ⊥ := by
  have hnsub : ¬ ∃ C ∈ blocks σ, (Set.univ : Set U) ⊆ C := by
    rintro ⟨C, hC, hUnivC⟩
    have hCeq : C = Set.univ := Set.univ_subset_iff.mp hUnivC
    apply hσ
    apply toSetoid_injective
    ext x y
    rw [toSetoid_bot_r, iff_true]
    exact (toSetoid_r_iff σ x y).mpr ⟨C, hC, hCeq ▸ Set.mem_univ x, hCeq ▸ Set.mem_univ y⟩
  apply partition_ext
  ext D
  rw [absNeg_def, mem_blocks_partImp_iff]
  refine ⟨?_, fun hD ↦ Or.inr ⟨hD, fun ⟨C, hC, hDC⟩ ↦ hnsub ⟨C, hC, ?_⟩⟩⟩
  · rintro (⟨B, hB, ⟨C, hC, hBC⟩, _⟩ | ⟨hD, _⟩)
    · exact False.elim (hnsub ⟨C, hC, (mem_blocks_bot_iff.mp hB).1 ▸ hBC⟩)
    · exact hD
  · exact (mem_blocks_bot_iff.mp hD).1 ▸ hDC

/-- For any `σ ≠ ⊥`, `dit (absNeg σ) = ∅`. -/
theorem dit_absNeg_of_ne_bot {σ : (Setoid.Partitions U)ᵒᵈ} (hσ : σ ≠ ⊥) :
    dit (absNeg σ) = ∅ := by
  rw [absNeg_of_ne_bot hσ, dit_bot]

/-- The absolute negation of the indiscrete partition `⊥` is the discrete partition `⊤`. -/
@[simp]
theorem absNeg_bot : absNeg (⊥ : (Setoid.Partitions U)ᵒᵈ) = ⊤ := by
  rw [absNeg_def, bot_partImp]

/-- Piecewise formula for absolute negation: `¬ σ = ⊤` when `σ = ⊥`, and `¬ σ = ⊥` otherwise. -/
theorem absNeg_eq_ite (σ : (Setoid.Partitions U)ᵒᵈ) :
    absNeg σ = @ite _ (σ = ⊥) (Classical.propDecidable _) ⊤ ⊥ := by
  by_cases hσ : σ = ⊥
  · simp [hσ, absNeg_bot]
  · simp [hσ, absNeg_of_ne_bot hσ]

end Papers.arxiv_2007_05192
