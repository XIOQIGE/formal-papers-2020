module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Part2_GeneralisedConnectives
import Papers.arxiv_2012_01102.Part1_Examples

/-!
# Section 9: Symmetries of `G₄` and `P₄`, Orbit Counts, and the Packaging Problem

Continuation of `Part2_GeneralisedConnectives` formalizing the remaining Section 9 results of
Acclavio, Horne, and Straßburger (2022), *An Analytic Propositional Proof System on Graphs*:
- Permutation action on `SetPartitionFin n` and symmetry groups `symGroupG4`, `symGroupG4Dual`
  of order `8` (`|S₄| / |symGroupG4| = 3` non-isomorphic instances of `G₄`, forming 3 dual
  pairs), and non-permutability of `Ḡ₄` from `G₄`;
- Symmetry group `symGroupP4` of `pathGraph 4` of order `2` (`{1, fin4RevPerm}`), yielding
  `|S₄| / |symGroupP4| = 12` distinct `P₄`-connectives forming 6 dual pairs, together with
  self-duality `(pathGraph 4)ᶜ ≃g pathGraph 4` (`dual_P4Graph_iso`);
- The packaging problem in `MLLgen` (`packaging_problem_MLLgen`): `⊢_{MLLgen} Ḡ₄(ā, b̄, c̄, d̄),
  G₄(a, b, c, d)` is unprovable, in contrast with initial coherence `⊢_{GS} P₄ ⊸ P₄` in `GS`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### 1. Permutation action on finite set partitions -/

/-- Image of a set partition `p : SetPartitionFin n` under a permutation
`σ : Equiv.Perm (Fin n)`. -/
@[expose] public def permPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : SetPartitionFin n) :
    SetPartitionFin n where
  parts := p.parts.map (Equiv.finsetCongr σ).toEmbedding
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hA hB
    rcases hA with ⟨A₀, hA₀, rfl⟩
    rcases hB with ⟨B₀, hB₀, rfl⟩
    have hne : A₀ ≠ B₀ := fun h ↦ hAB (h ▸ rfl)
    have hdisj : Disjoint A₀ B₀ := p.disjoint hA₀ hB₀ hne
    change Disjoint ((Equiv.finsetCongr σ) A₀) ((Equiv.finsetCongr σ) B₀)
    rw [Finset.disjoint_left] at hdisj ⊢
    intro x hxA hxB
    simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.coe_toEmbedding] at hxA hxB
    rcases hxA with ⟨a, ha, rfl⟩
    rcases hxB with ⟨b, hb, hba⟩
    have hab : a = b := σ.injective hba.symm
    exact hdisj ha (hab ▸ hb)
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply,
      id_eq, Finset.mem_univ, iff_true]
    have hx : σ.symm x ∈ p.parts.sup id := by rw [p.sup_parts]; exact Finset.mem_univ _
    rcases Finset.mem_sup.mp hx with ⟨A, hA, hmem⟩
    exact ⟨A.map σ.toEmbedding, ⟨A, hA, rfl⟩, Finset.mem_map.mpr ⟨σ.symm x, hmem,
      σ.apply_symm_apply x⟩⟩
  bot_notMem := by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, not_exists, not_and]
    intro A hA hbot
    apply p.bot_notMem
    have hA0 : A = ⊥ := by
      ext x
      simp only [Finset.bot_eq_empty, Finset.notMem_empty, iff_false]
      intro hx
      have : σ x ∈ A.map σ.toEmbedding := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hbot] at this
      exact Finset.notMem_empty (σ x) this
    exact hA0 ▸ hA

@[simp] public theorem permPartition_parts {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : SetPartitionFin n) :
    (permPartition σ p).parts = p.parts.map (Equiv.finsetCongr σ).toEmbedding := rfl

public theorem permPartition_parts_card {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : SetPartitionFin n) :
    (permPartition σ p).parts.card = p.parts.card := by
  rw [permPartition_parts, Finset.card_map]

@[simp] public theorem permPartition_one {n : ℕ} (p : SetPartitionFin n) :
    permPartition (1 : Equiv.Perm (Fin n)) p = p := by
  ext A
  simp only [permPartition_parts, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hEq : B.map (1 : Equiv.Perm (Fin n)).toEmbedding = B := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]
    rwa [hEq]
  · intro hA
    refine ⟨A, hA, ?_⟩
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]

public theorem permPartition_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (p : SetPartitionFin n) :
    permPartition (σ * τ) p = permPartition σ (permPartition τ p) := by
  ext A
  simp only [permPartition_parts, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨B.map τ.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩
    rw [Finset.map_map]
    rfl
  · rintro ⟨C, ⟨B, hB, rfl⟩, rfl⟩
    refine ⟨B, hB, ?_⟩
    rw [Finset.map_map]
    rfl

/-- Bijection on `SetPartitionFin n` induced by a permutation `σ : Equiv.Perm (Fin n)`. -/
@[expose] public def permPartitionEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SetPartitionFin n ≃ SetPartitionFin n where
  toFun := permPartition σ
  invFun := permPartition σ⁻¹
  left_inv p := by rw [← permPartition_mul, inv_mul_cancel, permPartition_one]
  right_inv p := by rw [← permPartition_mul, mul_inv_cancel, permPartition_one]

/-- Image of a finite set of partitions `P` under a permutation `σ : Equiv.Perm (Fin n)`. -/
@[expose] public def permPartitionSet {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : Finset (SetPartitionFin n)) : Finset (SetPartitionFin n) :=
  P.map (permPartitionEquiv σ).toEmbedding

@[simp] public theorem mem_permPartitionSet {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : Finset (SetPartitionFin n)) (q : SetPartitionFin n) :
    q ∈ permPartitionSet σ P ↔ ∃ p ∈ P, permPartition σ p = q := by
  simp only [permPartitionSet, Finset.mem_map, Equiv.coe_toEmbedding]
  rfl

@[simp] public theorem permPartitionSet_one {n : ℕ} (P : Finset (SetPartitionFin n)) :
    permPartitionSet (1 : Equiv.Perm (Fin n)) P = P := by
  ext q
  simp only [mem_permPartitionSet, permPartition_one]
  exact ⟨fun ⟨p, hp, h⟩ ↦ h ▸ hp, fun hq ↦ ⟨q, hq, rfl⟩⟩

public theorem permPartitionSet_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (P : Finset (SetPartitionFin n)) :
    permPartitionSet (σ * τ) P = permPartitionSet σ (permPartitionSet τ P) := by
  ext q
  simp only [mem_permPartitionSet]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨permPartition τ p, ⟨p, hp, rfl⟩, (permPartition_mul σ τ p).symm⟩
  · rintro ⟨r, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, permPartition_mul σ τ p⟩

/-! ### 2. Symmetry groups of `G₄` and `Ḡ₄` (order `8`, `3` non-isomorphic instances) -/

/-- Symmetry group `𝔖(G₄)` of permutations stabilizing `G4Partitions`. -/
public def symGroupG4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | permPartitionSet σ G4Partitions = G4Partitions}
  one_mem' := permPartitionSet_one G4Partitions
  mul_mem' {σ τ} hσ hτ := by
    change permPartitionSet (σ * τ) G4Partitions = G4Partitions
    rw [permPartitionSet_mul, hτ, hσ]
  inv_mem' {σ} hσ := by
    change permPartitionSet σ⁻¹ G4Partitions = G4Partitions
    calc permPartitionSet σ⁻¹ G4Partitions
        = permPartitionSet σ⁻¹ (permPartitionSet σ G4Partitions) := by rw [hσ]
      _ = permPartitionSet (σ⁻¹ * σ) G4Partitions := (permPartitionSet_mul σ⁻¹ σ G4Partitions).symm
      _ = G4Partitions := by rw [inv_mul_cancel, permPartitionSet_one]

/-- Symmetry group `𝔖(Ḡ₄)` of permutations stabilizing `G4DualPartitions`. -/
public def symGroupG4Dual : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | permPartitionSet σ G4DualPartitions = G4DualPartitions}
  one_mem' := permPartitionSet_one G4DualPartitions
  mul_mem' {σ τ} hσ hτ := by
    change permPartitionSet (σ * τ) G4DualPartitions = G4DualPartitions
    rw [permPartitionSet_mul, hτ, hσ]
  inv_mem' {σ} hσ := by
    change permPartitionSet σ⁻¹ G4DualPartitions = G4DualPartitions
    calc permPartitionSet σ⁻¹ G4DualPartitions
        = permPartitionSet σ⁻¹ (permPartitionSet σ G4DualPartitions) := by rw [hσ]
      _ = permPartitionSet (σ⁻¹ * σ) G4DualPartitions :=
          (permPartitionSet_mul σ⁻¹ σ G4DualPartitions).symm
      _ = G4DualPartitions := by rw [inv_mul_cancel, permPartitionSet_one]

private def d4Elem (k : Fin 4) (r : Bool) : Equiv.Perm (Fin 4) where
  toFun i := if r then k - i else k + i
  invFun i := if r then k - i else i - k
  left_inv i := by fin_cases k <;> cases r <;> fin_cases i <;> rfl
  right_inv i := by fin_cases k <;> cases r <;> fin_cases i <;> rfl

private theorem d4Elem_apply_zero (k : Fin 4) (r : Bool) : d4Elem k r 0 = k := by
  fin_cases k <;> cases r <;> rfl

private theorem d4Elem_apply_one (k : Fin 4) (r : Bool) :
    d4Elem k r 1 = if r then k + 3 else k + 1 := by
  fin_cases k <;> cases r <;> rfl

private theorem fin4_perm_pair_image (σ : Equiv.Perm (Fin 4)) (a b : Fin 4) :
    ({a, b} : Finset (Fin 4)).map σ.toEmbedding = {σ a, σ b} := by
  ext x
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr rfl, rfl⟩

private theorem fin4_perm_singleton_image (σ : Equiv.Perm (Fin 4)) (a : Fin 4) :
    ({a} : Finset (Fin 4)).map σ.toEmbedding = {σ a} := by
  ext x
  simp

private theorem permPartition_G4Part1_parts (σ : Equiv.Perm (Fin 4)) :
    (permPartition σ G4Part1).parts = {{σ 0, σ 1}, {σ 2, σ 3}} := by
  rw [permPartition_parts]
  change ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))).map (Equiv.finsetCongr σ).toEmbedding = _
  ext S
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding,
    Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨B, rfl | rfl, rfl⟩
    · exact Or.inl (fin4_perm_pair_image σ 0 1)
    · exact Or.inr (fin4_perm_pair_image σ 2 3)
  · rintro (rfl | rfl)
    · exact ⟨{0, 1}, Or.inl rfl, fin4_perm_pair_image σ 0 1⟩
    · exact ⟨{2, 3}, Or.inr rfl, fin4_perm_pair_image σ 2 3⟩

private theorem permPartition_G4Part2_parts (σ : Equiv.Perm (Fin 4)) :
    (permPartition σ G4Part2).parts = {{σ 0, σ 3}, {σ 1, σ 2}} := by
  rw [permPartition_parts]
  change ({{0, 3}, {1, 2}} : Finset (Finset (Fin 4))).map (Equiv.finsetCongr σ).toEmbedding = _
  ext S
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding,
    Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨B, rfl | rfl, rfl⟩
    · exact Or.inl (fin4_perm_pair_image σ 0 3)
    · exact Or.inr (fin4_perm_pair_image σ 1 2)
  · rintro (rfl | rfl)
    · exact ⟨{0, 3}, Or.inl rfl, fin4_perm_pair_image σ 0 3⟩
    · exact ⟨{1, 2}, Or.inr rfl, fin4_perm_pair_image σ 1 2⟩

private theorem permPartition_G4DualPart1_parts (σ : Equiv.Perm (Fin 4)) :
    (permPartition σ G4DualPart1).parts = {{σ 0, σ 2}, {σ 1}, {σ 3}} := by
  rw [permPartition_parts]
  change ({{0, 2}, {1}, {3}} : Finset (Finset (Fin 4))).map (Equiv.finsetCongr σ).toEmbedding = _
  ext S
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding,
    Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨B, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (fin4_perm_pair_image σ 0 2)
    · exact Or.inr (Or.inl (fin4_perm_singleton_image σ 1))
    · exact Or.inr (Or.inr (fin4_perm_singleton_image σ 3))
  · rintro (rfl | rfl | rfl)
    · exact ⟨{0, 2}, Or.inl rfl, fin4_perm_pair_image σ 0 2⟩
    · exact ⟨{1}, Or.inr (Or.inl rfl), fin4_perm_singleton_image σ 1⟩
    · exact ⟨{3}, Or.inr (Or.inr rfl), fin4_perm_singleton_image σ 3⟩

private theorem permPartition_G4DualPart2_parts (σ : Equiv.Perm (Fin 4)) :
    (permPartition σ G4DualPart2).parts = {{σ 1, σ 3}, {σ 0}, {σ 2}} := by
  rw [permPartition_parts]
  change ({{1, 3}, {0}, {2}} : Finset (Finset (Fin 4))).map (Equiv.finsetCongr σ).toEmbedding = _
  ext S
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding,
    Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨B, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (fin4_perm_pair_image σ 1 3)
    · exact Or.inr (Or.inl (fin4_perm_singleton_image σ 0))
    · exact Or.inr (Or.inr (fin4_perm_singleton_image σ 2))
  · rintro (rfl | rfl | rfl)
    · exact ⟨{1, 3}, Or.inl rfl, fin4_perm_pair_image σ 1 3⟩
    · exact ⟨{0}, Or.inr (Or.inl rfl), fin4_perm_singleton_image σ 0⟩
    · exact ⟨{2}, Or.inr (Or.inr rfl), fin4_perm_singleton_image σ 2⟩

private theorem fin4_eq_d4Elem_of_opp (σ : Equiv.Perm (Fin 4)) (h2 : σ 2 = σ 0 + 2) :
    σ = d4Elem (σ 0) (decide (σ 1 ≠ σ 0 + 1)) := by
  have h01 : σ 1 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have h12 : σ 1 ≠ σ 0 + 2 := fun h ↦ absurd (σ.injective (h.trans h2.symm)) (by decide)
  have h30 : σ 3 ≠ σ 0 := fun h ↦ absurd (σ.injective h) (by decide)
  have h31 : σ 3 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  have h32 : σ 3 ≠ σ 0 + 2 := fun h ↦ absurd (σ.injective (h.trans h2.symm)) (by decide)
  have h1_cases : σ 1 = σ 0 + 1 ∨ σ 1 = σ 0 + 3 := by
    generalize σ 0 = a at h01 h12 ⊢
    generalize σ 1 = b at h01 h12 ⊢
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl h01 | exact absurd rfl h12 | exact Or.inl rfl | exact Or.inr rfl
  rcases h1_cases with h1 | h1
  · have h3 : σ 3 = σ 0 + 3 := by
      generalize σ 0 = a at h1 h30 h31 h32 ⊢
      rw [h1] at h31
      generalize σ 3 = d at h30 h31 h32 ⊢
      fin_cases a <;> fin_cases d <;>
        first | exact absurd rfl h30 | exact absurd rfl h31 | exact absurd rfl h32 | rfl
    have hr : decide (σ 1 ≠ σ 0 + 1) = false := by simp [h1]
    rw [hr]
    apply Equiv.ext; intro i
    fin_cases i
    · exact (d4Elem_apply_zero (σ 0) false).symm
    · change σ 1 = d4Elem (σ 0) false 1; rw [h1, d4Elem_apply_one]; rfl
    · change σ 2 = d4Elem (σ 0) false 2; rw [h2]; rfl
    · change σ 3 = d4Elem (σ 0) false 3; rw [h3]; rfl
  · have hne : σ 1 ≠ σ 0 + 1 := by
      rw [h1]; generalize σ 0 = a; fin_cases a <;> decide
    have h3 : σ 3 = σ 0 + 1 := by
      generalize σ 0 = a at h1 h30 h31 h32 ⊢
      rw [h1] at h31
      generalize σ 3 = d at h30 h31 h32 ⊢
      fin_cases a <;> fin_cases d <;>
        first | exact absurd rfl h30 | exact absurd rfl h31 | exact absurd rfl h32 | rfl
    have hr : decide (σ 1 ≠ σ 0 + 1) = true := by simp [hne]
    rw [hr]
    apply Equiv.ext; intro i
    fin_cases i
    · exact (d4Elem_apply_zero (σ 0) true).symm
    · change σ 1 = d4Elem (σ 0) true 1; rw [h1, d4Elem_apply_one]; rfl
    · change σ 2 = d4Elem (σ 0) true 2; rw [h2]; generalize σ 0 = a; fin_cases a <;> rfl
    · change σ 3 = d4Elem (σ 0) true 3; rw [h3]; generalize σ 0 = a; fin_cases a <;> rfl

private theorem fin4_ne_add_two_of_pair_mem_G4 {a b : Fin 4}
    (h : ({a, b} : Finset (Fin 4)) = {0, 1} ∨ ({a, b} : Finset (Fin 4)) = {2, 3} ∨
         ({a, b} : Finset (Fin 4)) = {0, 3} ∨ ({a, b} : Finset (Fin 4)) = {1, 2}) :
    b ≠ a + 2 := by
  intro heq; subst heq
  fin_cases a <;> rcases h with h | h | h | h <;> exact absurd h (by decide)

private theorem mem_symGroupG4_iff_pair (σ : Equiv.Perm (Fin 4)) :
    σ ∈ symGroupG4 ↔
      (permPartition σ G4Part1 = G4Part1 ∨ permPartition σ G4Part1 = G4Part2) ∧
      (permPartition σ G4Part2 = G4Part1 ∨ permPartition σ G4Part2 = G4Part2) := by
  change permPartitionSet σ G4Partitions = G4Partitions ↔ _
  constructor
  · intro h
    have h1 : permPartition σ G4Part1 ∈ G4Partitions := by
      rw [← h, mem_permPartitionSet]
      exact ⟨G4Part1, by simp [G4Partitions_def], rfl⟩
    have h2 : permPartition σ G4Part2 ∈ G4Partitions := by
      rw [← h, mem_permPartitionSet]
      exact ⟨G4Part2, by simp [G4Partitions_def], rfl⟩
    simp only [G4Partitions_def, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hsub : permPartitionSet σ G4Partitions ⊆ G4Partitions := by
      intro q hq
      rw [mem_permPartitionSet] at hq
      rcases hq with ⟨p, hp, rfl⟩
      simp only [G4Partitions_def, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl
      · exact h1
      · exact h2
    exact Finset.eq_of_subset_of_card_le hsub (by simp [permPartitionSet])

private theorem d4Elem_mem_symGroupG4 (k : Fin 4) (r : Bool) : d4Elem k r ∈ symGroupG4 := by
  rw [mem_symGroupG4_iff_pair, Finpartition.ext_iff, Finpartition.ext_iff,
    Finpartition.ext_iff, Finpartition.ext_iff,
    permPartition_G4Part1_parts, permPartition_G4Part2_parts]
  change (({{d4Elem k r 0, d4Elem k r 1}, {d4Elem k r 2, d4Elem k r 3}} : Finset (Finset (Fin 4))) =
        {{0, 1}, {2, 3}} ∨
      ({{d4Elem k r 0, d4Elem k r 1}, {d4Elem k r 2, d4Elem k r 3}} : Finset (Finset (Fin 4))) =
        {{0, 3}, {1, 2}}) ∧
    (({{d4Elem k r 0, d4Elem k r 3}, {d4Elem k r 1, d4Elem k r 2}} : Finset (Finset (Fin 4))) =
        {{0, 1}, {2, 3}} ∨
      ({{d4Elem k r 0, d4Elem k r 3}, {d4Elem k r 1, d4Elem k r 2}} : Finset (Finset (Fin 4))) =
        {{0, 3}, {1, 2}})
  fin_cases k <;> cases r <;> decide

private theorem G4_stabilizer_iff_opp (σ : Equiv.Perm (Fin 4)) :
    σ ∈ symGroupG4 ↔ σ 2 = σ 0 + 2 := by
  constructor
  · intro h
    rw [mem_symGroupG4_iff_pair] at h
    have h01_mem : ({σ 0, σ 1} : Finset (Fin 4)) = {0, 1} ∨
        ({σ 0, σ 1} : Finset (Fin 4)) = {2, 3} ∨
        ({σ 0, σ 1} : Finset (Fin 4)) = {0, 3} ∨
        ({σ 0, σ 1} : Finset (Fin 4)) = {1, 2} := by
      have hm : ({σ 0, σ 1} : Finset (Fin 4)) ∈ (permPartition σ G4Part1).parts := by
        rw [permPartition_G4Part1_parts]; simp
      rcases h.1 with h1 | h1
      · rw [h1] at hm
        change ({σ 0, σ 1} : Finset (Fin 4)) ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm
        · exact Or.inl hm
        · exact Or.inr (Or.inl hm)
      · rw [h1] at hm
        change ({σ 0, σ 1} : Finset (Fin 4)) ∈ ({{0, 3}, {1, 2}} : Finset (Finset (Fin 4))) at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm
        · exact Or.inr (Or.inr (Or.inl hm))
        · exact Or.inr (Or.inr (Or.inr hm))
    have h03_mem : ({σ 0, σ 3} : Finset (Fin 4)) = {0, 1} ∨
        ({σ 0, σ 3} : Finset (Fin 4)) = {2, 3} ∨
        ({σ 0, σ 3} : Finset (Fin 4)) = {0, 3} ∨
        ({σ 0, σ 3} : Finset (Fin 4)) = {1, 2} := by
      have hm : ({σ 0, σ 3} : Finset (Fin 4)) ∈ (permPartition σ G4Part2).parts := by
        rw [permPartition_G4Part2_parts]; simp
      rcases h.2 with h2 | h2
      · rw [h2] at hm
        change ({σ 0, σ 3} : Finset (Fin 4)) ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm
        · exact Or.inl hm
        · exact Or.inr (Or.inl hm)
      · rw [h2] at hm
        change ({σ 0, σ 3} : Finset (Fin 4)) ∈ ({{0, 3}, {1, 2}} : Finset (Finset (Fin 4))) at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm
        · exact Or.inr (Or.inr (Or.inl hm))
        · exact Or.inr (Or.inr (Or.inr hm))
    have h1 : σ 1 ≠ σ 0 + 2 := fin4_ne_add_two_of_pair_mem_G4 h01_mem
    have h3 : σ 3 ≠ σ 0 + 2 := fin4_ne_add_two_of_pair_mem_G4 h03_mem
    have h0 : σ 0 ≠ σ 0 + 2 := by generalize σ 0 = a; fin_cases a <;> decide
    have hpre := σ.apply_symm_apply (σ 0 + 2)
    generalize σ.symm (σ 0 + 2) = m at hpre
    fin_cases m
    · exact absurd hpre h0
    · exact absurd hpre h1
    · exact hpre
    · exact absurd hpre h3
  · intro h2
    rw [fin4_eq_d4Elem_of_opp σ h2]
    exact d4Elem_mem_symGroupG4 _ _

private theorem mem_symGroupG4Dual_iff_pair (σ : Equiv.Perm (Fin 4)) :
    σ ∈ symGroupG4Dual ↔
      (permPartition σ G4DualPart1 = G4DualPart1 ∨ permPartition σ G4DualPart1 = G4DualPart2) ∧
      (permPartition σ G4DualPart2 = G4DualPart1 ∨ permPartition σ G4DualPart2 = G4DualPart2) := by
  change permPartitionSet σ G4DualPartitions = G4DualPartitions ↔ _
  constructor
  · intro h
    have h1 : permPartition σ G4DualPart1 ∈ G4DualPartitions := by
      rw [← h, mem_permPartitionSet]
      exact ⟨G4DualPart1, by simp [G4DualPartitions_def], rfl⟩
    have h2 : permPartition σ G4DualPart2 ∈ G4DualPartitions := by
      rw [← h, mem_permPartitionSet]
      exact ⟨G4DualPart2, by simp [G4DualPartitions_def], rfl⟩
    simp only [G4DualPartitions_def, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hsub : permPartitionSet σ G4DualPartitions ⊆ G4DualPartitions := by
      intro q hq
      rw [mem_permPartitionSet] at hq
      rcases hq with ⟨p, hp, rfl⟩
      simp only [G4DualPartitions_def, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl
      · exact h1
      · exact h2
    exact Finset.eq_of_subset_of_card_le hsub (by simp [permPartitionSet])

private theorem d4Elem_mem_symGroupG4Dual (k : Fin 4) (r : Bool) :
    d4Elem k r ∈ symGroupG4Dual := by
  rw [mem_symGroupG4Dual_iff_pair, Finpartition.ext_iff, Finpartition.ext_iff,
    Finpartition.ext_iff, Finpartition.ext_iff,
    permPartition_G4DualPart1_parts, permPartition_G4DualPart2_parts]
  change (({{d4Elem k r 0, d4Elem k r 2}, {d4Elem k r 1}, {d4Elem k r 3}} :
          Finset (Finset (Fin 4))) = {{0, 2}, {1}, {3}} ∨
      ({{d4Elem k r 0, d4Elem k r 2}, {d4Elem k r 1}, {d4Elem k r 3}} :
          Finset (Finset (Fin 4))) = {{1, 3}, {0}, {2}}) ∧
    (({{d4Elem k r 1, d4Elem k r 3}, {d4Elem k r 0}, {d4Elem k r 2}} :
          Finset (Finset (Fin 4))) = {{0, 2}, {1}, {3}} ∨
      ({{d4Elem k r 1, d4Elem k r 3}, {d4Elem k r 0}, {d4Elem k r 2}} :
          Finset (Finset (Fin 4))) = {{1, 3}, {0}, {2}})
  fin_cases k <;> cases r <;> decide

private theorem G4Dual_stabilizer_iff_opp (σ : Equiv.Perm (Fin 4)) :
    σ ∈ symGroupG4Dual ↔ σ 2 = σ 0 + 2 := by
  constructor
  · intro h
    rw [mem_symGroupG4Dual_iff_pair] at h
    have hm : ({σ 0, σ 2} : Finset (Fin 4)) ∈ (permPartition σ G4DualPart1).parts := by
      rw [permPartition_G4DualPart1_parts]; simp
    have hcard : ({σ 0, σ 2} : Finset (Fin 4)).card = 2 :=
      Finset.card_pair (fun heq ↦ absurd (σ.injective heq) (by decide))
    have hpair : ({σ 0, σ 2} : Finset (Fin 4)) = {0, 2} ∨
        ({σ 0, σ 2} : Finset (Fin 4)) = {1, 3} := by
      rcases h.1 with h1 | h1
      · rw [h1] at hm
        change ({σ 0, σ 2} : Finset (Fin 4)) ∈ ({{0, 2}, {1}, {3}} : Finset (Finset (Fin 4))) at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · exact Or.inl hm
        · rw [hm] at hcard; exact absurd hcard (by decide)
        · rw [hm] at hcard; exact absurd hcard (by decide)
      · rw [h1] at hm
        change ({σ 0, σ 2} : Finset (Fin 4)) ∈ ({{1, 3}, {0}, {2}} : Finset (Finset (Fin 4))) at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · exact Or.inr hm
        · rw [hm] at hcard; exact absurd hcard (by decide)
        · rw [hm] at hcard; exact absurd hcard (by decide)
    have hne : σ 0 ≠ σ 2 := fun heq ↦ absurd (σ.injective heq) (by decide)
    generalize σ 0 = a at hpair hne ⊢
    generalize σ 2 = c at hpair hne ⊢
    fin_cases a <;> fin_cases c <;>
      first | exact absurd rfl hne | rfl | (rcases hpair with h | h <;> exact absurd h (by decide))
  · intro h2
    rw [fin4_eq_d4Elem_of_opp σ h2]
    exact d4Elem_mem_symGroupG4Dual _ _

/-- The symmetry groups of `G₄` and `Ḡ₄` coincide (`𝔖(G₄) = 𝔖(Ḡ₄)`). -/
public theorem symGroupG4_eq_symGroupG4Dual : symGroupG4 = symGroupG4Dual := by
  ext σ
  rw [G4_stabilizer_iff_opp, G4Dual_stabilizer_iff_opp]

/-- Explicit bijection `𝔖(G₄) ≃ Fin 4 × Bool` (dihedral group `D₄` of order `8`). -/
public def symGroupG4Equiv : symGroupG4 ≃ Fin 4 × Bool where
  toFun σ := (σ.1 0, decide (σ.1 1 ≠ σ.1 0 + 1))
  invFun p := ⟨d4Elem p.1 p.2, d4Elem_mem_symGroupG4 p.1 p.2⟩
  left_inv σ := Subtype.ext (fin4_eq_d4Elem_of_opp σ.1 ((G4_stabilizer_iff_opp σ.1).mp σ.2)).symm
  right_inv p := by
    rcases p with ⟨k, r⟩
    simp only [Prod.mk.injEq, d4Elem_apply_zero, d4Elem_apply_one, true_and]
    fin_cases k <;> cases r <;> decide

public instance instFintypeSymGroupG4 : Fintype symGroupG4 :=
  Fintype.ofEquiv (Fin 4 × Bool) symGroupG4Equiv.symm

public instance instFintypeSymGroupG4Dual : Fintype symGroupG4Dual :=
  Fintype.ofEquiv symGroupG4
    (Equiv.subtypeEquivRight fun σ ↦ by simp only [symGroupG4_eq_symGroupG4Dual])

/-- The symmetry group `𝔖(G₄)` has cardinality `8`. -/
public theorem card_symGroupG4 : Fintype.card symGroupG4 = 8 := by
  rw [Fintype.card_congr symGroupG4Equiv, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

/-- The symmetry group `𝔖(Ḡ₄)` has cardinality `8`. -/
public theorem card_symGroupG4Dual : Fintype.card symGroupG4Dual = 8 := by
  have e : symGroupG4Dual ≃ symGroupG4 :=
    Equiv.subtypeEquivRight fun σ ↦ by simp only [symGroupG4_eq_symGroupG4Dual]
  rw [Fintype.card_congr e]
  exact card_symGroupG4

/-- The number of non-isomorphic instances of `G₄` is `|S₄| / |𝔖(G₄)| = 24 / 8 = 3`. -/
public theorem count_G4_instances :
    Fintype.card (Equiv.Perm (Fin 4)) / Fintype.card symGroupG4 = 3 := by
  rw [card_symGroupG4, Fintype.card_perm, Fintype.card_fin]
  decide

/-- `Ḡ₄` cannot be obtained by permuting the arguments of `G₄` (their partitions have different
numbers of blocks: `2` vs `3`). -/
public theorem not_perm_G4_eq_G4Dual (σ : Equiv.Perm (Fin 4)) :
    permPartitionSet σ G4Partitions ≠ G4DualPartitions := by
  intro hEq
  have hmem : G4DualPart1 ∈ permPartitionSet σ G4Partitions := by
    rw [hEq, G4DualPartitions_def]; simp
  rw [mem_permPartitionSet] at hmem
  rcases hmem with ⟨p, hp, hpeq⟩
  have hc1 : (permPartition σ p).parts.card = 3 := by
    rw [hpeq]; decide
  rw [permPartition_parts_card] at hc1
  simp only [G4Partitions_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> exact absurd hc1 (by decide)

/-! ### 3. Symmetry group of `P₄` (order `2`, `12` instances = `6` dual pairs) -/

/-- Symmetry group `𝔖(P₄)` of graph automorphisms of `pathGraph 4`. -/
public def symGroupP4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | ∀ i j : Fin 4, (pathGraph 4).Adj (σ i) (σ j) ↔ (pathGraph 4).Adj i j}
  one_mem' _ _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ i j := (hσ (τ i) (τ j)).trans (hτ i j)
  inv_mem' {σ} hσ i j := by
    have h := hσ (σ⁻¹ i) (σ⁻¹ j)
    simpa using h.symm

private theorem path4_adj_cases {x y : Fin 4} (h : (pathGraph 4).Adj x y) :
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨
    (x = 2 ∧ y = 1) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) := by
  fin_cases x <;> fin_cases y <;>
    first | exact absurd h (by decide) | decide

/-- `𝔖(P₄) = {1, (0 3)(1 2)}` consists solely of the identity and path reversal. -/
public theorem mem_symGroupP4_iff (σ : Equiv.Perm (Fin 4)) :
    σ ∈ symGroupP4 ↔ σ = 1 ∨ σ = fin4RevPerm := by
  constructor
  · intro h
    have h01 := path4_adj_cases ((h 0 1).mpr (by decide))
    have h12 := path4_adj_cases ((h 1 2).mpr (by decide))
    have h23 := path4_adj_cases ((h 2 3).mpr (by decide))
    have h02 : σ 0 ≠ σ 2 := fun heq ↦ absurd (σ.injective heq) (by decide)
    have h13 : σ 1 ≠ σ 3 := fun heq ↦ absurd (σ.injective heq) (by decide)
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have h2 : σ 2 = 2 := by
        rw [h1] at h12; rw [h0] at h02
        rcases h12 with ⟨h', _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
        · exact absurd h' (by decide)
        · exact absurd h2.symm h02
        · exact h2
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
      have h3 : σ 3 = 3 := by
        rw [h2] at h23; rw [h1] at h13
        rcases h23 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨h', _⟩
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact absurd h3.symm h13
        · exact h3
        · exact absurd h' (by decide)
      left; apply Equiv.ext; intro i
      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
    · rw [h1] at h12; rw [h0] at h02
      rcases h12 with ⟨_, h2⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      · exact absurd h2.symm h02
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
    · have h2 : σ 2 = 3 := by
        rw [h1] at h12; rw [h0] at h02
        rcases h12 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h', _⟩
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact absurd h2.symm h02
        · exact h2
        · exact absurd h' (by decide)
      rw [h2] at h23; rw [h1] at h13
      rcases h23 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h3⟩
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h3.symm h13
    · have h2 : σ 2 = 0 := by
        rw [h1] at h12; rw [h0] at h02
        rcases h12 with ⟨h', _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
        · exact absurd h' (by decide)
        · exact h2
        · exact absurd h2.symm h02
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
      rw [h2] at h23; rw [h1] at h13
      rcases h23 with ⟨_, h3⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
      · exact absurd h3.symm h13
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
    · rw [h1] at h12; rw [h0] at h02
      rcases h12 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h2⟩
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h2.symm h02
    · have h2 : σ 2 = 1 := by
        rw [h1] at h12; rw [h0] at h02
        rcases h12 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h', _⟩
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact h2
        · exact absurd h2.symm h02
        · exact absurd h' (by decide)
      have h3 : σ 3 = 0 := by
        rw [h2] at h23; rw [h1] at h13
        rcases h23 with ⟨h', _⟩ | ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
        · exact absurd h' (by decide)
        · exact h3
        · exact absurd h3.symm h13
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
      right; apply Equiv.ext; intro i
      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3
  · rintro (rfl | rfl)
    · intro i j; rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> decide

public instance instFintypeSymGroupP4 : Fintype symGroupP4 :=
  Fintype.ofEquiv ({1, fin4RevPerm} : Finset (Equiv.Perm (Fin 4)))
    (Equiv.subtypeEquivRight fun σ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact (mem_symGroupP4_iff σ).symm)

/-- The symmetry group `𝔖(P₄)` has cardinality `2`. -/
public theorem card_symGroupP4 : Fintype.card symGroupP4 = 2 := by
  have hne : (1 : Equiv.Perm (Fin 4)) ≠ fin4RevPerm := by
    intro h
    have h0 : (1 : Equiv.Perm (Fin 4)) 0 = fin4RevPerm 0 := congrArg (fun f ↦ f 0) h
    exact absurd h0 (by decide)
  let s : Finset (Equiv.Perm (Fin 4)) := {1, fin4RevPerm}
  have e : symGroupP4 ≃ s :=
    Equiv.subtypeEquivRight fun σ ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton]
      exact mem_symGroupP4_iff σ
  rw [Fintype.card_congr e, Fintype.card_coe]
  exact Finset.card_pair hne

/-- The number of distinct `P₄`-connectives is `|S₄| / |𝔖(P₄)| = 24 / 2 = 12`. -/
public theorem count_P4_instances :
    Fintype.card (Equiv.Perm (Fin 4)) / Fintype.card symGroupP4 = 12 := by
  rw [card_symGroupP4, Fintype.card_perm, Fintype.card_fin]
  decide

/-- The symmetry groups of `G₄` and `P₄` are distinct (`8 ≠ 2`). -/
public theorem symGroupG4_ne_symGroupP4 : symGroupG4 ≠ symGroupP4 := by
  intro h
  have e : symGroupG4 ≃ symGroupP4 :=
    Equiv.subtypeEquivRight fun σ ↦ by rw [h]
  have hc : Fintype.card symGroupG4 = Fintype.card symGroupP4 := Fintype.card_congr e
  rw [card_symGroupG4, card_symGroupP4] at hc
  omega

/-- Permutation `[2, 0, 3, 1]` realizing self-duality of `P₄`:
`P₄(a, b, c, d)̄ ≃ P₄(c̄, ā, d̄, b̄)` (`N(a, b, c, d) = P₄(c, a, d, b)`). -/
@[expose] public def fin4DualPerm : Equiv.Perm (Fin 4) where
  toFun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1
  invFun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Graph isomorphism `(pathGraph 4)ᶜ ≃g pathGraph 4` induced by `fin4DualPerm.symm`. -/
@[expose] public def path4ComplIso : (SimpleGraph.pathGraph 4)ᶜ ≃g SimpleGraph.pathGraph 4 where
  toEquiv := fin4DualPerm.symm
  map_rel_iff' := fun {i j} ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj, fin4DualPerm]

private theorem dualGraph_atomGraph' (a : Atom) :
    dualGraph (atomGraph a) = atomGraph (atomDual a) := by
  change FinVertexLabeledGraph.mk 1
      ((FinVertexLabeledGraph.single a).toLabeledGraph.dual atomDual) =
    FinVertexLabeledGraph.mk 1 (FinVertexLabeledGraph.single (atomDual a)).toLabeledGraph
  congr 1
  change LabeledGraph.mk ((FinVertexLabeledGraph.single a).graphᶜ) (fun _ ↦ atomDual a) =
    LabeledGraph.mk (FinVertexLabeledGraph.single (atomDual a)).graph (fun _ ↦ atomDual a)
  congr 1
  ext u v
  have hcard : (FinVertexLabeledGraph.single a).card = 1 := FinVertexLabeledGraph.single_card a
  have huv : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
  subst huv
  exact ⟨fun h ↦ False.elim ((FinVertexLabeledGraph.single a).graphᶜ.loopless.irrefl u h),
    fun h ↦ False.elim ((FinVertexLabeledGraph.single (atomDual a)).graph.loopless.irrefl u h)⟩

/-- Self-duality of `P₄` up to permutation (L4767–4789):
`P₄[a, b, c, d]̄ ≃ P₄[c̄, ā, d̄, b̄]`. -/
public def dual_P4Graph_iso (a b c d : Atom) :
    GraphIso (dualGraph (P4Graph a b c d))
      (P4Graph (atomDual c) (atomDual a) (atomDual d) (atomDual b)) := by
  let F : Fin 4 → Graph := ![atomGraph a, atomGraph b, atomGraph c, atomGraph d]
  let G : Fin 4 → Graph :=
    ![atomGraph (atomDual c), atomGraph (atomDual a),
      atomGraph (atomDual d), atomGraph (atomDual b)]
  have hdual : dualGraph (P4Graph a b c d) =
      skeletonCompose (pathGraph 4)ᶜ (fun i ↦ dualGraph (F i)) :=
    FinVertexLabeledGraph.dual_compose atomDual (pathGraph 4) F
  have hF : ∀ i : Fin 4, dualGraph (F i) = G (path4ComplIso i) := fun i ↦ by
    fin_cases i <;> simp [F, G, path4ComplIso, fin4DualPerm, dualGraph_atomGraph']
  exact (FinVertexLabeledGraph.Iso.ofEq hdual).trans
    (FinVertexLabeledGraph.Iso.composeCongr path4ComplIso
      (fun i ↦ FinVertexLabeledGraph.Iso.ofEq (hF i)))

/-- Every permuted `P₄` graph is dual to another distinct permuted `P₄` graph (yielding `6` dual
pairs among the `12` instances). -/
public theorem P4_permuted_compl (σ : Equiv.Perm (Fin 4)) :
    ((pathGraph 4).comap σ)ᶜ = (pathGraph 4).comap (fin4DualPerm.symm * σ) ∧
    ((pathGraph 4).comap σ)ᶜ ≠ (pathGraph 4).comap σ := by
  constructor
  · ext u v
    simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj, Equiv.Perm.mul_apply]
    have h1 := path4ComplIso.map_rel_iff (a := σ u) (b := σ v)
    simp only [SimpleGraph.compl_adj] at h1
    change (u ≠ v ∧ ¬ (pathGraph 4).Adj (σ u) (σ v)) ↔
      (pathGraph 4).Adj (path4ComplIso (σ u)) (path4ComplIso (σ v))
    rw [h1]
    exact ⟨fun ⟨hne, hna⟩ ↦ ⟨fun h ↦ hne (σ.injective h), hna⟩,
      fun ⟨hne, hna⟩ ↦ ⟨fun h ↦ hne (h ▸ rfl), hna⟩⟩
  · intro h
    have h01 : ((pathGraph 4).comap σ).Adj (σ.symm 0) (σ.symm 1) := by
      simp [SimpleGraph.comap_adj, SimpleGraph.pathGraph_adj]
    have h01' : ((pathGraph 4).comap σ)ᶜ.Adj (σ.symm 0) (σ.symm 1) := h.symm ▸ h01
    exact h01'.2 h01

/-! ### 4. The Packaging Problem (`MLLgen` vs `GS`, L4811–4818) -/

private theorem not_mllGenProves_all_pos_atoms {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty)
    (v : Fin n → AtomVar) :
    ¬ MLLGenProves (B.val.map fun i ↦ GenFormula.atom (.pos (v i))) := by
  intro h
  rcases hB with ⟨i₀, hi₀⟩
  have hbal := h.atomOcc_dual_eq (.pos (v i₀))
  have hpos : 0 < GenSequent.atomOcc (.pos (v i₀))
      (B.val.map fun i ↦ GenFormula.atom (.pos (v i))) := by
    have hmem : (1 : ℕ) ∈ ((B.val.map fun i ↦ GenFormula.atom (.pos (v i))).map
        (GenFormula.atomOcc (.pos (v i₀)))) := by
      rw [Multiset.mem_map]
      exact ⟨GenFormula.atom (.pos (v i₀)),
        Multiset.mem_map.mpr ⟨i₀, hi₀, rfl⟩, by simp⟩
    have hle := Multiset.le_sum_of_mem hmem
    change 0 < ((B.val.map fun i ↦ GenFormula.atom (.pos (v i))).map
      (GenFormula.atomOcc (.pos (v i₀)))).sum
    omega
  have hneg : GenSequent.atomOcc (atomDual (.pos (v i₀)))
      (B.val.map fun i ↦ GenFormula.atom (.pos (v i))) = 0 := by
    change ((B.val.map fun i ↦ GenFormula.atom (.pos (v i))).map
      (GenFormula.atomOcc (.neg (v i₀)))).sum = 0
    rw [Multiset.map_map]
    refine Multiset.sum_eq_zero fun x hx ↦ ?_
    rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩
    simp
  omega

private theorem not_mllGenProves_all_neg_atoms {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty)
    (v : Fin n → AtomVar) :
    ¬ MLLGenProves (B.val.map fun i ↦ GenFormula.atom (.neg (v i))) := by
  intro h
  rcases hB with ⟨i₀, hi₀⟩
  have hbal := h.atomOcc_dual_eq (.neg (v i₀))
  have hneg : 0 < GenSequent.atomOcc (.neg (v i₀))
      (B.val.map fun i ↦ GenFormula.atom (.neg (v i))) := by
    have hmem : (1 : ℕ) ∈ ((B.val.map fun i ↦ GenFormula.atom (.neg (v i))).map
        (GenFormula.atomOcc (.neg (v i₀)))) := by
      rw [Multiset.mem_map]
      exact ⟨GenFormula.atom (.neg (v i₀)),
        Multiset.mem_map.mpr ⟨i₀, hi₀, rfl⟩, by simp⟩
    have hle := Multiset.le_sum_of_mem hmem
    change 0 < ((B.val.map fun i ↦ GenFormula.atom (.neg (v i))).map
      (GenFormula.atomOcc (.neg (v i₀)))).sum
    omega
  have hpos : GenSequent.atomOcc (atomDual (.neg (v i₀)))
      (B.val.map fun i ↦ GenFormula.atom (.neg (v i))) = 0 := by
    change ((B.val.map fun i ↦ GenFormula.atom (.neg (v i))).map
      (GenFormula.atomOcc (.pos (v i₀)))).sum = 0
    rw [Multiset.map_map]
    refine Multiset.sum_eq_zero fun x hx ↦ ?_
    rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩
    simp
  omega

private theorem exists_empty_ctx_of_sum_card_one {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (ctx : ι → GenSequent) (f : GenFormula)
    (hsum : ∑ i : ι, ctx i = {f}) : ∃ i : ι, ctx i = 0 := by
  by_contra hall
  push Not at hall
  have htot : ∑ i : ι, (ctx i).card = 1 := by
    simpa [Multiset.card_sum] using congrArg Multiset.card hsum
  have hle : ∑ _i : ι, 1 ≤ ∑ i : ι, (ctx i).card :=
    Finset.sum_le_sum fun i _ ↦ Nat.succ_le_of_lt (Multiset.card_pos.mpr (hall i))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hle
  omega

/-- General Packaging Problem for `G₄` in `MLLgen`: for any variables `a, b, c, d`, the identity
sequent `Ḡ₄(ā, b̄, c̄, d̄), G₄(a, b, c, d)` is unprovable in `MLLgen`. -/
public theorem packaging_problem_MLLgen_general (a b c d : AtomVar) :
    ¬ MLLGenProves
      {GenFormula.conn connG4Dual ![.atom (.neg a), .atom (.neg b), .atom (.neg c), .atom (.neg d)],
       GenFormula.conn connG4 ![.atom (.pos a), .atom (.pos b), .atom (.pos c),
         .atom (.pos d)]} := by
  let g4d := GenFormula.conn connG4Dual
    ![.atom (.neg a), .atom (.neg b), .atom (.neg c), .atom (.neg d)]
  let g4 := GenFormula.conn connG4
    ![.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)]
  intro h
  generalize heq : ({g4d, g4} : GenSequent) = Γ₀ at h
  cases h with
  | ax u =>
    have hmem : g4d ∈ ({.atom u, .atom (atomDual u)} : GenSequent) := by rw [← heq]; simp
    simp [g4d] at hmem
  | @tens _ _ φ ψ _ _ =>
    have hmem : GenFormula.tens φ ψ ∈ ({g4d, g4} : GenSequent) := by
      rw [heq]; exact Multiset.mem_cons_self _ _
    simp [g4d, g4] at hmem
  | @par _ φ ψ _ =>
    have hmem : GenFormula.par φ ψ ∈ ({g4d, g4} : GenSequent) := by
      rw [heq]; exact Multiset.mem_cons_self _ _
    simp [g4d, g4] at hmem
  | @mix Γ Δ h₁ h₂ =>
    have hcard : Γ.card + Δ.card = 2 := by simpa using congrArg Multiset.card heq.symm
    have h1 := Multiset.card_pos.mpr h₁.nonempty
    have h2 := Multiset.card_pos.mpr h₂.nonempty
    obtain ⟨u, rfl⟩ := Multiset.card_eq_one.mp (by omega : Γ.card = 1)
    have hu : u ∈ ({g4d, g4} : GenSequent) := by
      rw [heq]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self u))
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · have hbal := h₁.atomOcc_dual_eq (.neg a)
      change ∑ i : Fin 4,
          (![GenFormula.atom (.neg a), .atom (.neg b), .atom (.neg c), .atom (.neg d)] i).atomOcc
            (.neg a) =
        ∑ i : Fin 4,
          (![GenFormula.atom (.neg a), .atom (.neg b), .atom (.neg c), .atom (.neg d)] i).atomOcc
            (.pos a) at hbal
      simp [Fin.sum_univ_four] at hbal
    · have hbal := h₁.atomOcc_dual_eq (.pos a)
      change ∑ i : Fin 4,
          (![GenFormula.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)] i).atomOcc
            (.pos a) =
        ∑ i : Fin 4,
          (![GenFormula.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)] i).atomOcc
            (.neg a) at hbal
      simp [Fin.sum_univ_four] at hbal
  | @conn_rule C p hp args ctx hprems =>
    have hmem : GenFormula.conn C args ∈ ({g4d, g4} : GenSequent) := by
      rw [heq]; exact Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, g4d, g4] at hmem
    rcases hmem with h1 | h2
    · have hC : C = connG4Dual := (GenFormula.conn.injEq .. ▸ h1).1
      subst hC
      have hargs : args = ![.atom (.neg a), .atom (.neg b), .atom (.neg c), .atom (.neg d)] :=
        eq_of_heq (GenFormula.conn.injEq .. ▸ h1).2
      subst hargs
      have hctx : ∑ B : p.parts, ctx B = {g4} := (Multiset.cons_inj_right g4d).mp heq.symm
      have hpcard : 2 ≤ Fintype.card p.parts := by
        rw [Fintype.card_coe]
        let p4 : SetPartitionFin 4 := p
        have hp4 : p4 ∈ G4DualPartitions := hp
        simp only [G4DualPartitions_def, Finset.mem_insert, Finset.mem_singleton] at hp4
        change 2 ≤ p4.parts.card
        rcases hp4 with hEq | hEq <;> rw [hEq] <;> decide
      obtain ⟨B, hB0⟩ := exists_empty_ctx_of_sum_card_one hpcard ctx g4 hctx
      have hprem := hprems B
      rw [hB0, zero_add] at hprem
      have hBne : B.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (p.ne_bot B.2)
      have hmap : B.1.val.map ![.atom (.neg a), .atom (.neg b), .atom (.neg c), .atom (.neg d)] =
          B.1.val.map fun i ↦ GenFormula.atom (.neg (![a, b, c, d] i)) := by
        congr 1; funext i; fin_cases i <;> rfl
      exact not_mllGenProves_all_neg_atoms B.1 hBne ![a, b, c, d] (hmap ▸ hprem)
    · have hC : C = connG4 := (GenFormula.conn.injEq .. ▸ h2).1
      subst hC
      have hargs : args = ![.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)] :=
        eq_of_heq (GenFormula.conn.injEq .. ▸ h2).2
      subst hargs
      have hctx : ∑ B : p.parts, ctx B = {g4d} :=
        (Multiset.cons_inj_right g4).mp (heq.symm.trans (Multiset.pair_comm g4d g4))
      have hpcard : 2 ≤ Fintype.card p.parts := by
        rw [Fintype.card_coe]
        let p4 : SetPartitionFin 4 := p
        have hp4 : p4 ∈ G4Partitions := hp
        simp only [G4Partitions_def, Finset.mem_insert, Finset.mem_singleton] at hp4
        change 2 ≤ p4.parts.card
        rcases hp4 with hEq | hEq <;> rw [hEq] <;> decide
      obtain ⟨B, hB0⟩ := exists_empty_ctx_of_sum_card_one hpcard ctx g4d hctx
      have hprem := hprems B
      rw [hB0, zero_add] at hprem
      have hBne : B.1.Nonempty := Finset.nonempty_iff_ne_empty.mpr (p.ne_bot B.2)
      have hmap : B.1.val.map ![.atom (.pos a), .atom (.pos b), .atom (.pos c), .atom (.pos d)] =
          B.1.val.map fun i ↦ GenFormula.atom (.pos (![a, b, c, d] i)) := by
        congr 1; funext i; fin_cases i <;> rfl
      exact not_mllGenProves_all_pos_atoms B.1 hBne ![a, b, c, d] (hmap ▸ hprem)

/-- The Packaging Problem (L4811–4818): the identity sequent `Ḡ₄(ā, b̄, c̄, d̄), G₄(a, b, c, d)`
is unprovable in `MLLgen`. -/
public theorem packaging_problem_MLLgen :
    ¬ MLLGenProves
      {GenFormula.conn connG4Dual
          ![.atom (.neg varA), .atom (.neg varB), .atom (.neg varC), .atom (.neg varD)],
       GenFormula.conn connG4
          ![.atom (.pos varA), .atom (.pos varB), .atom (.pos varC), .atom (.pos varD)]} :=
  packaging_problem_MLLgen_general varA varB varC varD

/-- Contrast with `GS` (L4817): `GS` satisfies initial coherence and proves `P₄ ⊸ P₄`. -/
public theorem no_packaging_problem_GS : Proves GS (impGraph P4Intro P4Intro) := by
  obtain ⟨d, _⟩ := eg_proofN
  exact ⟨d⟩

end

end Papers.arxiv_2012_01102
