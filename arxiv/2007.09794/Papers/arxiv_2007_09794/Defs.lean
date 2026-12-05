module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Andersen, "A Bijection Between Two
   Different Classes of Partitions Enumerated by $p_\nu(n)$", arXiv:2007.09794 (v1),
   https://arxiv.org/abs/2007.09794v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.SelfConjugate

/-!
# Odd Ferrers Graphs, Principal Hooks, and Partition Classes

This module formalizes under standard Lean axioms the foundational objects, hook decompositions,
weight identities, partition classes, and concrete examples from A. S. Andersen, *A Bijection
Between Two Different Classes of Partitions Enumerated by $p_\nu(n)$* (`arXiv:2007.09794v1`):

1. **Odd Ferrers cell weights**: `oddFerrersCellWeight` assigns weight `1` to border boxes
   (`i = 0` or `j = 0`) and weight `2` to interior boxes (`i ≥ 1` and `j ≥ 1`).
2. **Principal hook cell sets**: `principalHookCells D k` extracts the `k`-th principal hook
   `{c ∈ D | min c.1 c.2 = k}`, decomposing `D.cells` into `D.durfee` pairwise disjoint hooks of
   cardinalities `D.mainDiagHook k`.
3. **Row weights, total weight, hook weights, and interior weight**: `oddFerrersRowWeight`,
   `oddFerrersWeight`, `oddFerrersHookWeight`, and `oddFerrersInteriorWeight` formalize the row
   parts, total size `|λ|`, hook weights `|h_i|`, and interior `2`-sum `t` of an odd Ferrers
   diagram, together with parity and Frobenius-arm formulas on self-conjugate diagrams.
4. **Partition and diagram classes**: `selfConjOddFerrers` ($\mathcal{O}_m$), `selfConjOddParts`
   ($\mathcal{S}_m$), `selfConjOddFerrersUnion` ($\mathcal{O}$), and `selfConjOddPartsUnion`
   ($\mathcal{S}$).
5. **Worked examples**: `exampleSevenSevenThreeOne` (the odd Ferrers graph `7 + 7 + 3 + 1` of
   weight `18`) and `exampleThreeFiveThree` (the self-conjugate odd Ferrers graph `3 + 5 + 3` in
   $\mathcal{O}_{11}$ with principal hook weights `5` and `6`).

## Main declarations

- `Papers.arxiv_2007_09794.oddFerrersCellWeight`: cell weight (`1` on row/column `0`, `2`
  strictly inside).
- `Papers.arxiv_2007_09794.principalHookCells`: `k`-th principal hook cell set of a Young
  diagram, with disjointness, `biUnion`, and `mainDiagHook` cardinality formulas.
- `Papers.arxiv_2007_09794.oddFerrersRowWeight`,
  `Papers.arxiv_2007_09794.oddFerrersWeight`,
  `Papers.arxiv_2007_09794.oddFerrersHookWeight`,
  `Papers.arxiv_2007_09794.oddFerrersInteriorWeight`: row, total, principal-hook, and interior
  odd Ferrers weights and their Frobenius-arm decompositions on self-conjugate diagrams.
- `Papers.arxiv_2007_09794.diagramsCardLe`,
  `Papers.arxiv_2007_09794.selfConjOddFerrers`,
  `Papers.arxiv_2007_09794.selfConjOddParts`,
  `Papers.arxiv_2007_09794.selfConjOddFerrersUnion`,
  `Papers.arxiv_2007_09794.selfConjOddPartsUnion`: finite and graded classes $\mathcal{O}_m$,
  $\mathcal{S}_m$, $\mathcal{O}$, and $\mathcal{S}$.
- `Papers.arxiv_2007_09794.exampleSevenSevenThreeOne`,
  `Papers.arxiv_2007_09794.exampleThreeFiveThree`: worked odd Ferrers diagram examples and their
  row, hook, and total weight evaluations.

## Source correspondence

Source file: `main.tex` (`arXiv:2007.09794v1`):

- Section 1 (odd Ferrers graphs, $\mathcal{O}_{2n+1}$, $\mathcal{S}_{4n+1}$, $\mathcal{O}$,
  $\mathcal{S}$, and examples `7 + 7 + 3 + 1` and `3 + 5 + 3`): `oddFerrersCellWeight`,
  `oddFerrersRowWeight`, `oddFerrersWeight`, `selfConjOddFerrers`, `selfConjOddParts`,
  `selfConjOddFerrersUnion`, `selfConjOddPartsUnion`, `exampleSevenSevenThreeOne`,
  `exampleThreeFiveThree`.
- Section 2 (principal hooks $h_i$, hook sums $|h_i|$, and interior sum $t = \sum_{i=2}^n |h_i|$):
  `principalHookCells`, `card_principalHookCells`, `sum_card_principalHookCells`,
  `oddFerrersHookWeight`, `oddFerrersInteriorWeight`, `sum_oddFerrersHookWeight`,
  `oddFerrersInteriorWeight_eq_sum_filter`, `oddFerrersHookWeight_zero_add_interiorWeight`,
  `oddFerrersWeight_eq_frobeniusArm_sum`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2007_09794

/-! ### 1. Odd Ferrers Cell Weights -/

/-- Weight of a box `c = (i, j)` in an odd Ferrers graph: `1` along the top/left border (`i = 0`
or `j = 0`) and `2` in every strictly interior box (`i ≥ 1` and `j ≥ 1`). -/
def oddFerrersCellWeight (c : ℕ × ℕ) : ℕ :=
  if c.1 = 0 ∨ c.2 = 0 then 1 else 2

/-- Definitional formula for `oddFerrersCellWeight`. -/
theorem oddFerrersCellWeight_def (c : ℕ × ℕ) :
    oddFerrersCellWeight c = if c.1 = 0 ∨ c.2 = 0 then 1 else 2 := by rfl

@[simp, grind =]
theorem oddFerrersCellWeight_zero_left (j : ℕ) : oddFerrersCellWeight (0, j) = 1 := by rfl

@[simp, grind =]
theorem oddFerrersCellWeight_zero_right (i : ℕ) : oddFerrersCellWeight (i, 0) = 1 := by
  simp [oddFerrersCellWeight_def]

@[simp, grind =]
theorem oddFerrersCellWeight_succ_succ (i j : ℕ) :
    oddFerrersCellWeight (i + 1, j + 1) = 2 := by rfl

@[simp]
theorem oddFerrersCellWeight_swap (c : ℕ × ℕ) :
    oddFerrersCellWeight c.swap = oddFerrersCellWeight c := by
  simp [oddFerrersCellWeight_def, or_comm]

/-- Every strictly interior cell (`c.1 ≠ 0` and `c.2 ≠ 0`) has odd Ferrers weight `2`. -/
theorem oddFerrersCellWeight_eq_two_of_ne_zero {c : ℕ × ℕ} (h₁ : c.1 ≠ 0) (h₂ : c.2 ≠ 0) :
    oddFerrersCellWeight c = 2 := by
  simp [oddFerrersCellWeight_def, h₁, h₂]

/-- Every cell has odd Ferrers weight at least `1`. -/
theorem one_le_oddFerrersCellWeight (c : ℕ × ℕ) : 1 ≤ oddFerrersCellWeight c := by
  rw [oddFerrersCellWeight_def]
  split_ifs <;> omega

/-- Every cell has odd Ferrers weight at most `2`. -/
theorem oddFerrersCellWeight_le_two (c : ℕ × ℕ) : oddFerrersCellWeight c ≤ 2 := by
  rw [oddFerrersCellWeight_def]
  split_ifs <;> omega

/-! ### 2. Principal Hook Cell Sets -/

/-- The `k`-th principal hook cell set of a Young diagram `D`, consisting of all boxes `c ∈ D`
with `min c.1 c.2 = k`. -/
def principalHookCells (D : YoungDiagram) (k : ℕ) : Finset (ℕ × ℕ) :=
  D.cells.filter fun c ↦ min c.1 c.2 = k

/-- Definitional formula for `principalHookCells`. -/
theorem principalHookCells_def (D : YoungDiagram) (k : ℕ) :
    principalHookCells D k = D.cells.filter fun c ↦ min c.1 c.2 = k := by rfl

@[simp, grind =]
theorem mem_principalHookCells {D : YoungDiagram} {k : ℕ} {c : ℕ × ℕ} :
    c ∈ principalHookCells D k ↔ c ∈ D ∧ min c.1 c.2 = k := by
  rw [principalHookCells_def, Finset.mem_filter, YoungDiagram.mem_cells]

private theorem min_lt_durfee_of_mem {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D) :
    min c.1 c.2 < D.durfee :=
  D.lt_durfee_iff.mpr (D.up_left_mem (min_le_left _ _) (min_le_right _ _) hc)

private theorem principalHookCells_eq_hook {D : YoungDiagram} {k : ℕ} (hk : k < D.durfee) :
    principalHookCells D k = D.hook (k, k) := by
  have hkk : (k, k) ∈ D := D.lt_durfee_iff.mp hk
  ext ⟨i, j⟩
  simp only [mem_principalHookCells, YoungDiagram.mem_hook, Prod.mk.injEq]
  constructor
  · rintro ⟨hd, hmin⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inr (Or.inl ⟨hd, by omega, by omega⟩)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨hd, by omega, by omega⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨hd, rfl, hlt⟩ | ⟨hd, rfl, hlt⟩)
    · exact ⟨hkk, min_self _⟩
    · exact ⟨hd, min_eq_left hlt.le⟩
    · exact ⟨hd, min_eq_right hlt.le⟩

/-- Principal hook cell sets vanish at indices `k ≥ D.durfee`. -/
theorem principalHookCells_eq_empty_of_durfee_le {D : YoungDiagram} {k : ℕ}
    (hk : D.durfee ≤ k) : principalHookCells D k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  have hlt := min_lt_durfee_of_mem (mem_principalHookCells.mp hc).1
  have heq := (mem_principalHookCells.mp hc).2
  omega

/-- Principal hook cell sets for distinct indices are pairwise disjoint. -/
theorem disjoint_principalHookCells (D : YoungDiagram) :
    Pairwise fun j k ↦ Disjoint (principalHookCells D j) (principalHookCells D k) := by
  intro j k hjk
  rw [Finset.disjoint_left]
  intro c hcj hck
  exact hjk ((mem_principalHookCells.mp hcj).2.symm.trans (mem_principalHookCells.mp hck).2)

/-- The `D.durfee` principal hook cell sets partition `D.cells`. -/
theorem biUnion_principalHookCells (D : YoungDiagram) :
    (Finset.range D.durfee).biUnion (principalHookCells D) = D.cells := by
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_principalHookCells, YoungDiagram.mem_cells]
  exact ⟨fun ⟨_, _, hc, _⟩ ↦ hc, fun hc ↦ ⟨min c.1 c.2, min_lt_durfee_of_mem hc, hc, rfl⟩⟩

/-- For `k < D.durfee`, the `k`-th principal hook contains `D.mainDiagHook k` boxes. -/
@[simp]
theorem card_principalHookCells {D : YoungDiagram} {k : ℕ} (hk : k < D.durfee) :
    (principalHookCells D k).card = D.mainDiagHook k := by
  rw [principalHookCells_eq_hook hk, YoungDiagram.card_hook, YoungDiagram.mainDiagHook_apply]

/-- The cardinalities of the principal hooks sum to `D.card`. -/
theorem sum_card_principalHookCells (D : YoungDiagram) :
    ∑ k ∈ Finset.range D.durfee, (principalHookCells D k).card = D.card := by
  rw [← Finset.card_biUnion (fun j _ k _ hjk ↦ disjoint_principalHookCells D hjk),
    biUnion_principalHookCells]

/-! ### 3. Row Weights, Total Weight, Hook Weights, and Interior Weight -/

/-- Sum of odd Ferrers box weights along the `i`-th row of `D`. -/
def oddFerrersRowWeight (D : YoungDiagram) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (D.rowLen i), oddFerrersCellWeight (i, j)

/-- Definitional formula for `oddFerrersRowWeight`. -/
theorem oddFerrersRowWeight_def (D : YoungDiagram) (i : ℕ) :
    oddFerrersRowWeight D i =
      ∑ j ∈ Finset.range (D.rowLen i), oddFerrersCellWeight (i, j) := by rfl

@[simp]
theorem oddFerrersRowWeight_zero (D : YoungDiagram) : oddFerrersRowWeight D 0 = D.rowLen 0 := by
  simp [oddFerrersRowWeight_def]

/-- Formula for the odd Ferrers weight of row `i + 1` in terms of `D.rowLen (i + 1)`. -/
theorem oddFerrersRowWeight_succ (D : YoungDiagram) (i : ℕ) :
    oddFerrersRowWeight D (i + 1) =
      if D.rowLen (i + 1) = 0 then 0 else 2 * D.rowLen (i + 1) - 1 := by
  rw [oddFerrersRowWeight_def]
  cases h : D.rowLen (i + 1) with
  | zero => simp
  | succ r =>
    rw [Finset.sum_range_succ']
    simp only [oddFerrersCellWeight_succ_succ, oddFerrersCellWeight_zero_right, Finset.sum_const,
      Finset.card_range, smul_eq_mul, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    omega

/-- For a non-empty row `i + 1`, its odd Ferrers row weight equals `2 * D.rowLen (i + 1) - 1`. -/
theorem oddFerrersRowWeight_succ_of_pos {D : YoungDiagram} {i : ℕ} (h : 0 < D.rowLen (i + 1)) :
    oddFerrersRowWeight D (i + 1) = 2 * D.rowLen (i + 1) - 1 := by
  rw [oddFerrersRowWeight_succ]
  split_ifs <;> omega

/-- Total odd Ferrers weight of a Young diagram `D`, summing `oddFerrersCellWeight` over all boxes
of `D`. -/
def oddFerrersWeight (D : YoungDiagram) : ℕ :=
  ∑ c ∈ D.cells, oddFerrersCellWeight c

/-- Definitional formula for `oddFerrersWeight`. -/
theorem oddFerrersWeight_def (D : YoungDiagram) :
    oddFerrersWeight D = ∑ c ∈ D.cells, oddFerrersCellWeight c := by rfl

@[simp]
theorem oddFerrersWeight_bot : oddFerrersWeight ⊥ = 0 := by
  simp [oddFerrersWeight_def]

/-- The number of boxes `D.card` never exceeds `oddFerrersWeight D`. -/
theorem card_le_oddFerrersWeight (D : YoungDiagram) : D.card ≤ oddFerrersWeight D := by
  rw [oddFerrersWeight_def]
  calc
    D.card = ∑ _c ∈ D.cells, 1 := by simp
    _ ≤ ∑ c ∈ D.cells, oddFerrersCellWeight c :=
      Finset.sum_le_sum fun c _ ↦ one_le_oddFerrersCellWeight c

@[simp]
theorem oddFerrersWeight_eq_zero_iff {D : YoungDiagram} : oddFerrersWeight D = 0 ↔ D = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ oddFerrersWeight_bot⟩
  have hle := card_le_oddFerrersWeight D
  have hcard : D.card = 0 := by omega
  exact YoungDiagram.ext (Finset.card_eq_zero.mp hcard)

@[simp]
theorem oddFerrersWeight_transpose (D : YoungDiagram) :
    oddFerrersWeight D.transpose = oddFerrersWeight D := by
  rw [oddFerrersWeight_def, oddFerrersWeight_def]
  refine Finset.sum_nbij' Prod.swap Prod.swap
    (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun c _ ↦ Prod.swap_swap c) (fun c _ ↦ Prod.swap_swap c)
    (fun c _ ↦ (oddFerrersCellWeight_swap c).symm)
  · exact (D.mem_cells c.swap).mpr (YoungDiagram.mem_transpose.mp ((D.transpose.mem_cells c).mp hc))
  · exact (D.transpose.mem_cells c.swap).mpr
      (YoungDiagram.mem_transpose.mpr (Prod.swap_swap c ▸ (D.mem_cells c).mp hc))

/-- Total odd Ferrers weight equals the sum of row weights over the non-empty rows of `D`. -/
theorem oddFerrersWeight_eq_sum_rowWeight (D : YoungDiagram) :
    oddFerrersWeight D = ∑ i ∈ Finset.range (D.colLen 0), oddFerrersRowWeight D i := by
  have hmaps : ∀ c ∈ D.cells, c.1 ∈ Finset.range (D.colLen 0) :=
    fun c hc ↦ Finset.mem_range.mpr (D.lt_colLen_zero_of_mem hc)
  rw [oddFerrersWeight_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : D.cells.filter (fun c ↦ c.1 = i) = ({i} : Finset ℕ) ×ˢ Finset.range (D.rowLen i) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_range, and_comm, and_congr_right_iff]
    rintro rfl
    rfl
  rw [hrow, Finset.sum_product, Finset.sum_singleton, oddFerrersRowWeight_def]

private theorem durfee_pos_of_ne_bot {D : YoungDiagram} (hD : D ≠ ⊥) : 0 < D.durfee :=
  Nat.pos_of_ne_zero (mt YoungDiagram.durfee_eq_zero_iff.mp hD)

/-- For any non-empty Young diagram `D`, its odd Ferrers weight equals twice its box count minus
its outer principal hook length `D.mainDiagHook 0`. -/
theorem oddFerrersWeight_eq_two_mul_card_sub_mainDiagHook_zero {D : YoungDiagram} (hD : D ≠ ⊥) :
    oddFerrersWeight D = 2 * D.card - D.mainDiagHook 0 := by
  have hsum : (∑ c ∈ D.cells, oddFerrersCellWeight c) +
      (∑ c ∈ D.cells, if min c.1 c.2 = 0 then 1 else 0) = ∑ _c ∈ D.cells, 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    rw [oddFerrersCellWeight_def]
    split_ifs <;> omega
  rw [← oddFerrersWeight_def, Finset.sum_boole, Nat.cast_id, ← principalHookCells_def,
    card_principalHookCells (durfee_pos_of_ne_bot hD), Finset.sum_const, smul_eq_mul] at hsum
  change oddFerrersWeight D + D.mainDiagHook 0 = D.card * 2 at hsum
  omega

/-- Odd Ferrers weight of the `k`-th principal hook of `D`. -/
def oddFerrersHookWeight (D : YoungDiagram) (k : ℕ) : ℕ :=
  ∑ c ∈ principalHookCells D k, oddFerrersCellWeight c

/-- Interior odd Ferrers weight of `D`, summing `oddFerrersHookWeight D k` over all interior
principal hooks `1 ≤ k < D.durfee`. -/
def oddFerrersInteriorWeight (D : YoungDiagram) : ℕ :=
  ∑ k ∈ Finset.Ico 1 D.durfee, oddFerrersHookWeight D k

/-- Definitional formula for `oddFerrersHookWeight`. -/
theorem oddFerrersHookWeight_def (D : YoungDiagram) (k : ℕ) :
    oddFerrersHookWeight D k = ∑ c ∈ principalHookCells D k, oddFerrersCellWeight c := by rfl

/-- Definitional formula for `oddFerrersInteriorWeight`. -/
theorem oddFerrersInteriorWeight_def (D : YoungDiagram) :
    oddFerrersInteriorWeight D = ∑ k ∈ Finset.Ico 1 D.durfee, oddFerrersHookWeight D k := by rfl

/-- For a non-empty diagram `D`, the outer principal hook `k = 0` has odd Ferrers weight equal to
its hook length `D.mainDiagHook 0`. -/
theorem oddFerrersHookWeight_zero {D : YoungDiagram} (hD : D ≠ ⊥) :
    oddFerrersHookWeight D 0 = D.mainDiagHook 0 := by
  rw [oddFerrersHookWeight_def]
  have h1 : ∑ c ∈ principalHookCells D 0, oddFerrersCellWeight c =
      ∑ _c ∈ principalHookCells D 0, 1 := by
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hc ↦ ?_
    have hmin := (mem_principalHookCells.mp hc).2
    rw [oddFerrersCellWeight_def]
    split_ifs <;> omega
  rw [h1, Finset.sum_const, smul_eq_mul, mul_one,
    card_principalHookCells (durfee_pos_of_ne_bot hD)]

/-- Every interior principal hook (`0 < k < D.durfee`) has odd Ferrers weight
`2 * D.mainDiagHook k`. -/
theorem oddFerrersHookWeight_of_pos {D : YoungDiagram} {k : ℕ} (hk0 : 0 < k) (hk : k < D.durfee) :
    oddFerrersHookWeight D k = 2 * D.mainDiagHook k := by
  rw [oddFerrersHookWeight_def]
  have h2 : ∑ c ∈ principalHookCells D k, oddFerrersCellWeight c =
      ∑ _c ∈ principalHookCells D k, 2 := by
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hc ↦ ?_
    have hmin := (mem_principalHookCells.mp hc).2
    exact oddFerrersCellWeight_eq_two_of_ne_zero (by omega) (by omega)
  rw [h2, Finset.sum_const, smul_eq_mul, card_principalHookCells hk, mul_comm]

/-- For `k + 1 < D.durfee`, the `(k + 1)`-th principal hook has odd Ferrers weight
`2 * D.mainDiagHook (k + 1)`. -/
theorem oddFerrersHookWeight_succ {D : YoungDiagram} {k : ℕ} (hk : k + 1 < D.durfee) :
    oddFerrersHookWeight D (k + 1) = 2 * D.mainDiagHook (k + 1) :=
  oddFerrersHookWeight_of_pos (Nat.succ_pos k) hk

/-- Principal hook weights vanish at indices `k ≥ D.durfee`. -/
theorem oddFerrersHookWeight_eq_zero_of_durfee_le {D : YoungDiagram} {k : ℕ}
    (hk : D.durfee ≤ k) : oddFerrersHookWeight D k = 0 := by
  rw [oddFerrersHookWeight_def, principalHookCells_eq_empty_of_durfee_le hk, Finset.sum_empty]

/-- The odd Ferrers weights of the principal hooks sum to `oddFerrersWeight D`. -/
theorem sum_oddFerrersHookWeight (D : YoungDiagram) :
    ∑ k ∈ Finset.range D.durfee, oddFerrersHookWeight D k = oddFerrersWeight D := by
  simp only [oddFerrersHookWeight_def]
  rw [← Finset.sum_biUnion (fun j _ k _ hjk ↦ disjoint_principalHookCells D hjk),
    biUnion_principalHookCells, oddFerrersWeight_def]

/-- The interior weight `oddFerrersInteriorWeight D` equals the sum of the `2`s over all strictly
interior boxes of `D`. -/
theorem oddFerrersInteriorWeight_eq_sum_filter (D : YoungDiagram) :
    oddFerrersInteriorWeight D = ∑ _c ∈ D.cells.filter (fun c ↦ c.1 ≠ 0 ∧ c.2 ≠ 0), 2 := by
  rw [oddFerrersInteriorWeight_def]
  simp only [oddFerrersHookWeight_def]
  rw [← Finset.sum_biUnion (fun j _ k _ hjk ↦ disjoint_principalHookCells D hjk)]
  have hset : (Finset.Ico 1 D.durfee).biUnion (principalHookCells D) =
      D.cells.filter (fun c ↦ c.1 ≠ 0 ∧ c.2 ≠ 0) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_Ico, mem_principalHookCells, Finset.mem_filter,
      YoungDiagram.mem_cells]
    constructor
    · rintro ⟨k, ⟨hk1, _⟩, hc, hmin⟩
      exact ⟨hc, by omega, by omega⟩
    · rintro ⟨hc, hi, hj⟩
      exact ⟨min i j, ⟨by omega, min_lt_durfee_of_mem hc⟩, hc, rfl⟩
  rw [hset]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hc
  exact oddFerrersCellWeight_eq_two_of_ne_zero h1 h2

/-- Decomposition `|h_1| + t = |λ|` of `oddFerrersWeight D` into the outer hook weight and the
interior `2`-sum for any non-empty diagram `D`. -/
theorem oddFerrersHookWeight_zero_add_interiorWeight {D : YoungDiagram} (hD : D ≠ ⊥) :
    oddFerrersHookWeight D 0 + oddFerrersInteriorWeight D = oddFerrersWeight D := by
  rw [← sum_oddFerrersHookWeight D,
    Finset.sum_range_eq_add_Ico _ (durfee_pos_of_ne_bot hD), oddFerrersInteriorWeight_def]

/-- On a non-empty self-conjugate Young diagram `D`, the outer hook weight
`oddFerrersHookWeight D 0` is odd. -/
theorem odd_oddFerrersHookWeight_zero {D : YoungDiagram} (hD : D.IsSelfConjugate)
    (hne : D ≠ ⊥) : Odd (oddFerrersHookWeight D 0) := by
  rw [oddFerrersHookWeight_zero hne]
  exact hD.odd_mainDiagHook 0

/-- On a non-empty self-conjugate Young diagram `D`,
`oddFerrersHookWeight D 0 = 2 * D.frobeniusArm 0 + 1`. -/
theorem oddFerrersHookWeight_zero_eq_frobeniusArm {D : YoungDiagram} (hD : D.IsSelfConjugate)
    (hne : D ≠ ⊥) : oddFerrersHookWeight D 0 = 2 * D.frobeniusArm 0 + 1 := by
  rw [oddFerrersHookWeight_zero hne, hD.mainDiagHook_eq_two_mul_frobeniusArm_add_one]

/-- On a self-conjugate Young diagram `D`, each interior hook `k + 1 < D.durfee` has weight
`4 * D.frobeniusArm (k + 1) + 2`. -/
theorem oddFerrersHookWeight_succ_eq_frobeniusArm {D : YoungDiagram} (hD : D.IsSelfConjugate)
    {k : ℕ} (hk : k + 1 < D.durfee) :
    oddFerrersHookWeight D (k + 1) = 4 * D.frobeniusArm (k + 1) + 2 := by
  rw [oddFerrersHookWeight_succ hk, hD.mainDiagHook_eq_two_mul_frobeniusArm_add_one]
  omega

/-- Frobenius-arm expansion of `oddFerrersWeight D` on a non-empty self-conjugate diagram `D`. -/
theorem oddFerrersWeight_eq_frobeniusArm_sum {D : YoungDiagram} (hD : D.IsSelfConjugate)
    (hne : D ≠ ⊥) :
    oddFerrersWeight D =
      2 * (D.frobeniusArm 0 + 2 * (∑ k ∈ Finset.Ico 1 D.durfee, D.frobeniusArm k) +
        (D.durfee - 1)) + 1 := by
  have hd : 0 < D.durfee := durfee_pos_of_ne_bot hne
  have hint : oddFerrersInteriorWeight D =
      4 * (∑ k ∈ Finset.Ico 1 D.durfee, D.frobeniusArm k) + 2 * (D.durfee - 1) := by
    rw [oddFerrersInteriorWeight_def]
    have hcongr : ∑ k ∈ Finset.Ico 1 D.durfee, oddFerrersHookWeight D k =
        ∑ k ∈ Finset.Ico 1 D.durfee, (4 * D.frobeniusArm k + 2) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, hkd⟩ := Finset.mem_Ico.mp hk
      rw [oddFerrersHookWeight_of_pos hk1 hkd, hD.mainDiagHook_eq_two_mul_frobeniusArm_add_one]
      omega
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
      smul_eq_mul]
    omega
  rw [← oddFerrersHookWeight_zero_add_interiorWeight hne,
    oddFerrersHookWeight_zero_eq_frobeniusArm hD hne, hint]
  omega

/-- Every non-empty self-conjugate Young diagram has odd `oddFerrersWeight`. -/
theorem odd_oddFerrersWeight {D : YoungDiagram} (hD : D.IsSelfConjugate) (hne : D ≠ ⊥) :
    Odd (oddFerrersWeight D) := by
  rw [oddFerrersWeight_eq_frobeniusArm_sum hD hne]
  exact ⟨_, rfl⟩

/-! ### 4. Partition and Diagram Classes -/

private theorem sigmaOfPartition_injective (m : ℕ) :
    Function.Injective (fun x : Σ k : Fin (m + 1), Nat.Partition k ↦
      YoungDiagram.ofPartition x.2) := by
  rintro ⟨k₁, p₁⟩ ⟨k₂, p₂⟩ h
  have hk : (k₁ : ℕ) = k₂ := by
    simpa [YoungDiagram.card_ofPartition] using congrArg YoungDiagram.card h
  cases Fin.ext hk
  exact congrArg (Sigma.mk k₁) (YoungDiagram.ofPartition_injective h)

/-- Finite set of all Young diagrams with at most `m` boxes, enumerated via
`YoungDiagram.ofPartition` over `k ≤ m`. -/
def diagramsCardLe (m : ℕ) : Finset YoungDiagram :=
  (Finset.univ : Finset (Σ k : Fin (m + 1), Nat.Partition k)).map
    ⟨fun x ↦ YoungDiagram.ofPartition x.2, sigmaOfPartition_injective m⟩

@[simp, grind =]
theorem mem_diagramsCardLe {m : ℕ} {D : YoungDiagram} :
    D ∈ diagramsCardLe m ↔ D.card ≤ m := by
  simp only [diagramsCardLe, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  refine ⟨?_, fun h ↦ ⟨⟨⟨D.card, Nat.lt_succ_of_le h⟩, D.toPartition rfl⟩,
    YoungDiagram.ofPartition_toPartition rfl⟩⟩
  rintro ⟨⟨k, _⟩, hk⟩
  rw [← hk, YoungDiagram.card_ofPartition]
  exact Nat.le_of_lt_succ k.isLt

/-- Finite set $\mathcal{O}_m$ of self-conjugate odd Ferrers graphs of weight `m`. -/
def selfConjOddFerrers (m : ℕ) : Finset YoungDiagram :=
  (diagramsCardLe m).filter fun D ↦ D.IsSelfConjugate ∧ oddFerrersWeight D = m

/-- Definitional formula for `selfConjOddFerrers`. -/
theorem selfConjOddFerrers_def (m : ℕ) :
    selfConjOddFerrers m =
      (diagramsCardLe m).filter fun D ↦ D.IsSelfConjugate ∧ oddFerrersWeight D = m := by rfl

@[simp, grind =]
theorem mem_selfConjOddFerrers {m : ℕ} {D : YoungDiagram} :
    D ∈ selfConjOddFerrers m ↔ D.IsSelfConjugate ∧ oddFerrersWeight D = m := by
  rw [selfConjOddFerrers_def, Finset.mem_filter, mem_diagramsCardLe]
  exact ⟨fun h ↦ h.2, fun ⟨hsc, hw⟩ ↦ ⟨hw ▸ card_le_oddFerrersWeight D, hsc, hw⟩⟩

/-- For `0 < m`, every diagram in `selfConjOddFerrers m` is non-empty. -/
theorem ne_bot_of_mem_selfConjOddFerrers {m : ℕ} {D : YoungDiagram} (hm : 0 < m)
    (hD : D ∈ selfConjOddFerrers m) : D ≠ ⊥ := by
  rintro rfl
  have hw := (mem_selfConjOddFerrers.mp hD).2
  rw [oddFerrersWeight_bot] at hw
  omega

/-- Finite set $\mathcal{S}_m$ of self-conjugate integer partitions of `m` into odd parts. -/
def selfConjOddParts (m : ℕ) : Finset (Nat.Partition m) :=
  (Nat.Partition.odds m).filter Nat.Partition.IsSelfConjugate

/-- Definitional formula for `selfConjOddParts`. -/
theorem selfConjOddParts_def (m : ℕ) :
    selfConjOddParts m = (Nat.Partition.odds m).filter Nat.Partition.IsSelfConjugate := by rfl

@[simp, grind =]
theorem mem_selfConjOddParts {m : ℕ} {μ : Nat.Partition m} :
    μ ∈ selfConjOddParts m ↔ μ.IsSelfConjugate ∧ μ ∈ Nat.Partition.odds m := by
  rw [selfConjOddParts_def, Finset.mem_filter, and_comm]

/-- Partwise membership characterization for `selfConjOddParts`: `μ ∈ selfConjOddParts m` iff `μ`
is self-conjugate and every part of `μ` is odd. -/
theorem mem_selfConjOddParts_iff_parts {m : ℕ} {μ : Nat.Partition m} :
    μ ∈ selfConjOddParts m ↔ μ.IsSelfConjugate ∧ ∀ p ∈ μ.parts, Odd p := by
  rw [mem_selfConjOddParts, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter]
  simp [Nat.not_even_iff_odd]

/-- Graded union $\mathcal{O} = \bigcup_{n > 0} \mathcal{O}_{2n+1}$ of self-conjugate odd Ferrers
graphs over positive indices `n`. -/
def selfConjOddFerrersUnion : Set YoungDiagram :=
  ⋃ n > 0, (selfConjOddFerrers (2 * n + 1) : Set YoungDiagram)

/-- Definitional formula for `selfConjOddFerrersUnion`. -/
theorem selfConjOddFerrersUnion_def :
    selfConjOddFerrersUnion =
      ⋃ n > 0, (selfConjOddFerrers (2 * n + 1) : Set YoungDiagram) := by rfl

@[simp, grind =]
theorem mem_selfConjOddFerrersUnion {D : YoungDiagram} :
    D ∈ selfConjOddFerrersUnion ↔
      ∃ n > 0, D.IsSelfConjugate ∧ oddFerrersWeight D = 2 * n + 1 := by
  simp only [selfConjOddFerrersUnion_def, Set.mem_iUnion, Finset.mem_coe, mem_selfConjOddFerrers,
    exists_prop]

/-- Graded union $\mathcal{S} = \bigcup_{n > 0} \mathcal{S}_{4n+1}$ of self-conjugate partitions
into odd parts over positive indices `n`. -/
def selfConjOddPartsUnion : Set (Σ m : ℕ, Nat.Partition m) :=
  ⋃ n > 0, (fun μ ↦ (⟨4 * n + 1, μ⟩ : Σ m : ℕ, Nat.Partition m)) ''
    (selfConjOddParts (4 * n + 1) : Set (Nat.Partition (4 * n + 1)))

/-- Definitional formula for `selfConjOddPartsUnion`. -/
theorem selfConjOddPartsUnion_def :
    selfConjOddPartsUnion =
      ⋃ n > 0, (fun μ ↦ (⟨4 * n + 1, μ⟩ : Σ m : ℕ, Nat.Partition m)) ''
        (selfConjOddParts (4 * n + 1) : Set (Nat.Partition (4 * n + 1))) := by rfl

@[simp, grind =]
theorem mem_selfConjOddPartsUnion {x : Σ m : ℕ, Nat.Partition m} :
    x ∈ selfConjOddPartsUnion ↔
      ∃ n > 0, ∃ μ : Nat.Partition (4 * n + 1),
        (μ.IsSelfConjugate ∧ μ ∈ Nat.Partition.odds (4 * n + 1)) ∧
          (⟨4 * n + 1, μ⟩ : Σ m : ℕ, Nat.Partition m) = x := by
  simp only [selfConjOddPartsUnion_def, Set.mem_iUnion, Set.mem_image, Finset.mem_coe,
    mem_selfConjOddParts, exists_prop]

/-! ### 5. Worked Examples -/

/-- The Young diagram with row lengths `[7, 4, 2, 1]`, whose odd Ferrers filling represents the
partition `7 + 7 + 3 + 1` of `18`. -/
def exampleSevenSevenThreeOne : YoungDiagram :=
  YoungDiagram.ofRowLens [7, 4, 2, 1] (by decide)

/-- Definitional formula for `exampleSevenSevenThreeOne`. -/
theorem exampleSevenSevenThreeOne_def :
    exampleSevenSevenThreeOne = YoungDiagram.ofRowLens [7, 4, 2, 1] (by decide) := by rfl

private theorem rowLen_exampleSevenSevenThreeOne (i : ℕ) (hi : i < 4 := by decide) :
    exampleSevenSevenThreeOne.rowLen i = [7, 4, 2, 1][i] :=
  YoungDiagram.rowLen_ofRowLens (w := [7, 4, 2, 1]) ⟨i, hi⟩

/-- Row `0` of `exampleSevenSevenThreeOne` has odd Ferrers row weight `7`. -/
theorem oddFerrersRowWeight_exampleSevenSevenThreeOne_zero :
    oddFerrersRowWeight exampleSevenSevenThreeOne 0 = 7 := by
  rw [oddFerrersRowWeight_zero, rowLen_exampleSevenSevenThreeOne 0]; rfl

/-- Row `1` of `exampleSevenSevenThreeOne` has odd Ferrers row weight `7`. -/
theorem oddFerrersRowWeight_exampleSevenSevenThreeOne_one :
    oddFerrersRowWeight exampleSevenSevenThreeOne 1 = 7 := by
  rw [oddFerrersRowWeight_succ, rowLen_exampleSevenSevenThreeOne 1]; rfl

/-- Row `2` of `exampleSevenSevenThreeOne` has odd Ferrers row weight `3`. -/
theorem oddFerrersRowWeight_exampleSevenSevenThreeOne_two :
    oddFerrersRowWeight exampleSevenSevenThreeOne 2 = 3 := by
  rw [oddFerrersRowWeight_succ, rowLen_exampleSevenSevenThreeOne 2]; rfl

/-- Row `3` of `exampleSevenSevenThreeOne` has odd Ferrers row weight `1`. -/
theorem oddFerrersRowWeight_exampleSevenSevenThreeOne_three :
    oddFerrersRowWeight exampleSevenSevenThreeOne 3 = 1 := by
  rw [oddFerrersRowWeight_succ, rowLen_exampleSevenSevenThreeOne 3]; rfl

/-- Total odd Ferrers weight of `exampleSevenSevenThreeOne` is `7 + 7 + 3 + 1 = 18`. -/
theorem oddFerrersWeight_exampleSevenSevenThreeOne :
    oddFerrersWeight exampleSevenSevenThreeOne = 18 := by
  have hcol : exampleSevenSevenThreeOne.colLen 0 = 4 := by
    rw [← YoungDiagram.length_rowLens, exampleSevenSevenThreeOne_def,
      YoungDiagram.rowLens_length_ofRowLens (by decide)]; rfl
  rw [oddFerrersWeight_eq_sum_rowWeight, hcol]
  simp [Finset.sum_range_succ, rowLen_exampleSevenSevenThreeOne 0,
    oddFerrersRowWeight_exampleSevenSevenThreeOne_one,
    oddFerrersRowWeight_exampleSevenSevenThreeOne_two,
    oddFerrersRowWeight_exampleSevenSevenThreeOne_three]

/-- The self-conjugate Young diagram with row lengths `[3, 3, 2]`, whose odd Ferrers filling
represents `3 + 5 + 3` in $\mathcal{O}_{11}$. -/
def exampleThreeFiveThree : YoungDiagram :=
  YoungDiagram.ofRowLens [3, 3, 2] (by decide)

/-- Definitional formula for `exampleThreeFiveThree`. -/
theorem exampleThreeFiveThree_def :
    exampleThreeFiveThree = YoungDiagram.ofRowLens [3, 3, 2] (by decide) := by rfl

private theorem rowLen_exampleThreeFiveThree (i : ℕ) (hi : i < 3 := by decide) :
    exampleThreeFiveThree.rowLen i = [3, 3, 2][i] :=
  YoungDiagram.rowLen_ofRowLens (w := [3, 3, 2]) ⟨i, hi⟩

/-- Row `0` of `exampleThreeFiveThree` has odd Ferrers row weight `3`. -/
theorem oddFerrersRowWeight_exampleThreeFiveThree_zero :
    oddFerrersRowWeight exampleThreeFiveThree 0 = 3 := by
  rw [oddFerrersRowWeight_zero, rowLen_exampleThreeFiveThree 0]; rfl

/-- Row `1` of `exampleThreeFiveThree` has odd Ferrers row weight `5`. -/
theorem oddFerrersRowWeight_exampleThreeFiveThree_one :
    oddFerrersRowWeight exampleThreeFiveThree 1 = 5 := by
  rw [oddFerrersRowWeight_succ, rowLen_exampleThreeFiveThree 1]; rfl

/-- Row `2` of `exampleThreeFiveThree` has odd Ferrers row weight `3`. -/
theorem oddFerrersRowWeight_exampleThreeFiveThree_two :
    oddFerrersRowWeight exampleThreeFiveThree 2 = 3 := by
  rw [oddFerrersRowWeight_succ, rowLen_exampleThreeFiveThree 2]; rfl

/-- Total odd Ferrers weight of `exampleThreeFiveThree` is `3 + 5 + 3 = 11`. -/
theorem oddFerrersWeight_exampleThreeFiveThree :
    oddFerrersWeight exampleThreeFiveThree = 11 := by
  have hcol : exampleThreeFiveThree.colLen 0 = 3 := by
    rw [← YoungDiagram.length_rowLens, exampleThreeFiveThree_def,
      YoungDiagram.rowLens_length_ofRowLens (by decide)]; rfl
  rw [oddFerrersWeight_eq_sum_rowWeight, hcol]
  simp [Finset.sum_range_succ, rowLen_exampleThreeFiveThree 0,
    oddFerrersRowWeight_exampleThreeFiveThree_one,
    oddFerrersRowWeight_exampleThreeFiveThree_two]

/-- The diagram `exampleThreeFiveThree` is self-conjugate. -/
theorem isSelfConjugate_exampleThreeFiveThree : exampleThreeFiveThree.IsSelfConjugate := by
  rw [YoungDiagram.isSelfConjugate_iff, YoungDiagram.ext_iff, Finset.ext_iff]
  intro ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
  dsimp only [Prod.swap]
  rw [exampleThreeFiveThree_def, YoungDiagram.mem_ofRowLens, YoungDiagram.mem_ofRowLens]
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> simp

/-- The diagram `exampleThreeFiveThree` belongs to `selfConjOddFerrers 11`. -/
theorem exampleThreeFiveThree_mem_selfConjOddFerrers :
    exampleThreeFiveThree ∈ selfConjOddFerrers 11 :=
  mem_selfConjOddFerrers.mpr
    ⟨isSelfConjugate_exampleThreeFiveThree, oddFerrersWeight_exampleThreeFiveThree⟩

/-- The Durfee square side length of `exampleThreeFiveThree` equals `2`. -/
theorem durfee_exampleThreeFiveThree : exampleThreeFiveThree.durfee = 2 := by
  have h1 : 1 < exampleThreeFiveThree.durfee := by
    rw [YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_exampleThreeFiveThree 1]; decide
  have h2 : ¬ (2 < exampleThreeFiveThree.durfee) := by
    rw [YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_exampleThreeFiveThree 2]; decide
  omega

/-- The outer principal hook of `exampleThreeFiveThree` has odd Ferrers weight `5`. -/
theorem oddFerrersHookWeight_exampleThreeFiveThree_zero :
    oddFerrersHookWeight exampleThreeFiveThree 0 = 5 := by
  have hne : exampleThreeFiveThree ≠ ⊥ :=
    ne_bot_of_mem_selfConjOddFerrers (by decide) exampleThreeFiveThree_mem_selfConjOddFerrers
  rw [oddFerrersHookWeight_zero_eq_frobeniusArm isSelfConjugate_exampleThreeFiveThree hne,
    YoungDiagram.frobeniusArm_eq_rowLen_sub, rowLen_exampleThreeFiveThree 0]; rfl

/-- The inner principal hook of `exampleThreeFiveThree` has odd Ferrers weight `6`. -/
theorem oddFerrersHookWeight_exampleThreeFiveThree_one :
    oddFerrersHookWeight exampleThreeFiveThree 1 = 6 := by
  have hk : 0 + 1 < exampleThreeFiveThree.durfee := by
    rw [durfee_exampleThreeFiveThree]; decide
  rw [oddFerrersHookWeight_succ_eq_frobeniusArm isSelfConjugate_exampleThreeFiveThree hk,
    YoungDiagram.frobeniusArm_eq_rowLen_sub, rowLen_exampleThreeFiveThree 1]; rfl

end Papers.arxiv_2007_09794
