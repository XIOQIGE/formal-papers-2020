module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjun Liu, Leroy Chew, Marijn Heule,
   "Avoiding Monochromatic Rectangles Using Shift Patterns", arXiv:2012.12582 (v1),
   https://arxiv.org/abs/2012.12582. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Papers.arxiv_2012_12582.Defs
public import Papers.arxiv_2012_12582.GridSymmetries

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Necessary Conditions for Shift-Pattern Grid Colorings

Formalization of the necessary conditions in Section 4.3 (`section:necessary`,
`main.tex:1273-1372`) and the background combinatorial bounds cited in Sections 1 and 2
(`main.tex:743-745, 808`) of `arXiv:2012.12582v1`. All results are proved under standard Lean
axioms.

## Main declarations

- `no_shift_coloring_between_sq_and_add`, `subgrid_size_le_or_ge_of_shift`: Proposition
  `proposition:k2` (`k^2 < n < k^2 + k`) and its corollary (`main.tex:1276-1286`).
- `subgridFirstRowCount`, `subgridColorCount`, `subgridColorCount_eq_mul_subgridFirstRowCount`:
  block color-count vectors and their `z`-multiplicity under shifts (`main.tex:1290-1295`).
- `sum_subgridFirstRowCount_eq`: Proposition `proposition:sum` (`main.tex:1297-1308`).
- `sum_sq_sub_le_of_odd`, `sum_sq_sub_le_of_even`: Proposition `proposition:self` for odd and
  even subgrid sizes (`main.tex:1312-1323`, also valid under `HasGridBothShift` as noted at
  `main.tex:4460`).
- `dotProduct_subgridFirstRowCount_le`: Proposition `proposition:scalar_product`
  (`main.tex:1327-1363`).
- `sum_row_sq_sub_le_of_odd`, `sum_row_sq_sub_le_of_even`,
  `row_dotProduct_subgridFirstRowCount_le`: row-vector duals via transposition (`main.tex:1372`).
- `IsColorDistributionSolution`, `uniformColorDist_4_4_4_4_valid`,
  `no_rightShift_coloring_16_uniform`, `no_leftShift_coloring_16_uniform`: insufficiency of color
  distribution constraints on $G_{16, 16}$ (`main.tex:1369-1371`).
- `not_isGridColorable_of_gt_sq_add`, `isGridColorable_cols_eq`,
  `isGridColorable_sq_add_of_isPrimePow`, `fenner_rectFree_grid_threshold`: Fenner et al. bounds
  on $G_{m, k^2}$ and trivial $k$-colorability of $G_{m, k}$ (`main.tex:743-745`).
- `not_isGridColorable_5_5_2`, `not_isGridColorable_11_11_3`: non-2-colorability of $G_{5, 5}$
  and non-3-colorability of $G_{11, 11}$, establishing maximality of $G_{4, 4}$ and $G_{10, 10}$
  (`main.tex:808`).
-/

namespace Papers.arxiv_2012_12582

public section

/-! ### 1. Non-existence of single-subgrid shift colorings for `k^2 < n < k^2 + k` -/

private lemma fin_sub_ne_zero {n : ℕ} [NeZero n] {a b : Fin n} (h : a ≠ b) : a - b ≠ 0 := by
  intro heq
  exact h (sub_eq_zero.mp heq)

private lemma row_zero_color_exists_ge_succ {n k : ℕ} (hlt : k * k < n)
    (χ : GridColoring n n k) :
    ∃ c : Fin k, k + 1 ≤
      (Finset.univ.filter fun j : Fin n ↦
        χ (⟨0, lt_of_le_of_lt (Nat.zero_le _) hlt⟩, j) = c).card := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hsum : ∑ c : Fin k,
      (Finset.univ.filter fun j : Fin n ↦ χ (⟨0, hn⟩, j) = c).card = n := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun j : Fin n ↦ χ (⟨0, hn⟩, j)) (s := Finset.univ) (t := Finset.univ)
      (fun j _ ↦ Finset.mem_univ _)
    simpa [Finset.card_univ, Fintype.card_fin] using h.symm
  by_contra hno
  push Not at hno
  have hle : ∑ c : Fin k, (Finset.univ.filter fun j : Fin n ↦ χ (⟨0, hn⟩, j) = c).card ≤
      ∑ _c : Fin k, k :=
    Finset.sum_le_sum fun c _ ↦ Nat.lt_succ_iff.mp (hno c)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  omega

/-- A single `n × n` subgrid with shift pattern admits no rectangle-free `k`-coloring when
`k^2 < n < k^2 + k` (`proposition:k2`, `main.tex:1276-1282`). -/
theorem no_shift_coloring_between_sq_and_add {n k : ℕ} (_hk : 1 ≤ k)
    (hlt : k * k < n) (hgt : n < k * k + k) :
    ¬ ∃ χ : GridColoring n n k, IsRectFreeColoring χ ∧ HasSingleSubgridShift χ := by
  rintro ⟨χ, hrect, hshift⟩
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlt
  have : NeZero n := ⟨hn.ne'⟩
  let r0 : Fin n := ⟨0, hn⟩
  obtain ⟨col, hcol⟩ := row_zero_color_exists_ge_succ hlt χ
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ χ (r0, j) = col
  have hcolS : k + 1 ≤ S.card := hcol
  let rows : Fin n → Finset (Fin n) :=
    fun j ↦ Finset.univ.filter fun r : Fin n ↦ r ≠ r0 ∧ χ (r, j) = col
  have hrows_card : ∀ j ∈ S, k ≤ (rows j).card := by
    intro j hj
    have hSk : k ≤ (S.erase j).card := by
      rw [Finset.card_erase_of_mem hj]
      omega
    rw [hasSingleSubgridShift_iff] at hshift
    rcases hshift with hleft | hright
    · refine hSk.trans (Finset.card_le_card_of_injOn (fun j' ↦ j' - j) ?_ ?_)
      · intro j' hj'
        have hj'S : j' ∈ S := (Finset.mem_erase.mp hj').2
        have hne0 : j' - j ≠ r0 := by
          change j' - j ≠ 0
          exact fin_sub_ne_zero (Finset.mem_erase.mp hj').1
        have hspec := (hasSubgridLeftShiftAt_iff n 0 0 χ).mp hleft
          (by omega) (by omega) (j' - j) j
        have h1 : (⟨0 * n + (j' - j).1, by have := (j' - j).isLt; omega⟩ : Fin n) = j' - j := by
          ext; simp
        have h2 : (⟨0 * n + j.1, by have := j.isLt; omega⟩ : Fin n) = j := by ext; simp
        have h3 : (⟨0 * n, by omega⟩ : Fin n) = r0 := by ext; simp [r0]
        have h4 : (⟨0 * n + (j + (j' - j)).1,
            by have := (j + (j' - j)).isLt; omega⟩ : Fin n) = j' := by
          ext; simp [add_sub_cancel]
        rw [h1, h2, h3, h4] at hspec
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hne0, hspec.trans (Finset.mem_filter.mp hj'S).2⟩
      · intro j₁ _ j₂ _ heq
        exact sub_left_inj.mp heq
    · refine hSk.trans (Finset.card_le_card_of_injOn (fun j' ↦ j - j') ?_ ?_)
      · intro j' hj'
        have hj'S : j' ∈ S := (Finset.mem_erase.mp hj').2
        have hne0 : j - j' ≠ r0 := by
          change j - j' ≠ 0
          exact fin_sub_ne_zero (Ne.symm (Finset.mem_erase.mp hj').1)
        have hspec := (hasSubgridRightShiftAt_iff n 0 0 χ).mp hright
          (by omega) (by omega) (j - j') j
        have h1 : (⟨0 * n + (j - j').1, by have := (j - j').isLt; omega⟩ : Fin n) = j - j' := by
          ext; simp
        have h2 : (⟨0 * n + j.1, by have := j.isLt; omega⟩ : Fin n) = j := by ext; simp
        have h3 : (⟨0 * n, by omega⟩ : Fin n) = r0 := by ext; simp [r0]
        have h4 : (⟨0 * n + (j - (j - j')).1,
            by have := (j - (j - j')).isLt; omega⟩ : Fin n) = j' := by
          ext; simp [sub_sub_cancel]
        rw [h1, h2, h3, h4] at hspec
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hne0, hspec.trans (Finset.mem_filter.mp hj'S).2⟩
      · intro j₁ _ j₂ _ heq
        exact sub_right_inj.mp heq
  have hdisj : (S : Set (Fin n)).PairwiseDisjoint rows := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    have h1 := (Finset.mem_filter.mp hr₁).2
    have h2 := (Finset.mem_filter.mp hr₂).2
    have hc₁ := (Finset.mem_filter.mp hj₁).2
    have hc₂ := (Finset.mem_filter.mp hj₂).2
    exact (isRectFreeColoring_iff χ).mp hrect (Ne.symm h1.1) hne
      (hc₁.trans hc₂.symm) (hc₁.trans h1.2.symm) (hc₁.trans h2.2.symm)
  have hsub : S.biUnion rows ⊆ Finset.univ.erase r0 := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨j, _, hrj⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hrj).2.1, Finset.mem_univ _⟩
  have hcard_biUnion : (k + 1) * k ≤ (S.biUnion rows).card := by
    rw [Finset.card_biUnion hdisj]
    have hsum_le : ∑ _j ∈ S, k ≤ ∑ j ∈ S, (rows j).card :=
      Finset.sum_le_sum fun j hj ↦ hrows_card j hj
    rw [Finset.sum_const, smul_eq_mul] at hsum_le
    exact (Nat.mul_le_mul_right k hcolS).trans hsum_le
  have hcard_ub : (S.biUnion rows).card ≤ n - 1 := by
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin] at hle
  have hcomb : (k + 1) * k ≤ n - 1 := hcard_biUnion.trans hcard_ub
  have hnm : n - 1 < n := Nat.sub_lt hn zero_lt_one
  nlinarith

/-- Corollary (`main.tex:1284-1286`): any rectangle-free `k`-coloring of an `n × n` grid with
shift pattern satisfies `n ≤ k^2` or `k^2 + k ≤ n`. -/
theorem subgrid_size_le_or_ge_of_shift {n k : ℕ} {χ : GridColoring n n k}
    (hrect : IsRectFreeColoring χ) (hshift : HasSingleSubgridShift χ) :
    n ≤ k * k ∨ k * k + k ≤ n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl (le_refl 0)
    · exact Fin.elim0 (χ (⟨0, hn⟩, ⟨0, hn⟩))
  · by_contra hnot
    push Not at hnot
    exact no_shift_coloring_between_sq_and_add hk hnot.1 hnot.2 ⟨χ, hrect, hshift⟩

/-! ### 2. Subgrid color counts and `proposition:sum` -/

/-- Number of occurrences of color `c` in the first row of the `(i, j)` block of size `z × z`
(`v_{c,i,j}` in `main.tex:1291`). -/
def subgridFirstRowCount {x y z k : ℕ} (χ : GridColoring (x * z) (y * z) k)
    (c : Fin k) (i : Fin x) (j : Fin y) : ℕ :=
  (Finset.univ.filter fun s : Fin z ↦
    χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos s)⟩,
       ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c).card

/-- Definitional unfolding of `subgridFirstRowCount`. -/
theorem subgridFirstRowCount_def {x y z k : ℕ} :
    @subgridFirstRowCount x y z k = fun χ c i j ↦
      (Finset.univ.filter fun s : Fin z ↦
        χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos s)⟩,
           ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c).card := by
  rfl

/-- Characterization of `subgridFirstRowCount`. -/
theorem subgridFirstRowCount_eq {x y z k : ℕ} (χ : GridColoring (x * z) (y * z) k)
    (c : Fin k) (i : Fin x) (j : Fin y) :
    subgridFirstRowCount χ c i j =
      (Finset.univ.filter fun s : Fin z ↦
        χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos s)⟩,
           ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c).card := by
  rfl

/-- Total number of cells colored `c` in the `(i, j)` subgrid of size `z × z`. -/
def subgridColorCount {x y z k : ℕ} (χ : GridColoring (x * z) (y * z) k)
    (c : Fin k) (i : Fin x) (j : Fin y) : ℕ :=
  (Finset.univ.filter fun p : Fin z × Fin z ↦
    χ (⟨i.1 * z + p.1.1, by have := i.isLt; have := p.1.isLt; nlinarith⟩,
       ⟨j.1 * z + p.2.1, by have := j.isLt; have := p.2.isLt; nlinarith⟩) = c).card

/-- Definitional unfolding of `subgridColorCount`. -/
theorem subgridColorCount_def {x y z k : ℕ} :
    @subgridColorCount x y z k = fun χ c i j ↦
      (Finset.univ.filter fun p : Fin z × Fin z ↦
        χ (⟨i.1 * z + p.1.1, by have := i.isLt; have := p.1.isLt; nlinarith⟩,
           ⟨j.1 * z + p.2.1, by have := j.isLt; have := p.2.isLt; nlinarith⟩) = c).card := by
  rfl

/-- Characterization of `subgridColorCount`. -/
theorem subgridColorCount_eq {x y z k : ℕ} (χ : GridColoring (x * z) (y * z) k)
    (c : Fin k) (i : Fin x) (j : Fin y) :
    subgridColorCount χ c i j =
      (Finset.univ.filter fun p : Fin z × Fin z ↦
        χ (⟨i.1 * z + p.1.1, by have := i.isLt; have := p.1.isLt; nlinarith⟩,
           ⟨j.1 * z + p.2.1, by have := j.isLt; have := p.2.isLt; nlinarith⟩) = c).card := by
  rfl

/-- Under a left-shift or right-shift pattern on block `(i, j)`, the total count of color `c` in
that `z × z` block equals `z * subgridFirstRowCount χ c i j` (`main.tex:1291`). -/
theorem subgridColorCount_eq_mul_subgridFirstRowCount {x y z k : ℕ}
    {χ : GridColoring (x * z) (y * z) k} {c : Fin k} {i : Fin x} {j : Fin y}
    (hshift : HasSubgridLeftShiftAt z i.1 j.1 χ ∨ HasSubgridRightShiftAt z i.1 j.1 χ) :
    subgridColorCount χ c i j = z * subgridFirstRowCount χ c i j := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp [subgridColorCount_eq]
  · have : NeZero z := ⟨hz.ne'⟩
    rw [subgridColorCount_eq, subgridFirstRowCount_eq]
    rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type]
    have hr_eq : ∀ r : Fin z,
        (∑ s : Fin z,
          (if χ (⟨i.1 * z + r.1, by have := i.isLt; have := r.isLt; nlinarith⟩,
                ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c
          then 1 else 0)) =
        ∑ s : Fin z,
          (if χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos s)⟩,
                ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c
          then 1 else 0) := by
      intro r
      have hri : i.1 * z + z ≤ x * z := by have := i.isLt; nlinarith
      have hcj : j.1 * z + z ≤ y * z := by have := j.isLt; nlinarith
      rcases hshift with hleft | hright
      · have hcongr : ∀ s : Fin z,
            χ (⟨i.1 * z + r.1, by have := i.isLt; have := r.isLt; nlinarith⟩,
               ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) =
            χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos (s + r))⟩,
               ⟨j.1 * z + (s + r).1, by have := j.isLt; have := (s + r).isLt; nlinarith⟩) :=
          fun s ↦ (hasSubgridLeftShiftAt_iff z i.1 j.1 χ).mp hleft hri hcj r s
        calc
          (∑ s : Fin z,
              (if χ (⟨i.1 * z + r.1, by have := i.isLt; have := r.isLt; nlinarith⟩,
                    ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c
              then 1 else 0))
            = ∑ s : Fin z,
                (if χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos (s + r))⟩,
                      ⟨j.1 * z + (s + r).1, by have := j.isLt; have := (s + r).isLt; nlinarith⟩)
                    = c
                then 1 else 0) := Finset.sum_congr rfl fun s _ ↦ by rw [hcongr s]
          _ = ∑ s : Fin z,
                (if χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos s)⟩,
                      ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c
                then 1 else 0) := Fintype.sum_equiv (Equiv.addRight r) _ _ fun _ ↦ rfl
      · have hcongr : ∀ s : Fin z,
            χ (⟨i.1 * z + r.1, by have := i.isLt; have := r.isLt; nlinarith⟩,
               ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) =
            χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos (s - r))⟩,
               ⟨j.1 * z + (s - r).1, by have := j.isLt; have := (s - r).isLt; nlinarith⟩) :=
          fun s ↦ (hasSubgridRightShiftAt_iff z i.1 j.1 χ).mp hright hri hcj r s
        calc
          (∑ s : Fin z,
              (if χ (⟨i.1 * z + r.1, by have := i.isLt; have := r.isLt; nlinarith⟩,
                    ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c
              then 1 else 0))
            = ∑ s : Fin z,
                (if χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos (s - r))⟩,
                      ⟨j.1 * z + (s - r).1, by have := j.isLt; have := (s - r).isLt; nlinarith⟩)
                    = c
                then 1 else 0) := Finset.sum_congr rfl fun s _ ↦ by rw [hcongr s]
          _ = ∑ s : Fin z,
                (if χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos s)⟩,
                      ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c
                then 1 else 0) := Fintype.sum_equiv (Equiv.subRight r) _ _ fun _ ↦ rfl
    simp_rw [hr_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Proposition `proposition:sum` (`main.tex:1297-1308`): in every block `(i, j)`, the first-row
color counts sum to `z`. -/
theorem sum_subgridFirstRowCount_eq {x y z k : ℕ} (χ : GridColoring (x * z) (y * z) k)
    (i : Fin x) (j : Fin y) :
    ∑ c : Fin k, subgridFirstRowCount χ c i j = z := by
  simp_rw [subgridFirstRowCount_eq]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun s : Fin z ↦
      χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos s)⟩,
         ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩))
    (s := Finset.univ) (t := Finset.univ) (fun s _ ↦ Finset.mem_univ _)
  simpa [Finset.card_univ, Fintype.card_fin] using h.symm

/-- Total cells of each color in block `(i, j)` sum to `z * z`. -/
theorem sum_subgridColorCount_eq {x y z k : ℕ} (χ : GridColoring (x * z) (y * z) k)
    (i : Fin x) (j : Fin y) :
    ∑ c : Fin k, subgridColorCount χ c i j = z * z := by
  simp_rw [subgridColorCount_eq]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin z × Fin z ↦
      χ (⟨i.1 * z + p.1.1, by have := i.isLt; have := p.1.isLt; nlinarith⟩,
         ⟨j.1 * z + p.2.1, by have := j.isLt; have := p.2.isLt; nlinarith⟩))
    (s := Finset.univ) (t := Finset.univ) (fun p _ ↦ Finset.mem_univ _)
  simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h.symm

/-! ### 3. Proposition `proposition:self` (`main.tex:1312-1323`, `4460`) -/

private lemma block_row_ne_of_ne {x z : ℕ} {i₁ i₂ : Fin x} (hne : i₁ ≠ i₂)
    (r₁ r₂ : Fin z) :
    (⟨i₁.1 * z + r₁.1, by have := i₁.isLt; have := r₁.isLt; nlinarith⟩ : Fin (x * z)) ≠
    ⟨i₂.1 * z + r₂.1, by have := i₂.isLt; have := r₂.isLt; nlinarith⟩ := by
  intro h
  have hv : i₁.1 * z + r₁.1 = i₂.1 * z + r₂.1 := Fin.mk.inj h
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have : i₁.1 * z + r₁.1 < i₂.1 * z + r₂.1 := by have hr₁ := r₁.isLt; nlinarith
    omega
  · have : i₂.1 * z + r₂.1 < i₁.1 * z + r₁.1 := by have hr₂ := r₂.isLt; nlinarith
    omega

private lemma block_col_ne_of_ne {y z : ℕ} {j₁ j₂ : Fin y} (hne : j₁ ≠ j₂)
    (s₁ s₂ : Fin z) :
    (⟨j₁.1 * z + s₁.1, by have := j₁.isLt; have := s₁.isLt; nlinarith⟩ : Fin (y * z)) ≠
    ⟨j₂.1 * z + s₂.1, by have := j₂.isLt; have := s₂.isLt; nlinarith⟩ := by
  intro h
  have hv : j₁.1 * z + s₁.1 = j₂.1 * z + s₂.1 := Fin.mk.inj h
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have : j₁.1 * z + s₁.1 < j₂.1 * z + s₂.1 := by have hs₁ := s₁.isLt; nlinarith
    omega
  · have : j₂.1 * z + s₂.1 < j₁.1 * z + s₁.1 := by have hs₂ := s₂.isLt; nlinarith
    omega

private lemma block_gap_collision {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    (hrect : IsRectFreeColoring χ) (hz : 0 < z) {j₁ j₂ : Fin y} {c : Fin k}
    {i₁ i₂ : Fin x} {a₁ b₁ a₂ b₂ : Fin z}
    (hcolne :
      (⟨j₁.1 * z + a₁.1, by have := j₁.isLt; have := a₁.isLt; nlinarith⟩ : Fin (y * z)) ≠
      ⟨j₂.1 * z + b₁.1, by have := j₂.isLt; have := b₁.isLt; nlinarith⟩)
    (hshift :
      (HasSubgridLeftShiftAt z i₂.1 j₁.1 χ ∧ HasSubgridLeftShiftAt z i₂.1 j₂.1 χ) ∨
      (HasSubgridRightShiftAt z i₂.1 j₁.1 χ ∧ HasSubgridRightShiftAt z i₂.1 j₂.1 χ))
    (ha₁ : χ (⟨i₁.1 * z, Nat.mul_lt_mul_of_pos_right i₁.isLt hz⟩,
              ⟨j₁.1 * z + a₁.1, by have := j₁.isLt; have := a₁.isLt; nlinarith⟩) = c)
    (hb₁ : χ (⟨i₁.1 * z, Nat.mul_lt_mul_of_pos_right i₁.isLt hz⟩,
              ⟨j₂.1 * z + b₁.1, by have := j₂.isLt; have := b₁.isLt; nlinarith⟩) = c)
    (ha₂ : χ (⟨i₂.1 * z, Nat.mul_lt_mul_of_pos_right i₂.isLt hz⟩,
              ⟨j₁.1 * z + a₂.1, by have := j₁.isLt; have := a₂.isLt; nlinarith⟩) = c)
    (hb₂ : χ (⟨i₂.1 * z, Nat.mul_lt_mul_of_pos_right i₂.isLt hz⟩,
              ⟨j₂.1 * z + b₂.1, by have := j₂.isLt; have := b₂.isLt; nlinarith⟩) = c)
    (hdiff : b₁ - a₁ = b₂ - a₂) :
    i₁ = i₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have : NeZero z := ⟨hz.ne'⟩
  have hri : i₂.1 * z + z ≤ x * z := by have := i₂.isLt; nlinarith
  have hcj₁ : j₁.1 * z + z ≤ y * z := by have := j₁.isLt; nlinarith
  have hcj₂ : j₂.1 * z + z ≤ y * z := by have := j₂.isLt; nlinarith
  by_cases hcond : i₁ = i₂ ∧ a₁ = a₂
  · rcases hcond with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    calc
      b₁ = b₁ - a₁ + a₁ := (sub_add_cancel b₁ a₁).symm
      _ = b₂ - a₁ + a₁ := by rw [hdiff]
      _ = b₂ := sub_add_cancel b₂ a₁
  · exfalso
    rcases hshift with ⟨hleft₁, hleft₂⟩ | ⟨hright₁, hright₂⟩
    · let r : Fin z := a₂ - a₁
      have hrowne :
          (⟨i₁.1 * z, Nat.mul_lt_mul_of_pos_right i₁.isLt hz⟩ : Fin (x * z)) ≠
          ⟨i₂.1 * z + r.1, by have := i₂.isLt; have := r.isLt; nlinarith⟩ := by
        by_cases hi : i₁ = i₂
        · subst hi
          have hr0 : r.1 ≠ 0 :=
            Fin.val_ne_of_ne (fin_sub_ne_zero fun h ↦ hcond ⟨rfl, h.symm⟩)
          intro h; have := Fin.mk.inj h; omega
        · simpa using block_row_ne_of_ne hi ⟨0, hz⟩ r
      have h1 := (hasSubgridLeftShiftAt_iff z i₂.1 j₁.1 χ).mp hleft₁ hri hcj₁ r a₁
      have h2 := (hasSubgridLeftShiftAt_iff z i₂.1 j₂.1 χ).mp hleft₂ hri hcj₂ r b₁
      have hb_sum : b₁ + r = b₂ := by
        calc
          b₁ + (a₂ - a₁) = (b₁ - a₁) + a₂ := by abel
          _ = (b₂ - a₂) + a₂ := by rw [hdiff]
          _ = b₂ := sub_add_cancel b₂ a₂
      have hca : (⟨j₁.1 * z + (a₁ + r).1, by have := j₁.isLt; have := (a₁ + r).isLt; nlinarith⟩ :
          Fin (y * z)) = ⟨j₁.1 * z + a₂.1, by have := j₁.isLt; have := a₂.isLt; nlinarith⟩ := by
        ext; simp [r, add_sub_cancel]
      have hcb : (⟨j₂.1 * z + (b₁ + r).1, by have := j₂.isLt; have := (b₁ + r).isLt; nlinarith⟩ :
          Fin (y * z)) = ⟨j₂.1 * z + b₂.1, by have := j₂.isLt; have := b₂.isLt; nlinarith⟩ := by
        ext; simp [hb_sum]
      rw [hca] at h1
      rw [hcb] at h2
      exact (isRectFreeColoring_iff χ).mp hrect hrowne hcolne
        (ha₁.trans hb₁.symm) (ha₁.trans (h1.trans ha₂).symm) (ha₁.trans (h2.trans hb₂).symm)
    · let r : Fin z := a₁ - a₂
      have hrowne :
          (⟨i₁.1 * z, Nat.mul_lt_mul_of_pos_right i₁.isLt hz⟩ : Fin (x * z)) ≠
          ⟨i₂.1 * z + r.1, by have := i₂.isLt; have := r.isLt; nlinarith⟩ := by
        by_cases hi : i₁ = i₂
        · subst hi
          have hr0 : r.1 ≠ 0 := Fin.val_ne_of_ne (fin_sub_ne_zero fun h ↦ hcond ⟨rfl, h⟩)
          intro h; have := Fin.mk.inj h; omega
        · simpa using block_row_ne_of_ne hi ⟨0, hz⟩ r
      have h1 := (hasSubgridRightShiftAt_iff z i₂.1 j₁.1 χ).mp hright₁ hri hcj₁ r a₁
      have h2 := (hasSubgridRightShiftAt_iff z i₂.1 j₂.1 χ).mp hright₂ hri hcj₂ r b₁
      have hb_sub : b₁ - r = b₂ := by
        calc
          b₁ - (a₁ - a₂) = (b₁ - a₁) + a₂ := by abel
          _ = (b₂ - a₂) + a₂ := by rw [hdiff]
          _ = b₂ := sub_add_cancel b₂ a₂
      have hca : (⟨j₁.1 * z + (a₁ - r).1, by have := j₁.isLt; have := (a₁ - r).isLt; nlinarith⟩ :
          Fin (y * z)) = ⟨j₁.1 * z + a₂.1, by have := j₁.isLt; have := a₂.isLt; nlinarith⟩ := by
        ext; simp [r, sub_sub_cancel]
      have hcb : (⟨j₂.1 * z + (b₁ - r).1, by have := j₂.isLt; have := (b₁ - r).isLt; nlinarith⟩ :
          Fin (y * z)) = ⟨j₂.1 * z + b₂.1, by have := j₂.isLt; have := b₂.isLt; nlinarith⟩ := by
        ext; simp [hb_sub]
      rw [hca] at h1
      rw [hcb] at h2
      exact (isRectFreeColoring_iff χ).mp hrect hrowne hcolne
        (ha₁.trans hb₁.symm) (ha₁.trans (h1.trans ha₂).symm) (ha₁.trans (h2.trans hb₂).symm)

private lemma self_pairs_injOn_and_card {x y z k : ℕ} [NeZero z]
    {χ : GridColoring (x * z) (y * z) k}
    (hrect : IsRectFreeColoring χ) (hshift : HasGridBothShift z χ)
    (hz : 0 < z) (c : Fin k) (j : Fin y) :
    let P : Finset (Σ _ : Fin x, Fin z × Fin z) :=
      Finset.univ.sigma fun i : Fin x ↦
        (Finset.univ.filter fun s : Fin z ↦
          χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt hz⟩,
             ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c).offDiag
    P.card = ∑ i : Fin x, ((subgridFirstRowCount χ c i j) ^ 2 - subgridFirstRowCount χ c i j) ∧
      Set.InjOn (fun p : Σ _ : Fin x, Fin z × Fin z ↦ p.2.2 - p.2.1) (P : Set _) ∧
      ∀ p ∈ P, p.2.2 - p.2.1 ≠ (0 : Fin z) := by
  intro P
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.offDiag_card, subgridFirstRowCount_eq, sq]
  · rintro ⟨i₁, ⟨a₁, b₁⟩⟩ hp₁ ⟨i₂, ⟨a₂, b₂⟩⟩ hp₂ hdiff
    simp only [P, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_offDiag,
      Finset.mem_filter, true_and] at hp₁ hp₂
    have hcolne :
        (⟨j.1 * z + a₁.1, by have := j.isLt; have := a₁.isLt; nlinarith⟩ : Fin (y * z)) ≠
        ⟨j.1 * z + b₁.1, by have := j.isLt; have := b₁.isLt; nlinarith⟩ := by
      intro h; have habv := Fin.val_ne_of_ne hp₁.2.2; have := Fin.mk.inj h; omega
    have hsh := ((hasGridBothShift_iff z χ).mp hshift i₂.1 j.1).imp
      (fun h ↦ And.intro h h) (fun h ↦ And.intro h h)
    rcases block_gap_collision hrect hz hcolne hsh hp₁.1 hp₁.2.1 hp₂.1 hp₂.2.1 hdiff with
      ⟨rfl, rfl, rfl⟩
    rfl
  · intro p hp
    simp only [P, Finset.mem_sigma, Finset.mem_univ, Finset.mem_offDiag, true_and] at hp
    exact fin_sub_ne_zero (Ne.symm hp.2.2)

/-- Proposition `proposition:self` (`main.tex:1312-1323`, `4460`) for odd subgrid size `z`:
for every color `c` and block-column `j`,
`∑ i, (v_{c,i,j}^2 - v_{c,i,j}) ≤ z - 1`. -/
theorem sum_sq_sub_le_of_odd {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    (hrect : IsRectFreeColoring χ) (hshift : HasGridBothShift z χ) (hz : Odd z)
    (c : Fin k) (j : Fin y) :
    ∑ i : Fin x, ((subgridFirstRowCount χ c i j) ^ 2 - subgridFirstRowCount χ c i j) ≤ z - 1 := by
  have hz_pos : 0 < z := hz.pos
  have : NeZero z := ⟨hz_pos.ne'⟩
  obtain ⟨hcard, hinj, hne0⟩ := self_pairs_injOn_and_card hrect hshift hz_pos c j
  rw [← hcard]
  have hle : (Finset.univ.sigma fun i : Fin x ↦
      (Finset.univ.filter fun s : Fin z ↦
        χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt hz_pos⟩,
           ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c).offDiag).card ≤
      (Finset.univ.erase (0 : Fin z)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p.2.2 - p.2.1) ?_ hinj
    intro p hp
    exact Finset.mem_erase.mpr ⟨hne0 p hp, Finset.mem_univ _⟩
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle

/-- Proposition `proposition:self` (`main.tex:1312-1323`, `4460`) for positive even `z`:
for every color `c` and block-column `j`,
`∑ i, (v_{c,i,j}^2 - v_{c,i,j}) ≤ z - 2`. -/
theorem sum_sq_sub_le_of_even {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    (hrect : IsRectFreeColoring χ) (hshift : HasGridBothShift z χ)
    (hz : Even z) (hz_pos : 0 < z) (c : Fin k) (j : Fin y) :
    ∑ i : Fin x, ((subgridFirstRowCount χ c i j) ^ 2 - subgridFirstRowCount χ c i j) ≤ z - 2 := by
  have : NeZero z := ⟨hz_pos.ne'⟩
  have hz2 : 2 ≤ z := by rcases hz with ⟨m, rfl⟩; omega
  let half : Fin z := ⟨z / 2, Nat.div_lt_self hz_pos (by omega)⟩
  have hhalf_ne0 : half ≠ 0 := by
    intro h; have : z / 2 = 0 := congrArg Fin.val h; omega
  have hhalf_add : half + half = 0 := by
    ext
    change (z / 2 + z / 2) % z = 0 % z
    rcases hz with ⟨m, rfl⟩
    have hm : (m + m) / 2 = m := by omega
    rw [hm, ← two_mul, Nat.mod_self, Nat.zero_mod]
  let P : Finset (Σ _ : Fin x, Fin z × Fin z) :=
    Finset.univ.sigma fun i : Fin x ↦
      (Finset.univ.filter fun s : Fin z ↦
        χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt hz_pos⟩,
           ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c).offDiag
  obtain ⟨hcard, hinj, hne0⟩ := self_pairs_injOn_and_card hrect hshift hz_pos c j
  have hne_half : ∀ p ∈ P, p.2.2 - p.2.1 ≠ half := by
    rintro ⟨i, ⟨a, b⟩⟩ hp hEq
    have hmem : (⟨i, (a, b)⟩ : Σ _ : Fin x, Fin z × Fin z) ∈ P := hp
    simp only [P, Finset.mem_sigma, Finset.mem_univ, Finset.mem_offDiag, Finset.mem_filter,
      true_and] at hp
    have hswap : (⟨i, (b, a)⟩ : Σ _ : Fin x, Fin z × Fin z) ∈ P := by
      simp only [P, Finset.mem_sigma, Finset.mem_univ, Finset.mem_offDiag, Finset.mem_filter,
        true_and]
      exact ⟨hp.2.1, hp.1, Ne.symm hp.2.2⟩
    have hneg_half : a - b = half := by
      calc
        a - b = -(b - a) := by abel
        _ = -half := by rw [hEq]
        _ = half := neg_eq_iff_add_eq_zero.mpr hhalf_add
    have hinj_eq := hinj hmem hswap (hEq.trans hneg_half.symm)
    exact hp.2.2 (congrArg (fun q ↦ q.2.1) hinj_eq)
  rw [← hcard]
  have hle : P.card ≤ ((Finset.univ.erase (0 : Fin z)).erase half).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p.2.2 - p.2.1) ?_ hinj
    intro p hp
    exact Finset.mem_erase.mpr
      ⟨hne_half p hp, Finset.mem_erase.mpr ⟨hne0 p hp, Finset.mem_univ _⟩⟩
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hhalf_ne0, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
  exact hle

/-! ### 4. Proposition `proposition:scalar_product` (`main.tex:1327-1363`) -/

private lemma dot_gap_collision {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    (hrect : IsRectFreeColoring χ)
    (hshift : HasGridRightShift z χ ∨ HasGridLeftShift z χ)
    (hz : 0 < z) {j₁ j₂ : Fin y} (hne : j₁ ≠ j₂) (c : Fin k)
    {i₁ i₂ : Fin x} {a₁ a₂ b₁ b₂ : Fin z}
    (ha₁ : χ (⟨i₁.1 * z, Nat.mul_lt_mul_of_pos_right i₁.isLt hz⟩,
              ⟨j₁.1 * z + a₁.1, by have := j₁.isLt; have := a₁.isLt; nlinarith⟩) = c)
    (hb₁ : χ (⟨i₁.1 * z, Nat.mul_lt_mul_of_pos_right i₁.isLt hz⟩,
              ⟨j₂.1 * z + b₁.1, by have := j₂.isLt; have := b₁.isLt; nlinarith⟩) = c)
    (ha₂ : χ (⟨i₂.1 * z, Nat.mul_lt_mul_of_pos_right i₂.isLt hz⟩,
              ⟨j₁.1 * z + a₂.1, by have := j₁.isLt; have := a₂.isLt; nlinarith⟩) = c)
    (hb₂ : χ (⟨i₂.1 * z, Nat.mul_lt_mul_of_pos_right i₂.isLt hz⟩,
              ⟨j₂.1 * z + b₂.1, by have := j₂.isLt; have := b₂.isLt; nlinarith⟩) = c)
    (hdiff : b₁ - a₁ = b₂ - a₂) :
    i₁ = i₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hsh :
      (HasSubgridLeftShiftAt z i₂.1 j₁.1 χ ∧ HasSubgridLeftShiftAt z i₂.1 j₂.1 χ) ∨
      (HasSubgridRightShiftAt z i₂.1 j₁.1 χ ∧ HasSubgridRightShiftAt z i₂.1 j₂.1 χ) := by
    rcases hshift with hright | hleft
    · exact Or.inr ⟨(hasGridRightShift_iff z χ).mp hright i₂.1 j₁.1,
        (hasGridRightShift_iff z χ).mp hright i₂.1 j₂.1⟩
    · exact Or.inl ⟨(hasGridLeftShift_iff z χ).mp hleft i₂.1 j₁.1,
        (hasGridLeftShift_iff z χ).mp hleft i₂.1 j₂.1⟩
  exact block_gap_collision hrect hz (block_col_ne_of_ne hne a₁ b₁) hsh ha₁ hb₁ ha₂ hb₂ hdiff

/-- Proposition `proposition:scalar_product` (`main.tex:1327-1363`): for any color `c` and
distinct block-columns `j₁ ≠ j₂`, the dot product of column count vectors satisfies
`∑ i, v_{c,i,j₁} * v_{c,i,j₂} ≤ z`. -/
theorem dotProduct_subgridFirstRowCount_le {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    (hrect : IsRectFreeColoring χ) (hshift : HasGridRightShift z χ ∨ HasGridLeftShift z χ)
    {j₁ j₂ : Fin y} (hne : j₁ ≠ j₂) (c : Fin k) :
    ∑ i : Fin x, subgridFirstRowCount χ c i j₁ * subgridFirstRowCount χ c i j₂ ≤ z := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp [subgridFirstRowCount_eq]
  · let Q : Finset (Σ _ : Fin x, Fin z × Fin z) :=
      Finset.univ.sigma fun i : Fin x ↦
        (Finset.univ.filter fun a : Fin z ↦
          χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt hz⟩,
             ⟨j₁.1 * z + a.1, by have := j₁.isLt; have := a.isLt; nlinarith⟩) = c) ×ˢ
        (Finset.univ.filter fun b : Fin z ↦
          χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt hz⟩,
             ⟨j₂.1 * z + b.1, by have := j₂.isLt; have := b.isLt; nlinarith⟩) = c)
    have hcard : Q.card =
        ∑ i : Fin x, subgridFirstRowCount χ c i j₁ * subgridFirstRowCount χ c i j₂ := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_product, subgridFirstRowCount_eq, subgridFirstRowCount_eq]
    have hinj : Set.InjOn (fun p : Σ _ : Fin x, Fin z × Fin z ↦ p.2.2 - p.2.1) (Q : Set _) := by
      rintro ⟨i₁, ⟨a₁, b₁⟩⟩ hp₁ ⟨i₂, ⟨a₂, b₂⟩⟩ hp₂ hdiff
      simp only [Q, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product,
        Finset.mem_filter, true_and] at hp₁ hp₂
      rcases dot_gap_collision hrect hshift hz hne c hp₁.1 hp₁.2 hp₂.1 hp₂.2 hdiff with
        ⟨rfl, rfl, rfl⟩
      rfl
    have hle : Q.card ≤ (Finset.univ : Finset (Fin z)).card :=
      Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa [hcard, Finset.card_univ, Fintype.card_fin] using hle

/-! ### 5. Row-vector duals via transposition (`main.tex:1372`) -/

private lemma hasSubgridLeftShiftAt_transpose {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    {i j : ℕ} (h : HasSubgridLeftShiftAt z i j χ) :
    HasSubgridLeftShiftAt z j i (transposeColoring χ) := by
  rw [hasSubgridLeftShiftAt_iff] at h ⊢
  intro hc hr r c
  have hz : 0 < z := Fin.pos r
  have : NeZero z := ⟨hz.ne'⟩
  rw [transposeColoring_apply, transposeColoring_apply]
  have h1 := h hr hc c r
  have h2 := h hr hc (c + r) 0
  have hcoord0 :
      (⟨j * z + (0 : Fin z).1, by omega⟩ : Fin (y * z)) = ⟨j * z, by omega⟩ := by
    ext; simp
  have hcoord1 :
      (⟨j * z + ((0 : Fin z) + (c + r)).1,
        by have := ((0 : Fin z) + (c + r)).isLt; omega⟩ : Fin (y * z)) =
      ⟨j * z + (r + c).1, by have := (r + c).isLt; omega⟩ := by
    ext; simp [add_comm c r]
  rw [hcoord0, hcoord1] at h2
  exact h1.trans h2.symm

private lemma hasSubgridRightShiftAt_transpose {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    {i j : ℕ} (h : HasSubgridRightShiftAt z i j χ) :
    HasSubgridRightShiftAt z j i (transposeColoring χ) := by
  rw [hasSubgridRightShiftAt_iff] at h ⊢
  intro hc hr r c
  have hz : 0 < z := Fin.pos r
  have : NeZero z := ⟨hz.ne'⟩
  rw [transposeColoring_apply, transposeColoring_apply]
  have h1 := h hr hc c r
  have h2 := h hr hc (c - r) 0
  have hsub : (0 : Fin z) - (c - r) = r - c := by abel
  have hcoord0 :
      (⟨j * z + (0 : Fin z).1, by omega⟩ : Fin (y * z)) = ⟨j * z, by omega⟩ := by
    ext; simp
  have hcoord1 :
      (⟨j * z + ((0 : Fin z) - (c - r)).1,
        by have := ((0 : Fin z) - (c - r)).isLt; omega⟩ : Fin (y * z)) =
      ⟨j * z + (r - c).1, by have := (r - c).isLt; omega⟩ := by
    ext; simp [hsub]
  rw [hcoord0, hcoord1] at h2
  exact h1.trans h2.symm

/-- Transposition preserves `HasGridLeftShift`. -/
theorem hasGridLeftShift_transpose {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    (h : HasGridLeftShift z χ) : HasGridLeftShift z (transposeColoring χ) := by
  rw [hasGridLeftShift_iff] at h ⊢
  intro bc br
  exact hasSubgridLeftShiftAt_transpose (h br bc)

/-- Transposition preserves `HasGridBothShift`. -/
theorem hasGridBothShift_transpose {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    (h : HasGridBothShift z χ) : HasGridBothShift z (transposeColoring χ) := by
  rw [hasGridBothShift_iff] at h ⊢
  intro bc br
  rcases h br bc with hleft | hright
  · exact Or.inl (hasSubgridLeftShiftAt_transpose hleft)
  · exact Or.inr (hasSubgridRightShiftAt_transpose hright)

/-- Under a left-shift or right-shift pattern on block `(i, j)`, the first-row count of color `c`
is invariant under grid transposition. -/
theorem subgridFirstRowCount_transpose {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    {c : Fin k} {i : Fin x} {j : Fin y}
    (hshift : HasSubgridLeftShiftAt z i.1 j.1 χ ∨ HasSubgridRightShiftAt z i.1 j.1 χ) :
    subgridFirstRowCount (transposeColoring χ) c j i = subgridFirstRowCount χ c i j := by
  rw [subgridFirstRowCount_eq, subgridFirstRowCount_eq, Finset.card_filter, Finset.card_filter]
  have hri : i.1 * z + z ≤ x * z := by have := i.isLt; nlinarith
  have hcj : j.1 * z + z ≤ y * z := by have := j.isLt; nlinarith
  rcases hshift with hleft | hright
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hz : 0 < z := Fin.pos r
    have : NeZero z := ⟨hz.ne'⟩
    rw [transposeColoring_apply]
    have hspec := (hasSubgridLeftShiftAt_iff z i.1 j.1 χ).mp hleft hri hcj r ⟨0, hz⟩
    have hcoord0 :
        (⟨j.1 * z + (⟨0, hz⟩ : Fin z).1, by have := j.isLt; nlinarith⟩ : Fin (y * z)) =
        ⟨j.1 * z, Nat.mul_lt_mul_of_pos_right j.isLt hz⟩ := by
      ext; simp
    have hcoordr :
        (⟨j.1 * z + ((⟨0, hz⟩ : Fin z) + r).1,
          by have := j.isLt; have := ((⟨0, hz⟩ : Fin z) + r).isLt; nlinarith⟩ :
          Fin (y * z)) =
        ⟨j.1 * z + r.1, by have := j.isLt; have := r.isLt; nlinarith⟩ := by
      have h0 : (⟨0, hz⟩ : Fin z) = 0 := rfl
      ext; simp [h0]
    rw [hcoord0, hcoordr] at hspec
    rw [hspec]
  · have hstep : ∀ r : Fin z,
        (transposeColoring χ) (⟨j.1 * z, Nat.mul_lt_mul_of_pos_right j.isLt (Fin.pos r)⟩,
          ⟨i.1 * z + r.1, by have := i.isLt; have := r.isLt; nlinarith⟩) =
        χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos (-r))⟩,
          ⟨j.1 * z + (-r).1, by have := j.isLt; have := (-r).isLt; nlinarith⟩) := by
      intro r
      have hz : 0 < z := Fin.pos r
      have : NeZero z := ⟨hz.ne'⟩
      rw [transposeColoring_apply]
      have hspec := (hasSubgridRightShiftAt_iff z i.1 j.1 χ).mp hright hri hcj r ⟨0, hz⟩
      have hcoord0 :
          (⟨j.1 * z + (⟨0, hz⟩ : Fin z).1, by have := j.isLt; nlinarith⟩ : Fin (y * z)) =
          ⟨j.1 * z, Nat.mul_lt_mul_of_pos_right j.isLt hz⟩ := by
        ext; simp
      have hcoordr :
          (⟨j.1 * z + ((⟨0, hz⟩ : Fin z) - r).1,
            by have := j.isLt; have := ((⟨0, hz⟩ : Fin z) - r).isLt; nlinarith⟩ :
            Fin (y * z)) =
          ⟨j.1 * z + (-r).1, by have := j.isLt; have := (-r).isLt; nlinarith⟩ := by
        have h0 : (⟨0, hz⟩ : Fin z) = 0 := rfl
        ext; simp [h0]
      rw [hcoord0, hcoordr] at hspec
      exact hspec
    calc
      (∑ r : Fin z,
          (if (transposeColoring χ)
              (⟨j.1 * z, Nat.mul_lt_mul_of_pos_right j.isLt (Fin.pos r)⟩,
               ⟨i.1 * z + r.1, by have := i.isLt; have := r.isLt; nlinarith⟩) = c
          then 1 else 0))
        = ∑ r : Fin z,
            (if χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos (-r))⟩,
                  ⟨j.1 * z + (-r).1, by have := j.isLt; have := (-r).isLt; nlinarith⟩) = c
            then 1 else 0) :=
          Finset.sum_congr rfl fun r _ ↦ congrArg (fun a ↦ if a = c then 1 else 0) (hstep r)
      _ = ∑ s : Fin z,
            (if χ (⟨i.1 * z, Nat.mul_lt_mul_of_pos_right i.isLt (Fin.pos s)⟩,
                  ⟨j.1 * z + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = c
            then 1 else 0) :=
          Fintype.sum_equiv (Equiv.neg (Fin z)) _ _ fun _ ↦ rfl

/-- Row-vector dual of `sum_sq_sub_le_of_odd` (`main.tex:1372`). -/
theorem sum_row_sq_sub_le_of_odd {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    (hrect : IsRectFreeColoring χ) (hshift : HasGridBothShift z χ) (hz : Odd z)
    (c : Fin k) (i : Fin x) :
    ∑ j : Fin y, ((subgridFirstRowCount χ c i j) ^ 2 - subgridFirstRowCount χ c i j) ≤ z - 1 := by
  have h := sum_sq_sub_le_of_odd (isRectFreeColoring_transposeColoring hrect)
    (hasGridBothShift_transpose hshift) hz c i
  have hcongr : ∀ j : Fin y,
      subgridFirstRowCount (transposeColoring χ) c j i = subgridFirstRowCount χ c i j :=
    fun j ↦ subgridFirstRowCount_transpose ((hasGridBothShift_iff z χ).mp hshift i.1 j.1)
  simpa [hcongr] using h

/-- Row-vector dual of `sum_sq_sub_le_of_even` (`main.tex:1372`). -/
theorem sum_row_sq_sub_le_of_even {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    (hrect : IsRectFreeColoring χ) (hshift : HasGridBothShift z χ)
    (hz : Even z) (hz_pos : 0 < z) (c : Fin k) (i : Fin x) :
    ∑ j : Fin y, ((subgridFirstRowCount χ c i j) ^ 2 - subgridFirstRowCount χ c i j) ≤ z - 2 := by
  have h := sum_sq_sub_le_of_even (isRectFreeColoring_transposeColoring hrect)
    (hasGridBothShift_transpose hshift) hz hz_pos c i
  have hcongr : ∀ j : Fin y,
      subgridFirstRowCount (transposeColoring χ) c j i = subgridFirstRowCount χ c i j :=
    fun j ↦ subgridFirstRowCount_transpose ((hasGridBothShift_iff z χ).mp hshift i.1 j.1)
  simpa [hcongr] using h

/-- Row-vector dual of `dotProduct_subgridFirstRowCount_le` (`main.tex:1372`). -/
theorem row_dotProduct_subgridFirstRowCount_le {x y z k : ℕ} {χ : GridColoring (x * z) (y * z) k}
    (hrect : IsRectFreeColoring χ) (hshift : HasGridRightShift z χ ∨ HasGridLeftShift z χ)
    {i₁ i₂ : Fin x} (hne : i₁ ≠ i₂) (c : Fin k) :
    ∑ j : Fin y, subgridFirstRowCount χ c i₁ j * subgridFirstRowCount χ c i₂ j ≤ z := by
  have hshiftT :
      HasGridRightShift z (transposeColoring χ) ∨ HasGridLeftShift z (transposeColoring χ) := by
    rcases hshift with hright | hleft
    · exact Or.inl (hasGridRightShift_transpose hright)
    · exact Or.inr (hasGridLeftShift_transpose hleft)
  have h := dotProduct_subgridFirstRowCount_le (isRectFreeColoring_transposeColoring hrect)
    hshiftT hne c
  have hcongr : ∀ (i : Fin x) (j : Fin y),
      subgridFirstRowCount (transposeColoring χ) c j i = subgridFirstRowCount χ c i j := by
    intro i j
    rcases hshift with hright | hleft
    · exact subgridFirstRowCount_transpose
        (Or.inr ((hasGridRightShift_iff z χ).mp hright i.1 j.1))
    · exact subgridFirstRowCount_transpose
        (Or.inl ((hasGridLeftShift_iff z χ).mp hleft i.1 j.1))
  simpa [hcongr] using h

/-! ### 6. Color distribution solutions and the `G_{16, 16}` remark (`main.tex:1369-1372`) -/

/-- A color distribution solution `(v_{c,i,j})` satisfying Propositions `proposition:sum`,
`proposition:self`, and `proposition:scalar_product` for both columns and rows
(`main.tex:1369-1372`). -/
def IsColorDistributionSolution (x y k z : ℕ) (v : Fin k → Fin x → Fin y → ℕ) : Prop :=
  (∀ (i : Fin x) (j : Fin y), ∑ c : Fin k, v c i j = z) ∧
  (Odd z → ∀ (c : Fin k) (j : Fin y), ∑ i : Fin x, ((v c i j) ^ 2 - v c i j) ≤ z - 1) ∧
  (Even z → 0 < z →
    ∀ (c : Fin k) (j : Fin y), ∑ i : Fin x, ((v c i j) ^ 2 - v c i j) ≤ z - 2) ∧
  (∀ (c : Fin k) {j₁ j₂ : Fin y}, j₁ ≠ j₂ → ∑ i : Fin x, v c i j₁ * v c i j₂ ≤ z) ∧
  (Odd z → ∀ (c : Fin k) (i : Fin x), ∑ j : Fin y, ((v c i j) ^ 2 - v c i j) ≤ z - 1) ∧
  (Even z → 0 < z →
    ∀ (c : Fin k) (i : Fin x), ∑ j : Fin y, ((v c i j) ^ 2 - v c i j) ≤ z - 2) ∧
  (∀ (c : Fin k) {i₁ i₂ : Fin x}, i₁ ≠ i₂ → ∑ j : Fin y, v c i₁ j * v c i₂ j ≤ z)

/-- Definitional unfolding of `IsColorDistributionSolution`. -/
theorem isColorDistributionSolution_def (x y k z : ℕ) (v : Fin k → Fin x → Fin y → ℕ) :
    IsColorDistributionSolution x y k z v =
      ((∀ (i : Fin x) (j : Fin y), ∑ c : Fin k, v c i j = z) ∧
      (Odd z → ∀ (c : Fin k) (j : Fin y), ∑ i : Fin x, ((v c i j) ^ 2 - v c i j) ≤ z - 1) ∧
      (Even z → 0 < z →
        ∀ (c : Fin k) (j : Fin y), ∑ i : Fin x, ((v c i j) ^ 2 - v c i j) ≤ z - 2) ∧
      (∀ (c : Fin k) {j₁ j₂ : Fin y}, j₁ ≠ j₂ → ∑ i : Fin x, v c i j₁ * v c i j₂ ≤ z) ∧
      (Odd z → ∀ (c : Fin k) (i : Fin x), ∑ j : Fin y, ((v c i j) ^ 2 - v c i j) ≤ z - 1) ∧
      (Even z → 0 < z →
        ∀ (c : Fin k) (i : Fin x), ∑ j : Fin y, ((v c i j) ^ 2 - v c i j) ≤ z - 2) ∧
      (∀ (c : Fin k) {i₁ i₂ : Fin x}, i₁ ≠ i₂ → ∑ j : Fin y, v c i₁ j * v c i₂ j ≤ z)) := by
  rfl

/-- Characterization of `IsColorDistributionSolution`. -/
theorem isColorDistributionSolution_iff (x y k z : ℕ) (v : Fin k → Fin x → Fin y → ℕ) :
    IsColorDistributionSolution x y k z v ↔
      (∀ (i : Fin x) (j : Fin y), ∑ c : Fin k, v c i j = z) ∧
      (Odd z → ∀ (c : Fin k) (j : Fin y), ∑ i : Fin x, ((v c i j) ^ 2 - v c i j) ≤ z - 1) ∧
      (Even z → 0 < z →
        ∀ (c : Fin k) (j : Fin y), ∑ i : Fin x, ((v c i j) ^ 2 - v c i j) ≤ z - 2) ∧
      (∀ (c : Fin k) {j₁ j₂ : Fin y}, j₁ ≠ j₂ → ∑ i : Fin x, v c i j₁ * v c i j₂ ≤ z) ∧
      (Odd z → ∀ (c : Fin k) (i : Fin x), ∑ j : Fin y, ((v c i j) ^ 2 - v c i j) ≤ z - 1) ∧
      (Even z → 0 < z →
        ∀ (c : Fin k) (i : Fin x), ∑ j : Fin y, ((v c i j) ^ 2 - v c i j) ≤ z - 2) ∧
      (∀ (c : Fin k) {i₁ i₂ : Fin x}, i₁ ≠ i₂ → ∑ j : Fin y, v c i₁ j * v c i₂ j ≤ z) := by
  rfl

/-- Any rectangle-free single-direction shift coloring induces a valid color distribution
solution via `subgridFirstRowCount`. -/
theorem isColorDistributionSolution_of_shift {x y z k : ℕ}
    {χ : GridColoring (x * z) (y * z) k}
    (hrect : IsRectFreeColoring χ)
    (hshift : HasGridRightShift z χ ∨ HasGridLeftShift z χ) :
    IsColorDistributionSolution x y k z (subgridFirstRowCount χ) := by
  have hboth : HasGridBothShift z χ := by
    rw [hasGridBothShift_iff]
    intro br bc
    rcases hshift with hright | hleft
    · exact Or.inr ((hasGridRightShift_iff z χ).mp hright br bc)
    · exact Or.inl ((hasGridLeftShift_iff z χ).mp hleft br bc)
  rw [isColorDistributionSolution_iff]
  exact ⟨sum_subgridFirstRowCount_eq χ,
    fun hz c j ↦ sum_sq_sub_le_of_odd hrect hboth hz c j,
    fun hz hz_pos c j ↦ sum_sq_sub_le_of_even hrect hboth hz hz_pos c j,
    fun c _ _ hne ↦ dotProduct_subgridFirstRowCount_le hrect hshift hne c,
    fun hz c i ↦ sum_row_sq_sub_le_of_odd hrect hboth hz c i,
    fun hz hz_pos c i ↦ sum_row_sq_sub_le_of_even hrect hboth hz hz_pos c i,
    fun c _ _ hne ↦ row_dotProduct_subgridFirstRowCount_le hrect hshift hne c⟩

/-- Remark (`main.tex:1369-1371`): the uniform matrix `v_{c,i,j} = 1` satisfies all color
distribution constraints for `G_{16, 16}` with `k = 4` and `z = 4`. -/
theorem uniformColorDist_4_4_4_4_valid :
    IsColorDistributionSolution 4 4 4 4 (fun _ _ _ ↦ 1) := by
  rw [isColorDistributionSolution_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _; simp
  · intro hodd; exact absurd hodd (by decide)
  · intro _ _ _ _; simp
  · intro _ _ _ _; simp
  · intro hodd; exact absurd hodd (by decide)
  · intro _ _ _ _; simp
  · intro _ _ _ _; simp

private lemma no_singleDir_shift_coloring_16_uniform :
    ¬ ∃ χ : GridColoring 16 16 4,
      IsRectFreeColoring χ ∧ (HasGridRightShift 4 χ ∨ HasGridLeftShift 4 χ) ∧
        ∀ (c i j : Fin 4), subgridFirstRowCount (z := 4) χ c i j = 1 := by
  rintro ⟨χ, hrect, hshift, hcount⟩
  let χ' : GridColoring (4 * 4) (4 * 4) 4 := χ
  have hpos : ∀ (i j : Fin 4), ∃ s : Fin 4,
      χ' (⟨i.1 * 4, by have := i.isLt; omega⟩,
          ⟨j.1 * 4 + s.1, by have := j.isLt; have := s.isLt; omega⟩) = 0 := by
    intro i j
    have hc := hcount 0 i j
    rw [subgridFirstRowCount_eq] at hc
    have hpos_card : 0 < (Finset.univ.filter fun s : Fin 4 ↦
        χ' (⟨i.1 * 4, by have := i.isLt; omega⟩,
            ⟨j.1 * 4 + s.1, by have := j.isLt; have := s.isLt; omega⟩) = 0).card := by
      rw [hc]; decide
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos_card
    exact ⟨s, (Finset.mem_filter.mp hs).2⟩
  choose pos hpos_eq using hpos
  let q : Fin 4 → Fin 4 → ZMod 4 := fun i j ↦ ((pos i j).1 : ZMod 4)
  have hdiff_sum : ∀ {j₁ j₂ : Fin 4}, j₁ ≠ j₂ →
      (∑ i : Fin 4, q i j₂) - ∑ i : Fin 4, q i j₁ = (2 : ZMod 4) := by
    intro j₁ j₂ hne
    have hinj : Function.Injective fun i : Fin 4 ↦ q i j₂ - q i j₁ := by
      intro i₁ i₂ heq
      have hfin_eq : pos i₁ j₂ - pos i₁ j₁ = pos i₂ j₂ - pos i₂ j₁ := by
        have hcast : (((pos i₁ j₂ - pos i₁ j₁ : Fin 4).1 : ℕ) : ZMod 4) =
            (((pos i₂ j₂ - pos i₂ j₁ : Fin 4).1 : ℕ) : ZMod 4) := by
          have hbridge : ∀ (a b : Fin 4),
              (((b - a : Fin 4).1 : ℕ) : ZMod 4) = (b.1 : ZMod 4) - (a.1 : ZMod 4) := by
            intro a b; fin_cases a <;> fin_cases b <;> decide
          simpa [hbridge, q] using heq
        have hval : (pos i₁ j₂ - pos i₁ j₁).1 = (pos i₂ j₂ - pos i₂ j₁).1 := by
          simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Fin.isLt _)] using
            congrArg ZMod.val hcast
        exact Fin.ext hval
      exact (dot_gap_collision (x := 4) (y := 4) (z := 4) (k := 4) hrect
        hshift (by decide) hne (0 : Fin 4)
        (hpos_eq i₁ j₁) (hpos_eq i₁ j₂) (hpos_eq i₂ j₁) (hpos_eq i₂ j₂) hfin_eq).1
    have hbij : Function.Bijective fun i : Fin 4 ↦ q i j₂ - q i j₁ :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩
    have hsum_all : ∑ i : Fin 4, (q i j₂ - q i j₁) = ∑ x : ZMod 4, x :=
      Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl
    have hzmod_sum : ∑ x : ZMod 4, x = (2 : ZMod 4) := by decide
    rw [← Finset.sum_sub_distrib, hsum_all, hzmod_sum]
  have h10 := hdiff_sum (show (0 : Fin 4) ≠ 1 by decide)
  have h21 := hdiff_sum (show (1 : Fin 4) ≠ 2 by decide)
  have h20 := hdiff_sum (show (0 : Fin 4) ≠ 2 by decide)
  have hzero : (2 : ZMod 4) = 0 := by
    calc
      (2 : ZMod 4) = (∑ i : Fin 4, q i 2) - ∑ i : Fin 4, q i 0 := h20.symm
      _ = ((∑ i : Fin 4, q i 2) - ∑ i : Fin 4, q i 1) +
            ((∑ i : Fin 4, q i 1) - ∑ i : Fin 4, q i 0) := by ring
      _ = (2 : ZMod 4) + 2 := by rw [h21, h10]
      _ = 0 := by decide
  exact absurd hzero (by decide)

/-- Remark (`main.tex:1369-1371`): despite `uniformColorDist_4_4_4_4_valid`, there is no
rectangle-free `4`-coloring of `G_{16, 16}` with right-shift `4`-subgrids and `v_{c,i,j} = 1`
everywhere (proved by `ZMod 4` sum parity across three distinct block-columns). -/
theorem no_rightShift_coloring_16_uniform :
    ¬ ∃ χ : GridColoring 16 16 4,
      IsRectFreeColoring χ ∧ HasGridRightShift 4 χ ∧
        ∀ (c i j : Fin 4), subgridFirstRowCount (z := 4) χ c i j = 1 :=
  fun ⟨χ, hrect, hright, hcount⟩ ↦
    no_singleDir_shift_coloring_16_uniform ⟨χ, hrect, Or.inl hright, hcount⟩

/-- Remark (`main.tex:1369-1371`): despite `uniformColorDist_4_4_4_4_valid`, there is no
rectangle-free `4`-coloring of `G_{16, 16}` with left-shift `4`-subgrids and `v_{c,i,j} = 1`
everywhere. -/
theorem no_leftShift_coloring_16_uniform :
    ¬ ∃ χ : GridColoring 16 16 4,
      IsRectFreeColoring χ ∧ HasGridLeftShift 4 χ ∧
        ∀ (c i j : Fin 4), subgridFirstRowCount (z := 4) χ c i j = 1 :=
  fun ⟨χ, hrect, hleft, hcount⟩ ↦
    no_singleDir_shift_coloring_16_uniform ⟨χ, hrect, Or.inr hleft, hcount⟩

/-! ### 7. Background bounds on `G_{m, k^2}` and `G_{m, k}` (`main.tex:743-745, 808`) -/

/-- Upper bound cited from Fenner et al. (`main.tex:743-745`): for `2 ≤ k` and `m > k^2 + k`,
the `m × k^2` grid is not `k`-colorable. Proved by summing the `Finset.IsRectFree.card_sq_le`
double-counting inequality over all `k` color classes and applying Cauchy–Schwarz. -/
theorem not_isGridColorable_of_gt_sq_add {m k : ℕ} (hk : 2 ≤ k) (hm : k * k + k < m) :
    ¬ IsGridColorable m (k * k) k := by
  rw [isGridColorable_iff]
  rintro ⟨χ, hrect⟩
  have hrf := (isRectFreeColoring_iff_colorClass_isRectFree χ).mp hrect
  let E : Fin k → Finset (Fin m × Fin (k * k)) :=
    fun c ↦ Finset.univ.filter fun p ↦ χ p = c
  have hsum_card : ∑ c : Fin k, (E c).card = m * (k * k) := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := χ) (s := Finset.univ) (t := Finset.univ) (fun p _ ↦ Finset.mem_univ _)
    simpa [E, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h.symm
  have hcs : (m * (k * k)) ^ 2 ≤ k * ∑ c : Fin k, (E c).card ^ 2 := by
    rw [← hsum_card]
    have hcs_int : (∑ c : Fin k, ((E c).card : ℤ)) ^ 2 ≤
        (k : ℤ) * ∑ c : Fin k, ((E c).card : ℤ) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℤ))
        (fun c ↦ ((E c).card : ℤ))
    exact_mod_cast hcs_int
  have hclass_sq : ∀ c : Fin k, (E c).card ^ 2 ≤ m * (E c).card + m * (k * k) * (k * k - 1) := by
    intro c
    let Eswap := (E c).map ⟨Prod.swap, Prod.swap_injective⟩
    have hsub : Eswap ⊆ (Finset.univ : Finset (Fin (k * k))) ×ˢ (Finset.univ : Finset (Fin m)) :=
      fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    have hbound := (Finset.IsRectFree.swap (hrf c)).card_sq_le hsub
    simpa [Eswap, Finset.card_map, Finset.card_univ, Fintype.card_fin] using hbound
  have hsum_sq : ∑ c : Fin k, (E c).card ^ 2 ≤
      m * (m * (k * k)) + k * (m * (k * k) * (k * k - 1)) := by
    calc
      ∑ c : Fin k, (E c).card ^ 2
        ≤ ∑ c : Fin k, (m * (E c).card + m * (k * k) * (k * k - 1)) :=
          Finset.sum_le_sum fun c _ ↦ hclass_sq c
      _ = m * (∑ c : Fin k, (E c).card) + k * (m * (k * k) * (k * k - 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = m * (m * (k * k)) + k * (m * (k * k) * (k * k - 1)) := by rw [hsum_card]
  have hquad : (m * (k * k)) ^ 2 ≤
      k * (m * (m * (k * k)) + k * (m * (k * k) * (k * k - 1))) :=
    hcs.trans (Nat.mul_le_mul_left k hsum_sq)
  have hpos_mk : 0 < m * (k * k) := by nlinarith
  have hred1 : m * (k * k) ≤ k * m + k * k * (k * k - 1) := by
    refine Nat.le_of_mul_le_mul_left ?_ hpos_mk
    calc
      m * (k * k) * (m * (k * k)) = (m * (k * k)) ^ 2 := by ring
      _ ≤ k * (m * (m * (k * k)) + k * (m * (k * k) * (k * k - 1))) := hquad
      _ = m * (k * k) * (k * m + k * k * (k * k - 1)) := by ring
  have hk_sq : k ≤ k * k := by nlinarith
  have hkk1 : 1 ≤ k * k := by nlinarith
  have hm_ub : m * (k * k - k) ≤ k * k * (k * k - 1) := by
    zify [hk_sq, hkk1] at hred1 ⊢
    linarith
  have hfactor : m * (k * (k - 1)) ≤ (k * k + k) * (k * (k - 1)) := by
    have h1 : k * k - k = k * (k - 1) := by
      zify [hk_sq, show 1 ≤ k by omega]
      ring
    have h2 : k * k * (k * k - 1) = (k * k + k) * (k * (k - 1)) := by
      zify [hkk1, show 1 ≤ k by omega]
      ring
    rwa [h1, h2] at hm_ub
  have hk1 : 1 ≤ k - 1 := by omega
  have hpos_kk : 0 < k * (k - 1) := by nlinarith
  have hm_le : m ≤ k * k + k := Nat.le_of_mul_le_mul_right hfactor hpos_kk
  omega

/-- Every `m × k` grid is trivially `k`-colorable by coloring cell `(i, j)` with color `j`
(`main.tex:743-745`). -/
theorem isGridColorable_cols_eq (m k : ℕ) : IsGridColorable m k k := by
  rw [isGridColorable_iff]
  refine ⟨fun p ↦ p.2, ?_⟩
  rw [isRectFreeColoring_iff]
  intro a c b d _ hbd h1 _ _
  exact hbd h1

private def fieldAffineGrid {F : Type*} [Ring F] : ((F × F) ⊕ F) × (F × F) → F
  | (Sum.inl (m, b), (x, y)) => y - (m * x + b)
  | (Sum.inr r, (x, _)) => r + x

private lemma fieldAffineGrid_rectFree {F : Type*} [Field F] :
    ∀ {ra rc : (F × F) ⊕ F} {cb cd : F × F}, ra ≠ rc → cb ≠ cd →
      fieldAffineGrid (ra, cb) = fieldAffineGrid (ra, cd) →
      fieldAffineGrid (ra, cb) = fieldAffineGrid (rc, cb) →
      fieldAffineGrid (ra, cb) = fieldAffineGrid (rc, cd) → False := by
  rintro (⟨m₁, b₁⟩ | r₁) (⟨m₂, b₂⟩ | r₂) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hrac hcbd h1 h2 h3
  · simp only [fieldAffineGrid] at h1 h2 h3
    have h4 : y₁ - (m₂ * x₁ + b₂) = y₂ - (m₂ * x₂ + b₂) := h2.symm.trans h3
    have hmul : (m₁ - m₂) * (x₁ - x₂) = 0 := by
      calc
        (m₁ - m₂) * (x₁ - x₂)
          = ((y₂ - (m₁ * x₂ + b₁)) - (y₁ - (m₁ * x₁ + b₁))) -
              ((y₂ - (m₂ * x₂ + b₂)) - (y₁ - (m₂ * x₁ + b₂))) := by ring
        _ = 0 := by rw [h1, h4, sub_self, sub_self, sub_zero]
    rcases mul_eq_zero.mp hmul with hm | hx
    · have hm_eq : m₁ = m₂ := sub_eq_zero.mp hm
      subst hm_eq
      have hb_eq : b₁ = b₂ := by
        rw [← sub_eq_zero]
        calc
          b₁ - b₂ = (y₁ - (m₁ * x₁ + b₂)) - (y₁ - (m₁ * x₁ + b₁)) := by ring
          _ = 0 := by rw [h2, sub_self]
      exact hrac (congrArg Sum.inl (Prod.ext rfl hb_eq))
    · have hx_eq : x₁ = x₂ := sub_eq_zero.mp hx
      subst hx_eq
      have hy_eq : y₁ = y₂ := by
        rw [← sub_eq_zero]
        calc
          y₁ - y₂ = (y₁ - (m₁ * x₁ + b₁)) - (y₂ - (m₁ * x₁ + b₁)) := by ring
          _ = 0 := by rw [h1, sub_self]
      exact hcbd (Prod.ext rfl hy_eq)
  · simp only [fieldAffineGrid] at h1 h2 h3
    have hx_eq : x₁ = x₂ := add_left_cancel (h2.symm.trans h3)
    subst hx_eq
    have hy_eq : y₁ = y₂ := by
      rw [← sub_eq_zero]
      calc
        y₁ - y₂ = (y₁ - (m₁ * x₁ + b₁)) - (y₂ - (m₁ * x₁ + b₁)) := by ring
        _ = 0 := by rw [h1, sub_self]
    exact hcbd (Prod.ext rfl hy_eq)
  · simp only [fieldAffineGrid] at h1 h2 h3
    have hx_eq : x₁ = x₂ := add_left_cancel h1
    subst hx_eq
    have h4 : y₁ - (m₂ * x₁ + b₂) = y₂ - (m₂ * x₁ + b₂) := h2.symm.trans h3
    have hy_eq : y₁ = y₂ := by
      rw [← sub_eq_zero]
      calc
        y₁ - y₂ = (y₁ - (m₂ * x₁ + b₂)) - (y₂ - (m₂ * x₁ + b₂)) := by ring
        _ = 0 := by rw [h4, sub_self]
    exact hcbd (Prod.ext rfl hy_eq)
  · simp only [fieldAffineGrid] at h2
    exact hrac (congrArg Sum.inr (add_right_cancel h2))

/-- Prime-power construction cited from Fenner et al. (`main.tex:745`): for any prime power `k`,
the `(k^2 + k) × k^2` grid is `k`-colorable via affine lines over `GF(k)` together with `k`
monochromatic vertical stripes. -/
theorem isGridColorable_sq_add_of_isPrimePow {k : ℕ} (hk : IsPrimePow k) :
    IsGridColorable (k * k + k) (k * k) k := by
  obtain ⟨p, n, hp, hn, hpn⟩ := (isPrimePow_nat_iff k).mp hk
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (GaloisField p n) = k := (GaloisField.card p n hn.ne').trans hpn
  let e : GaloisField p n ≃ Fin k := Finite.equivFinOfCardEq hcard
  let rowEquiv : Fin (k * k + k) ≃ (GaloisField p n × GaloisField p n) ⊕ GaloisField p n :=
    finSumFinEquiv.symm.trans
      (Equiv.sumCongr (finProdFinEquiv.symm.trans (Equiv.prodCongr e.symm e.symm)) e.symm)
  let colEquiv : Fin (k * k) ≃ GaloisField p n × GaloisField p n :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr e.symm e.symm)
  rw [isGridColorable_iff]
  refine ⟨fun p ↦ e (fieldAffineGrid (rowEquiv p.1, colEquiv p.2)), ?_⟩
  rw [isRectFreeColoring_iff]
  intro a c b d hac hbd h1 h2 h3
  exact fieldAffineGrid_rectFree (rowEquiv.injective.ne hac) (colEquiv.injective.ne hbd)
    (e.injective h1) (e.injective h2) (e.injective h3)

/-- Exact threshold from Fenner et al. (`main.tex:745`): for any prime power `k`,
`G_{k^2 + k, k^2}` is `k`-colorable whereas `G_{k^2 + k + 1, k^2}` is not. -/
theorem fenner_rectFree_grid_threshold {k : ℕ} (hk : IsPrimePow k) :
    IsGridColorable (k * k + k) (k * k) k ∧ ¬ IsGridColorable (k * k + k + 1) (k * k) k :=
  ⟨isGridColorable_sq_add_of_isPrimePow hk, not_isGridColorable_of_gt_sq_add hk.two_le (by omega)⟩

private lemma not_isGridColorable_square_of_pigeonhole {n k b : ℕ}
    (hsum_lt : k * b < n * n) (hquad : ∀ s : ℕ, b + 1 ≤ s → n * s + n * n * (n - 1) < s ^ 2) :
    ¬ IsGridColorable n n k := by
  rw [isGridColorable_iff]
  rintro ⟨χ, hrect⟩
  have hrf := (isRectFreeColoring_iff_colorClass_isRectFree χ).mp hrect
  let E : Fin k → Finset (Fin n × Fin n) := fun c ↦ Finset.univ.filter fun p ↦ χ p = c
  have hsum_card : ∑ c : Fin k, (E c).card = n * n := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := χ) (s := Finset.univ) (t := Finset.univ) (fun p _ ↦ Finset.mem_univ _)
    simpa [E, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h.symm
  have hex : ∃ c : Fin k, b + 1 ≤ (E c).card := by
    by_contra hno
    push Not at hno
    have hle : ∑ c : Fin k, (E c).card ≤ ∑ _c : Fin k, b :=
      Finset.sum_le_sum fun c _ ↦ Nat.lt_succ_iff.mp (hno c)
    rw [hsum_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  obtain ⟨c, hc⟩ := hex
  have hsub : (E c) ⊆ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) :=
    fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hbound : (E c).card ^ 2 ≤ n * (E c).card + n * n * (n - 1) := by
    simpa [Finset.card_univ, Fintype.card_fin] using (hrf c).card_sq_le hsub
  have hlt := hquad (E c).card hc
  omega

/-- Non-2-colorability of `G_{5, 5}`, establishing maximality of `G_{4, 4}` (`main.tex:808`). -/
theorem not_isGridColorable_5_5_2 : ¬ IsGridColorable 5 5 2 :=
  not_isGridColorable_square_of_pigeonhole (b := 12) (by decide) fun _ hs ↦ by nlinarith

/-- Non-3-colorability of `G_{11, 11}`, establishing maximality of `G_{10, 10}`
(`main.tex:808`). -/
theorem not_isGridColorable_11_11_3 : ¬ IsGridColorable 11 11 3 :=
  not_isGridColorable_square_of_pigeonhole (b := 40) (by decide) fun _ hs ↦ by nlinarith

end

end Papers.arxiv_2012_12582
