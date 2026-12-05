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

public import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation

/-!
# Core Definitions for Rectangle-Free Grid Colorings and Shift Patterns

Core definitions and decidability instances for `arXiv:2012.12582v1` (standard Lean axioms).
-/

namespace Papers.arxiv_2012_12582

public section

/-- A $k$-coloring of the $m \times n$ grid $G_{m, n}$. -/
abbrev GridColoring (m n k : ℕ) : Type := Fin m × Fin n → Fin k

/-- Predicate stating that a grid coloring `χ` contains a monochromatic rectangle. -/
def HasMonochromaticRect {m n : ℕ} {α : Type*} (χ : Fin m × Fin n → α) : Prop :=
  ∃ (a c : Fin m) (b d : Fin n), a ≠ c ∧ b ≠ d ∧
    χ (a, b) = χ (a, d) ∧ χ (a, b) = χ (c, b) ∧ χ (a, b) = χ (c, d)
theorem hasMonochromaticRect_def {m n : ℕ} {α : Type*} (χ : Fin m × Fin n → α) :
    HasMonochromaticRect χ = (∃ (a c : Fin m) (b d : Fin n), a ≠ c ∧ b ≠ d ∧
      χ (a, b) = χ (a, d) ∧ χ (a, b) = χ (c, b) ∧ χ (a, b) = χ (c, d)) := by rfl
@[simp, grind =] theorem hasMonochromaticRect_iff {m n : ℕ} {α : Type*}
    (χ : Fin m × Fin n → α) : HasMonochromaticRect χ ↔
      ∃ (a c : Fin m) (b d : Fin n), a ≠ c ∧ b ≠ d ∧
        χ (a, b) = χ (a, d) ∧ χ (a, b) = χ (c, b) ∧ χ (a, b) = χ (c, d) := by rfl

/-- A grid coloring is rectangle-free if it has no monochromatic rectangle. -/
def IsRectFreeColoring {m n : ℕ} {α : Type*} (χ : Fin m × Fin n → α) : Prop :=
  ¬ HasMonochromaticRect χ
theorem isRectFreeColoring_def {m n : ℕ} {α : Type*} (χ : Fin m × Fin n → α) :
    IsRectFreeColoring χ = ¬ HasMonochromaticRect χ := by rfl
theorem isRectFreeColoring_iff {m n : ℕ} {α : Type*} (χ : Fin m × Fin n → α) :
    IsRectFreeColoring χ ↔ ∀ ⦃a c : Fin m⦄ ⦃b d : Fin n⦄, a ≠ c → b ≠ d →
      χ (a, b) = χ (a, d) → χ (a, b) = χ (c, b) → χ (a, b) ≠ χ (c, d) := by
  rw [isRectFreeColoring_def, hasMonochromaticRect_def]
  exact ⟨fun h a c b d hac hbd h1 h2 h3 ↦ h ⟨a, c, b, d, hac, hbd, h1, h2, h3⟩,
    fun h ⟨a, c, b, d, hac, hbd, h1, h2, h3⟩ ↦ h hac hbd h1 h2 h3⟩

/-- An $m \times n$ grid $G_{m, n}$ is $k$-colorable if it admits a rectangle-free $k$-coloring. -/
def IsGridColorable (m n k : ℕ) : Prop := ∃ χ : GridColoring m n k, IsRectFreeColoring χ
theorem isGridColorable_def (m n k : ℕ) :
    IsGridColorable m n k = ∃ χ : GridColoring m n k, IsRectFreeColoring χ := by rfl
@[simp, grind =] theorem isGridColorable_iff (m n k : ℕ) :
    IsGridColorable m n k ↔ ∃ χ : GridColoring m n k, IsRectFreeColoring χ := by rfl

/-- Decidability of `HasMonochromaticRect` on finite grids. -/
instance instDecidableHasMonochromaticRect {m n : ℕ} {α : Type*} [DecidableEq α]
    (χ : Fin m × Fin n → α) : Decidable (HasMonochromaticRect χ) :=
  decidable_of_iff (∃ a : Fin m, ∃ c : Fin m, ∃ b : Fin n, ∃ d : Fin n, a ≠ c ∧ b ≠ d ∧
    χ (a, b) = χ (a, d) ∧ χ (a, b) = χ (c, b) ∧ χ (a, b) = χ (c, d))
    (hasMonochromaticRect_iff χ).symm

/-- Decidability of `IsRectFreeColoring` on finite grids. -/
instance instDecidableIsRectFreeColoring {m n : ℕ} {α : Type*} [DecidableEq α]
    (χ : Fin m × Fin n → α) : Decidable (IsRectFreeColoring χ) :=
  decidable_of_iff (¬ HasMonochromaticRect χ)
    ⟨fun h ↦ (isRectFreeColoring_def χ).mpr h, fun h ↦ (isRectFreeColoring_def χ).mp h⟩

/-- Permute the colors of a grid coloring by `π : Equiv.Perm (Fin k)`. -/
def colorPerm {m n k : ℕ} (π : Equiv.Perm (Fin k)) (χ : GridColoring m n k) :
    GridColoring m n k := fun p ↦ π (χ p)
@[simp, grind =] theorem colorPerm_apply {m n k : ℕ} (π : Equiv.Perm (Fin k))
    (χ : GridColoring m n k) (p : Fin m × Fin n) : colorPerm π χ p = π (χ p) := by rfl

/-- Permute the rows of a grid coloring by `ρ : Equiv.Perm (Fin m)`. -/
def rowPerm {m n k : ℕ} (ρ : Equiv.Perm (Fin m)) (χ : GridColoring m n k) :
    GridColoring m n k := fun p ↦ χ (ρ p.1, p.2)
@[simp, grind =] theorem rowPerm_apply {m n k : ℕ} (ρ : Equiv.Perm (Fin m))
    (χ : GridColoring m n k) (p : Fin m × Fin n) : rowPerm ρ χ p = χ (ρ p.1, p.2) := by rfl

/-- Permute the columns of a grid coloring by `γ : Equiv.Perm (Fin n)`. -/
def colPerm {m n k : ℕ} (γ : Equiv.Perm (Fin n)) (χ : GridColoring m n k) :
    GridColoring m n k := fun p ↦ χ (p.1, γ p.2)
@[simp, grind =] theorem colPerm_apply {m n k : ℕ} (γ : Equiv.Perm (Fin n))
    (χ : GridColoring m n k) (p : Fin m × Fin n) : colPerm γ χ p = χ (p.1, γ p.2) := by rfl

/-- Transpose a grid coloring along the main diagonal. -/
def transposeColoring {m n k : ℕ} (χ : GridColoring m n k) : GridColoring n m k :=
  fun p ↦ χ (p.2, p.1)
@[simp, grind =] theorem transposeColoring_apply {m n k : ℕ} (χ : GridColoring m n k)
    (p : Fin n × Fin m) : transposeColoring χ p = χ (p.2, p.1) := by rfl
@[simp] theorem transposeColoring_transposeColoring {m n k : ℕ} (χ : GridColoring m n k) :
    transposeColoring (transposeColoring χ) = χ := by funext ⟨i, j⟩; simp

/-- Single-step symmetry operation (*) on square grid colorings. -/
def GridSymStep {n k : ℕ} (χ₁ χ₂ : GridColoring n n k) : Prop :=
  (∃ π : Equiv.Perm (Fin k), χ₂ = colorPerm π χ₁) ∨
  (∃ ρ : Equiv.Perm (Fin n), χ₂ = rowPerm ρ χ₁) ∨
  (∃ γ : Equiv.Perm (Fin n), χ₂ = colPerm γ χ₁) ∨ (χ₂ = transposeColoring χ₁)
theorem gridSymStep_iff {n k : ℕ} (χ₁ χ₂ : GridColoring n n k) :
    GridSymStep χ₁ χ₂ ↔ (∃ π : Equiv.Perm (Fin k), χ₂ = colorPerm π χ₁) ∨
      (∃ ρ : Equiv.Perm (Fin n), χ₂ = rowPerm ρ χ₁) ∨
      (∃ γ : Equiv.Perm (Fin n), χ₂ = colPerm γ χ₁) ∨ (χ₂ = transposeColoring χ₁) := by rfl

/-- Equivalence relation $E$ (`def: iso`) on $[k]^{[n] \times [n]}$ generated by (*). -/
def GridIso {n k : ℕ} (χ₁ χ₂ : GridColoring n n k) : Prop :=
  Relation.ReflTransGen GridSymStep χ₁ χ₂
theorem gridIso_def {n k : ℕ} (χ₁ χ₂ : GridColoring n n k) :
    GridIso χ₁ χ₂ = Relation.ReflTransGen GridSymStep χ₁ χ₂ := by rfl

/-- The `(br, bc)` subgrid of size `z × z` in `χ` has the left-shift pattern. -/
def HasSubgridLeftShiftAt {m n k : ℕ} (z br bc : ℕ) (χ : GridColoring m n k) : Prop :=
  ∀ (hr : br * z + z ≤ m) (hc : bc * z + z ≤ n) (r c : Fin z),
    χ (⟨br * z + r.1, by have := r.isLt; omega⟩, ⟨bc * z + c.1, by have := c.isLt; omega⟩) =
    χ (⟨br * z, by have := r.isLt; omega⟩,
       ⟨bc * z + (c + r).1, by have := (c + r).isLt; omega⟩)
theorem hasSubgridLeftShiftAt_iff {m n k : ℕ} (z br bc : ℕ) (χ : GridColoring m n k) :
    HasSubgridLeftShiftAt z br bc χ ↔ ∀ (hr : br * z + z ≤ m) (hc : bc * z + z ≤ n)
      (r c : Fin z),
      χ (⟨br * z + r.1, by have := r.isLt; omega⟩, ⟨bc * z + c.1, by have := c.isLt; omega⟩) =
      χ (⟨br * z, by have := r.isLt; omega⟩,
         ⟨bc * z + (c + r).1, by have := (c + r).isLt; omega⟩) := by rfl

/-- The `(br, bc)` subgrid of size `z × z` in `χ` has the right-shift pattern. -/
def HasSubgridRightShiftAt {m n k : ℕ} (z br bc : ℕ) (χ : GridColoring m n k) : Prop :=
  ∀ (hr : br * z + z ≤ m) (hc : bc * z + z ≤ n) (r c : Fin z),
    χ (⟨br * z + r.1, by have := r.isLt; omega⟩, ⟨bc * z + c.1, by have := c.isLt; omega⟩) =
    χ (⟨br * z, by have := r.isLt; omega⟩,
       ⟨bc * z + (c - r).1, by have := (c - r).isLt; omega⟩)
theorem hasSubgridRightShiftAt_iff {m n k : ℕ} (z br bc : ℕ) (χ : GridColoring m n k) :
    HasSubgridRightShiftAt z br bc χ ↔ ∀ (hr : br * z + z ≤ m) (hc : bc * z + z ≤ n)
      (r c : Fin z),
      χ (⟨br * z + r.1, by have := r.isLt; omega⟩, ⟨bc * z + c.1, by have := c.isLt; omega⟩) =
      χ (⟨br * z, by have := r.isLt; omega⟩,
         ⟨bc * z + (c - r).1, by have := (c - r).isLt; omega⟩) := by rfl

/-- Every complete `z × z` subgrid of `χ` has the left-shift pattern. -/
def HasGridLeftShift {m n k : ℕ} (z : ℕ) (χ : GridColoring m n k) : Prop :=
  ∀ br bc : ℕ, HasSubgridLeftShiftAt z br bc χ
theorem hasGridLeftShift_iff {m n k : ℕ} (z : ℕ) (χ : GridColoring m n k) :
    HasGridLeftShift z χ ↔ ∀ br bc : ℕ, HasSubgridLeftShiftAt z br bc χ := by rfl

/-- Every complete `z × z` subgrid of `χ` has the right-shift pattern. -/
def HasGridRightShift {m n k : ℕ} (z : ℕ) (χ : GridColoring m n k) : Prop :=
  ∀ br bc : ℕ, HasSubgridRightShiftAt z br bc χ
theorem hasGridRightShift_iff {m n k : ℕ} (z : ℕ) (χ : GridColoring m n k) :
    HasGridRightShift z χ ↔ ∀ br bc : ℕ, HasSubgridRightShiftAt z br bc χ := by rfl

/-- Every complete `z × z` subgrid of `χ` has either a left-shift or a right-shift pattern. -/
def HasGridBothShift {m n k : ℕ} (z : ℕ) (χ : GridColoring m n k) : Prop :=
  ∀ br bc : ℕ, HasSubgridLeftShiftAt z br bc χ ∨ HasSubgridRightShiftAt z br bc χ
theorem hasGridBothShift_iff {m n k : ℕ} (z : ℕ) (χ : GridColoring m n k) :
    HasGridBothShift z χ ↔
      ∀ br bc : ℕ, HasSubgridLeftShiftAt z br bc χ ∨ HasSubgridRightShiftAt z br bc χ := by rfl

/-- A single `n × n` subgrid has the shift pattern (left or right). -/
def HasSingleSubgridShift {n k : ℕ} (χ : GridColoring n n k) : Prop :=
  HasSubgridLeftShiftAt n 0 0 χ ∨ HasSubgridRightShiftAt n 0 0 χ
theorem hasSingleSubgridShift_iff {n k : ℕ} (χ : GridColoring n n k) :
    HasSingleSubgridShift χ ↔
      HasSubgridLeftShiftAt n 0 0 χ ∨ HasSubgridRightShiftAt n 0 0 χ := by rfl

private lemma midgrid_lt {m z M b : ℕ} (s : ℕ) (hs : s < M / z) (hM : z ∣ M)
    (hb : b * M + M ≤ m) (i : Fin z) : (b * (M / z) + s) * z + i.1 < m := by
  have h := Nat.div_mul_cancel hM; have := i.isLt; nlinarith

/-- Midgrid left-shift pattern on `z`-subgrids within `M × M` midgrids. -/
def HasMidgridLeftShiftAt {m n k : ℕ} (z M mr mc : ℕ) (χ : GridColoring m n k) : Prop :=
  ∀ (hM : z ∣ M) (hr : mr * M + M ≤ m) (hc : mc * M + M ≤ n)
    (sr sc : Fin (M / z)) (i j : Fin z),
    χ (⟨(mr * (M / z) + sr.1) * z + i.1, midgrid_lt sr.1 sr.isLt hM hr i⟩,
       ⟨(mc * (M / z) + sc.1) * z + j.1, midgrid_lt sc.1 sc.isLt hM hc j⟩) =
    χ (⟨(mr * (M / z)) * z + i.1, midgrid_lt 0 sr.pos hM hr i⟩,
       ⟨(mc * (M / z) + (sc + sr).1) * z + j.1,
         midgrid_lt (sc + sr).1 (sc + sr).isLt hM hc j⟩)

/-- Midgrid right-shift pattern on `z`-subgrids within `M × M` midgrids. -/
def HasMidgridRightShiftAt {m n k : ℕ} (z M mr mc : ℕ) (χ : GridColoring m n k) : Prop :=
  ∀ (hM : z ∣ M) (hr : mr * M + M ≤ m) (hc : mc * M + M ≤ n)
    (sr sc : Fin (M / z)) (i j : Fin z),
    χ (⟨(mr * (M / z) + sr.1) * z + i.1, midgrid_lt sr.1 sr.isLt hM hr i⟩,
       ⟨(mc * (M / z) + sc.1) * z + j.1, midgrid_lt sc.1 sc.isLt hM hc j⟩) =
    χ (⟨(mr * (M / z)) * z + i.1, midgrid_lt 0 sr.pos hM hr i⟩,
       ⟨(mc * (M / z) + (sc - sr).1) * z + j.1,
         midgrid_lt (sc - sr).1 (sc - sr).isLt hM hc j⟩)

theorem hasMidgridLeftShiftAt_iff {m n k : ℕ} (z M mr mc : ℕ) (χ : GridColoring m n k) :
    HasMidgridLeftShiftAt z M mr mc χ ↔ ∀ (hM : z ∣ M) (hr : mr * M + M ≤ m)
      (hc : mc * M + M ≤ n) (sr sc : Fin (M / z)) (i j : Fin z),
      χ (⟨(mr * (M / z) + sr.1) * z + i.1,
        by have h := Nat.div_mul_cancel hM; have := sr.isLt; have := i.isLt; nlinarith⟩,
        ⟨(mc * (M / z) + sc.1) * z + j.1,
        by have h := Nat.div_mul_cancel hM; have := sc.isLt; have := j.isLt; nlinarith⟩) =
      χ (⟨(mr * (M / z)) * z + i.1,
        by have h := Nat.div_mul_cancel hM; have := sr.isLt; have := i.isLt; nlinarith⟩,
        ⟨(mc * (M / z) + (sc + sr).1) * z + j.1, by
        have h := Nat.div_mul_cancel hM; have := (sc + sr).isLt; have := j.isLt; nlinarith⟩) := by
  rfl

theorem hasMidgridRightShiftAt_iff {m n k : ℕ} (z M mr mc : ℕ) (χ : GridColoring m n k) :
    HasMidgridRightShiftAt z M mr mc χ ↔ ∀ (hM : z ∣ M) (hr : mr * M + M ≤ m)
      (hc : mc * M + M ≤ n) (sr sc : Fin (M / z)) (i j : Fin z),
      χ (⟨(mr * (M / z) + sr.1) * z + i.1,
        by have h := Nat.div_mul_cancel hM; have := sr.isLt; have := i.isLt; nlinarith⟩,
        ⟨(mc * (M / z) + sc.1) * z + j.1,
        by have h := Nat.div_mul_cancel hM; have := sc.isLt; have := j.isLt; nlinarith⟩) =
      χ (⟨(mr * (M / z)) * z + i.1,
        by have h := Nat.div_mul_cancel hM; have := sr.isLt; have := i.isLt; nlinarith⟩,
        ⟨(mc * (M / z) + (sc - sr).1) * z + j.1, by
        have h := Nat.div_mul_cancel hM; have := (sc - sr).isLt; have := j.isLt; nlinarith⟩) := by
  rfl

/-- Every complete `M × M` midgrid of `χ` has the left-shift pattern on `z`-subgrids. -/
def HasGridMidgridLeftShift {m n k : ℕ} (z M : ℕ) (χ : GridColoring m n k) : Prop :=
  ∀ mr mc : ℕ, HasMidgridLeftShiftAt z M mr mc χ
theorem hasGridMidgridLeftShift_iff {m n k : ℕ} (z M : ℕ) (χ : GridColoring m n k) :
    HasGridMidgridLeftShift z M χ ↔ ∀ mr mc : ℕ, HasMidgridLeftShiftAt z M mr mc χ := by rfl

/-- Every complete `M × M` midgrid of `χ` has either left-shift or right-shift on `z`-subgrids. -/
def HasGridMidgridBothShift {m n k : ℕ} (z M : ℕ) (χ : GridColoring m n k) : Prop :=
  ∀ mr mc : ℕ, HasMidgridLeftShiftAt z M mr mc χ ∨ HasMidgridRightShiftAt z M mr mc χ
theorem hasGridMidgridBothShift_iff {m n k : ℕ} (z M : ℕ) (χ : GridColoring m n k) :
    HasGridMidgridBothShift z M χ ↔
      ∀ mr mc : ℕ, HasMidgridLeftShiftAt z M mr mc χ ∨ HasMidgridRightShiftAt z M mr mc χ := by
  rfl

/-- A `k`-coloring of $G_{k^2 + k, k^2}$ has monochromatic stripes on the last $k$ rows. -/
def HasMonochromaticBottomStripes {k : ℕ} (χ : GridColoring (k * k + k) (k * k) k) : Prop :=
  ∃ π : Equiv.Perm (Fin k), ∀ (r j s : Fin k),
    χ (⟨k * k + r.1, by omega⟩,
       ⟨j.1 * k + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = π (r + j)
theorem hasMonochromaticBottomStripes_iff {k : ℕ}
    (χ : GridColoring (k * k + k) (k * k) k) : HasMonochromaticBottomStripes χ ↔
      ∃ π : Equiv.Perm (Fin k), ∀ (r j s : Fin k),
        χ (⟨k * k + r.1, by omega⟩,
           ⟨j.1 * k + s.1, by have := j.isLt; have := s.isLt; nlinarith⟩) = π (r + j) := by rfl

end

end Papers.arxiv_2012_12582
