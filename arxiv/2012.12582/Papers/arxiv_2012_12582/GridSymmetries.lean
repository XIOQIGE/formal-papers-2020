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

public import Papers.arxiv_2012_12582.Defs

import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Nodup

/-!
# Grid Coloring Symmetries, Row-Pair Checker, and Shift Transformations

Symmetry invariance, `GridIso` equivalence and normal form, fast row-pair rectangle-freeness
checker, block row-reversal and transpose shift symmetries, top-two-row restriction, and matrix
equivalence for `arXiv:2012.12582v1` (standard Lean axioms).
-/

namespace Papers.arxiv_2012_12582

public section

/-! ### 1. Color-class bridge and fast row-pair rectangle-freeness checker -/

/-- Bridge to canonical `Finset.IsRectFree`: a coloring `χ` is rectangle-free iff every color
class `{p | χ p = col}` is rectangle-free as a subset of `Fin m × Fin n`. -/
theorem isRectFreeColoring_iff_colorClass_isRectFree {m n : ℕ} {α : Type*} [DecidableEq α]
    (χ : Fin m × Fin n → α) :
    IsRectFreeColoring χ ↔
      ∀ col : α, (Finset.univ.filter fun p : Fin m × Fin n ↦ χ p = col).IsRectFree := by
  rw [isRectFreeColoring_iff]
  constructor
  · intro h col a c b d hac hbd hab had hcb hcd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab had hcb hcd
    exact h hac hbd (hab.trans had.symm) (hab.trans hcb.symm) (hab.trans hcd.symm)
  · intro h a c b d hac hbd h1 h2 h3
    have hrect := h (χ (a, b)) hac hbd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrect
    exact hrect trivial h1.symm h2.symm h3.symm

/-- Ordered pairs `j₂ > j₁` appearing alongside `j₁` in color `c` across all rows `i`. -/
@[expose] def rowColorPairs {m n k : ℕ} (χ : GridColoring m n k) (c : Fin k) (j₁ : Fin n) :
    List (Fin n) :=
  (List.finRange m).flatMap fun i ↦
    if χ (i, j₁) == c then
      (List.finRange n).filter fun j₂ ↦ decide (j₁ < j₂) && (χ (i, j₂) == c)
    else []

private lemma count_rowColorPairs_eq {m n k : ℕ} (χ : GridColoring m n k)
    (c : Fin k) (j₁ j₂ : Fin n) :
    (rowColorPairs χ c j₁).count j₂ =
      ((List.finRange m).filter fun i ↦
        decide (j₁ < j₂ ∧ χ (i, j₁) = c ∧ χ (i, j₂) = c)).length := by
  classical
  simp only [rowColorPairs, List.count_flatMap]
  let rowList : Fin m → List (Fin n) := fun i ↦
    if χ (i, j₁) == c then
      (List.finRange n).filter fun x ↦ decide (j₁ < x) && (χ (i, x) == c)
    else []
  have hrow : ∀ i : Fin m, (rowList i).count j₂ =
      if j₁ < j₂ ∧ χ (i, j₁) = c ∧ χ (i, j₂) = c then 1 else 0 := by
    intro i; dsimp only [rowList]
    by_cases hc1 : χ (i, j₁) = c
    · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn (beq_iff_eq.mpr hc1)))]
      by_cases hj : j₁ < j₂
      · by_cases hc2 : χ (i, j₂) = c
        · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨hj, hc1, hc2⟩)),
            List.count_eq_one_of_mem ((List.nodup_finRange n).filter _)]
          simp [hj, hc2]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hc2 h.2.2)), List.count_eq_zero]
          intro hm; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq] at hm; exact hc2 hm.2.2
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h.1)), List.count_eq_zero]
        intro hm; simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hm; exact hj hm.2.1
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hc1 (beq_iff_eq.mp h))),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hc1 h.2.1)), List.count_nil]
  have hsum : ∀ l : List (Fin m), (l.map fun i ↦ (rowList i).count j₂).sum =
      (l.filter fun i ↦ decide (j₁ < j₂ ∧ χ (i, j₁) = c ∧ χ (i, j₂) = c)).length := by
    intro l
    induction l with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons, List.sum_cons, hrow i, List.filter_cons]
      split_ifs with h1 h2 h2
      · rw [List.length_cons, ih]; omega
      · exact False.elim (h2 (decide_eq_true h1))
      · exact False.elim (h1 (decide_eq_true_eq.mp h2))
      · rw [Nat.zero_add, ih]
  exact hsum (List.finRange m)

private lemma exists_two_of_filter_length_gt_one {α : Type*} (l : List α) (hl : l.Nodup)
    (p : α → Bool) (hlen : 1 < (l.filter p).length) :
    ∃ a b, a ≠ b ∧ p a = true ∧ p b = true := by
  have hnd : (l.filter p).Nodup := hl.filter p
  match hf : l.filter p with
  | [] => simp [hf] at hlen
  | [_] => simp [hf] at hlen
  | a :: b :: rest =>
    rw [hf, List.nodup_cons] at hnd
    exact ⟨a, b, fun h ↦ hnd.1 (h ▸ List.mem_cons_self),
      (List.mem_filter.mp (hf ▸ List.mem_cons_self)).2,
      (List.mem_filter.mp (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2⟩

private lemma two_le_length_of_mem_ne {α : Type*} {l : List α} {a c : α}
    (ha : a ∈ l) (hc : c ∈ l) (hne : a ≠ c) : 2 ≤ l.length := by
  classical
  have hcard : 2 ≤ l.toFinset.card :=
    Finset.one_lt_card.mpr ⟨a, List.mem_toFinset.mpr ha, c, List.mem_toFinset.mpr hc, hne⟩
  exact hcard.trans (List.toFinset_card_le l)

private lemma not_nodup_rowColorPairs_of_rect {m n k : ℕ} (χ : GridColoring m n k)
    {a c : Fin m} {b d : Fin n} (hac : a ≠ c) (hbd : b < d)
    (hab : χ (a, b) = χ (a, d)) (acb : χ (a, b) = χ (c, b)) (acd : χ (a, b) = χ (c, d)) :
    ¬ (rowColorPairs χ (χ (a, b)) b).Nodup := by
  rw [List.nodup_iff_count_le_one]; push Not; refine ⟨d, ?_⟩
  rw [count_rowColorPairs_eq]
  have ha : a ∈ (List.finRange m).filter fun i ↦
      decide (b < d ∧ χ (i, b) = χ (a, b) ∧ χ (i, d) = χ (a, b)) :=
    List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true ⟨hbd, rfl, hab.symm⟩⟩
  have hc : c ∈ (List.finRange m).filter fun i ↦
      decide (b < d ∧ χ (i, b) = χ (a, b) ∧ χ (i, d) = χ (a, b)) :=
    List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true ⟨hbd, acb.symm, acd.symm⟩⟩
  exact two_le_length_of_mem_ne ha hc hac

/-- Equivalence between rectangle-freeness and duplicate-freedom of `rowColorPairs`, enabling fast
kernel verification on grids up to `30 × 25`. -/
theorem isRectFreeColoring_iff_forall_nodup_rowColorPairs {m n k : ℕ} (χ : GridColoring m n k) :
    IsRectFreeColoring χ ↔ ∀ (c : Fin k) (j₁ : Fin n), (rowColorPairs χ c j₁).Nodup := by
  classical
  rw [isRectFreeColoring_iff]
  constructor
  · intro h c j₁
    rw [List.nodup_iff_count_le_one]; intro j₂; rw [count_rowColorPairs_eq]
    by_contra hgt
    have h1 : 1 < ((List.finRange m).filter fun i ↦
        decide (j₁ < j₂ ∧ χ (i, j₁) = c ∧ χ (i, j₂) = c)).length := by omega
    obtain ⟨i₁, i₂, hne, hi₁, hi₂⟩ :=
      exists_two_of_filter_length_gt_one (List.finRange m) (List.nodup_finRange m) _ h1
    simp only [decide_eq_true_eq] at hi₁ hi₂
    exact h hne (ne_of_lt hi₁.1) (hi₁.2.1.trans hi₁.2.2.symm)
      (hi₁.2.1.trans hi₂.2.1.symm) (hi₁.2.1.trans hi₂.2.2.symm)
  · intro h a c b d hac hbd hab acb acd
    rcases lt_or_gt_of_ne hbd with hlt | hlt
    · exact not_nodup_rowColorPairs_of_rect χ hac hlt hab acb acd (h (χ (a, b)) b)
    · exact not_nodup_rowColorPairs_of_rect χ hac hlt hab.symm
        (hab.symm.trans acd) (hab.symm.trans acb) (h (χ (a, d)) d)

/-- Fast checker corollary for concrete grids. -/
theorem isRectFreeColoring_of_rowColorPairs {m n k : ℕ} (χ : GridColoring m n k)
    (h : ∀ (c : Fin k) (j₁ : Fin n), (rowColorPairs χ c j₁).Nodup) :
    IsRectFreeColoring χ :=
  (isRectFreeColoring_iff_forall_nodup_rowColorPairs χ).mpr h

/-! ### 2. Symmetry invariance, `GridIso` equivalence, and normal form -/

theorem isRectFreeColoring_colorPerm {m n k : ℕ} (π : Equiv.Perm (Fin k))
    {χ : GridColoring m n k} (hχ : IsRectFreeColoring χ) :
    IsRectFreeColoring (colorPerm π χ) := by
  rw [isRectFreeColoring_iff] at hχ ⊢; intro a c b d hac hbd h1 h2 h3
  simp only [colorPerm_apply] at h1 h2 h3
  exact hχ hac hbd (π.injective h1) (π.injective h2) (π.injective h3)

theorem isRectFreeColoring_rowPerm {m n k : ℕ} (ρ : Equiv.Perm (Fin m))
    {χ : GridColoring m n k} (hχ : IsRectFreeColoring χ) :
    IsRectFreeColoring (rowPerm ρ χ) := by
  rw [isRectFreeColoring_iff] at hχ ⊢; intro a c b d hac hbd h1 h2 h3
  simp only [rowPerm_apply] at h1 h2 h3
  exact hχ (ρ.injective.ne hac) hbd h1 h2 h3

theorem isRectFreeColoring_colPerm {m n k : ℕ} (γ : Equiv.Perm (Fin n))
    {χ : GridColoring m n k} (hχ : IsRectFreeColoring χ) :
    IsRectFreeColoring (colPerm γ χ) := by
  rw [isRectFreeColoring_iff] at hχ ⊢; intro a c b d hac hbd h1 h2 h3
  simp only [colPerm_apply] at h1 h2 h3
  exact hχ hac (γ.injective.ne hbd) h1 h2 h3

theorem isRectFreeColoring_transposeColoring {m n k : ℕ}
    {χ : GridColoring m n k} (hχ : IsRectFreeColoring χ) :
    IsRectFreeColoring (transposeColoring χ) := by
  rw [isRectFreeColoring_iff] at hχ ⊢; intro a c b d hac hbd h1 h2 h3
  simp only [transposeColoring_apply] at h1 h2 h3
  exact hχ hbd hac h2 h1 h3

private theorem gridSymStep_symm {n k : ℕ} {χ₁ χ₂ : GridColoring n n k}
    (h : GridSymStep χ₁ χ₂) : GridSymStep χ₂ χ₁ := by
  rw [gridSymStep_iff] at h ⊢
  rcases h with ⟨π, rfl⟩ | ⟨ρ, rfl⟩ | ⟨γ, rfl⟩ | rfl
  · left; refine ⟨π⁻¹, ?_⟩; funext p; simp
  · right; left; refine ⟨ρ⁻¹, ?_⟩; funext ⟨i, j⟩; simp
  · right; right; left; refine ⟨γ⁻¹, ?_⟩; funext ⟨i, j⟩; simp
  · right; right; right; simp

theorem gridIso_refl {n k : ℕ} (χ : GridColoring n n k) : GridIso χ χ := by rw [gridIso_def]

theorem gridIso_symm {n k : ℕ} {χ₁ χ₂ : GridColoring n n k} (h : GridIso χ₁ χ₂) :
    GridIso χ₂ χ₁ := by
  rw [gridIso_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.trans (.single (gridSymStep_symm hs)) ih

theorem gridIso_trans {n k : ℕ} {χ₁ χ₂ χ₃ : GridColoring n n k}
    (h₁ : GridIso χ₁ χ₂) (h₂ : GridIso χ₂ χ₃) : GridIso χ₁ χ₃ := by
  rw [gridIso_def] at h₁ h₂ ⊢; exact Relation.ReflTransGen.trans h₁ h₂

/-- `GridIso` is an equivalence relation on `GridColoring n n k`. -/
theorem equivalence_gridIso (n k : ℕ) : Equivalence (GridIso (n := n) (k := k)) :=
  ⟨gridIso_refl, fun h ↦ gridIso_symm h, fun h₁ h₂ ↦ gridIso_trans h₁ h₂⟩

/-- Grid isomorphism preserves rectangle-freeness. -/
theorem GridIso.isRectFree {n k : ℕ} {χ₁ χ₂ : GridColoring n n k}
    (hiso : GridIso χ₁ χ₂) (h₁ : IsRectFreeColoring χ₁) : IsRectFreeColoring χ₂ := by
  rw [gridIso_def] at hiso
  induction hiso with
  | refl => exact h₁
  | tail _ hstep ih =>
    rw [gridSymStep_iff] at hstep
    rcases hstep with ⟨π, rfl⟩ | ⟨ρ, rfl⟩ | ⟨γ, rfl⟩ | rfl
    · exact isRectFreeColoring_colorPerm π ih
    · exact isRectFreeColoring_rowPerm ρ ih
    · exact isRectFreeColoring_colPerm γ ih
    · exact isRectFreeColoring_transposeColoring ih

/-- Canonical normal-form characterization of `GridIso`: two colorings of $G_{n, n}$ are
equivalent iff one is obtained from the other by a color permutation, row permutation, column
permutation, and at most one diagonal transposition. -/
theorem gridIso_iff_exists_perms {n k : ℕ} (χ₁ χ₂ : GridColoring n n k) :
    GridIso χ₁ χ₂ ↔
      ∃ (π : Equiv.Perm (Fin k)) (ρ γ : Equiv.Perm (Fin n)) (t : Bool),
        χ₂ =
          if t then transposeColoring (rowPerm ρ (colPerm γ (colorPerm π χ₁)))
          else rowPerm ρ (colPerm γ (colorPerm π χ₁)) := by
  rw [gridIso_def]
  constructor
  · intro h
    induction h with
    | refl => refine ⟨1, 1, 1, false, ?_⟩; funext ⟨i, j⟩; simp
    | tail _ hstep ih =>
      rcases ih with ⟨π, ρ, γ, t, rfl⟩
      rw [gridSymStep_iff] at hstep
      rcases hstep with ⟨π', rfl⟩ | ⟨ρ', rfl⟩ | ⟨γ', rfl⟩ | rfl
      · refine ⟨π' * π, ρ, γ, t, ?_⟩
        cases t <;> funext ⟨i, j⟩ <;> simp [Equiv.Perm.mul_apply]
      · cases t <;> [refine ⟨π, ρ * ρ', γ, false, ?_⟩; refine ⟨π, ρ, γ * ρ', true, ?_⟩] <;>
          funext ⟨i, j⟩ <;> simp [Equiv.Perm.mul_apply]
      · cases t <;> [refine ⟨π, ρ, γ * γ', false, ?_⟩; refine ⟨π, ρ * γ', γ, true, ?_⟩] <;>
          funext ⟨i, j⟩ <;> simp [Equiv.Perm.mul_apply]
      · refine ⟨π, ρ, γ, !t, ?_⟩; cases t <;> funext ⟨i, j⟩ <;> simp
  · rintro ⟨π, ρ, γ, t, rfl⟩
    have h1 : Relation.ReflTransGen GridSymStep χ₁ (colorPerm π χ₁) :=
      Relation.ReflTransGen.single ((gridSymStep_iff _ _).mpr (Or.inl ⟨π, rfl⟩))
    have h2 : Relation.ReflTransGen GridSymStep (colorPerm π χ₁)
        (colPerm γ (colorPerm π χ₁)) :=
      Relation.ReflTransGen.single ((gridSymStep_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨γ, rfl⟩))))
    have h3 : Relation.ReflTransGen GridSymStep (colPerm γ (colorPerm π χ₁))
        (rowPerm ρ (colPerm γ (colorPerm π χ₁))) :=
      Relation.ReflTransGen.single ((gridSymStep_iff _ _).mpr (Or.inr (Or.inl ⟨ρ, rfl⟩)))
    have hbase := Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.trans h2 h3)
    cases t
    · exact hbase
    · exact Relation.ReflTransGen.trans hbase
        (Relation.ReflTransGen.single ((gridSymStep_iff _ _).mpr (Or.inr (Or.inr (Or.inr rfl)))))

/-- Construct `GridIso` directly from explicit permutations. -/
theorem gridIso_of_perms {n k : ℕ} {χ₁ χ₂ : GridColoring n n k}
    (π : Equiv.Perm (Fin k)) (ρ γ : Equiv.Perm (Fin n)) (t : Bool)
    (h : χ₂ = if t then transposeColoring (rowPerm ρ (colPerm γ (colorPerm π χ₁)))
      else rowPerm ρ (colPerm γ (colorPerm π χ₁))) :
    GridIso χ₁ χ₂ :=
  (gridIso_iff_exists_perms χ₁ χ₂).mpr ⟨π, ρ, γ, t, h⟩

/-! ### 3. Block row reversal, transpose shift invariance, top rows, and matrix view -/

private def blockRowNegFun (m z : ℕ) (i : Fin m) : Fin m :=
  if hz : 0 < z then
    if _hi : (i.1 / z) * z + z ≤ m then
      ⟨(i.1 / z) * z + ((z - i.1 % z) % z), by have := Nat.mod_lt (z - i.1 % z) hz; omega⟩
    else i
  else i

private lemma blockRowNegFun_involutive (m z : ℕ) (i : Fin m) :
    blockRowNegFun m z (blockRowNegFun m z i) = i := by
  by_cases hz : 0 < z
  · by_cases hi : (i.1 / z) * z + z ≤ m
    · have hlt : (z - i.1 % z) % z < z := Nat.mod_lt _ hz
      have h1 : blockRowNegFun m z i = ⟨(i.1 / z) * z + ((z - i.1 % z) % z), by omega⟩ := by
        simp [blockRowNegFun, hz, hi]
      have hdiv : ((i.1 / z) * z + ((z - i.1 % z) % z)) / z = i.1 / z := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hz, Nat.div_eq_of_lt hlt, Nat.zero_add]
      have hmod : ((i.1 / z) * z + ((z - i.1 % z) % z)) % z = (z - i.1 % z) % z := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      rw [h1]; simp only [blockRowNegFun, hz, ↓reduceDIte, hdiv, hmod, hi]
      ext; dsimp
      have hm : i.1 % z < z := Nat.mod_lt _ hz
      have hdm : (i.1 / z) * z + i.1 % z = i.1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod i.1 z
      by_cases h0 : i.1 % z = 0
      · simp only [h0, Nat.sub_zero, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : z - i.1 % z < z),
          Nat.mod_eq_of_lt (by omega : z - (z - i.1 % z) < z)]; omega
    · simp [blockRowNegFun, hz, hi]
  · simp [blockRowNegFun, hz]

/-- Row-reversing involution within each `z`-block row (`r ↦ -r` mod `z`), used to convert
left-shift subgrids into right-shift subgrids (`main.tex:1252`). -/
def blockRowNegPerm (m z : ℕ) : Equiv.Perm (Fin m) where
  toFun := blockRowNegFun m z
  invFun := blockRowNegFun m z
  left_inv := blockRowNegFun_involutive m z
  right_inv := blockRowNegFun_involutive m z

private lemma blockRowNegPerm_apply_block {m z : ℕ} (hz : 0 < z) (br : ℕ) (r : Fin z)
    (hr : br * z + z ≤ m) :
    (blockRowNegPerm m z ⟨br * z + r.1, by have := r.isLt; omega⟩).1 =
      br * z + (-r : Fin z).1 := by
  have hdiv : (br * z + r.1) / z = br := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hz, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  have hmod : (br * z + r.1) % z = r.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  simp only [blockRowNegPerm, Equiv.coe_fn_mk, blockRowNegFun, hz, ↓reduceDIte, hdiv, hmod, hr]
  cases r with
  | mk rv hrv =>
    by_cases h0 : rv = 0
    · subst h0; simp [Fin.neg_def]
    · simp [Fin.neg_def, Nat.mod_eq_of_lt (show z - rv < z by omega)]

private lemma blockRowNegPerm_apply_zero {m z : ℕ} (hz : 0 < z) (br : ℕ) (h : br * z + z ≤ m) :
    blockRowNegPerm m z ⟨br * z, by omega⟩ = ⟨br * z, by omega⟩ := by
  ext; simpa [Fin.neg_def] using blockRowNegPerm_apply_block hz br ⟨0, hz⟩ h

/-- Reversing the rows inside each `z`-block converts left-shift subgrids to right-shift subgrids
(`main.tex:1252`). -/
theorem hasGridLeftShift_iff_rowPerm_rightShift {m n k : ℕ} (z : ℕ) (χ : GridColoring m n k) :
    HasGridLeftShift z χ ↔ HasGridRightShift z (rowPerm (blockRowNegPerm m z) χ) := by
  rw [hasGridLeftShift_iff, hasGridRightShift_iff]
  by_cases hz : 0 < z
  · have : NeZero z := ⟨hz.ne'⟩
    constructor <;> intro h br bc
    · rw [hasSubgridRightShiftAt_iff]; intro hr hc r c; rw [rowPerm_apply, rowPerm_apply]
      have heq_row : blockRowNegPerm m z ⟨br * z + r.1, by have := r.isLt; omega⟩ =
          ⟨br * z + (-r : Fin z).1, by have := (-r).isLt; omega⟩ :=
        Fin.ext (blockRowNegPerm_apply_block hz br r hr)
      rw [heq_row, blockRowNegPerm_apply_zero hz br hr]
      have hspec := (hasSubgridLeftShiftAt_iff z br bc χ).mp (h br bc) hr hc (-r) c
      have hcoord : (⟨bc * z + (c + -r).1, by have := (c + -r).isLt; omega⟩ : Fin n) =
          ⟨bc * z + (c - r).1, by have := (c - r).isLt; omega⟩ := by
        ext; dsimp; rw [sub_eq_add_neg]
      exact hspec.trans (congrArg (fun x ↦ χ (⟨br * z, by have := r.isLt; omega⟩, x)) hcoord)
    · rw [hasSubgridLeftShiftAt_iff]; intro hr hc r c
      have hspec := (hasSubgridRightShiftAt_iff z br bc _).mp (h br bc) hr hc (-r) c
      rw [rowPerm_apply, rowPerm_apply] at hspec
      have heq1 : blockRowNegPerm m z ⟨br * z + (-r : Fin z).1, by have := (-r).isLt; omega⟩ =
          ⟨br * z + r.1, by have := r.isLt; omega⟩ := by
        ext; simpa using blockRowNegPerm_apply_block hz br (-r) hr
      rw [heq1, blockRowNegPerm_apply_zero hz br hr] at hspec
      have hcoord : (⟨bc * z + (c - -r).1, by have := (c - -r).isLt; omega⟩ : Fin n) =
          ⟨bc * z + (c + r).1, by have := (c + r).isLt; omega⟩ := by
        ext; dsimp; rw [sub_neg_eq_add]
      exact hspec.trans (congrArg (fun x ↦ χ (⟨br * z, by have := r.isLt; omega⟩, x)) hcoord)
  · have hz0 : z = 0 := by omega
    subst hz0
    constructor <;> intro _ br bc <;>
      simp only [hasSubgridLeftShiftAt_iff, hasSubgridRightShiftAt_iff] <;>
      intro _ _ r <;> exact Fin.elim0 r

/-- Transposition preserves right-shift `z`-subgrids (`main.tex:1372`): if `χ` has right-shift
`z`-subgrids, so does `transposeColoring χ`. -/
theorem hasGridRightShift_transpose {m n k : ℕ} {z : ℕ} {χ : GridColoring m n k}
    (h : HasGridRightShift z χ) : HasGridRightShift z (transposeColoring χ) := by
  rw [hasGridRightShift_iff] at h ⊢; intro br bc; rw [hasSubgridRightShiftAt_iff]; intro hr hc r c
  have hz : 0 < z := Fin.pos r
  have : NeZero z := ⟨hz.ne'⟩
  rw [transposeColoring_apply, transposeColoring_apply]
  have h1 := (hasSubgridRightShiftAt_iff z bc br χ).mp (h bc br) hc hr c r
  have h2 := (hasSubgridRightShiftAt_iff z bc br χ).mp (h bc br) hc hr (c - r) 0
  have hsub : (0 : Fin z) - (c - r) = r - c := by abel
  have heq1 : (⟨br * z + ((0 : Fin z) - (c - r)).1,
      by have := ((0 : Fin z) - (c - r)).isLt; omega⟩ : Fin n) =
      ⟨br * z + (r - c).1, by have := (r - c).isLt; omega⟩ := by ext; simp [hsub]
  have h2' : χ (⟨bc * z + (c - r).1, by have := (c - r).isLt; omega⟩, ⟨br * z, by omega⟩) =
      χ (⟨bc * z, by have := (c - r).isLt; omega⟩,
      ⟨br * z + (r - c).1, by have := (r - c).isLt; omega⟩) := by simpa [heq1] using h2
  exact h1.trans h2'.symm

/-- Restriction of a coloring `χ : GridColoring m n k` to its top two rows `Fin 2 × Fin n`. -/
@[expose] def topTwoRows {m n k : ℕ} (hm : 2 ≤ m) (χ : GridColoring m n k) :
    GridColoring 2 n k :=
  fun p ↦ χ (⟨p.1.1, by have := p.1.isLt; omega⟩, p.2)

theorem topTwoRows_def {m n k : ℕ} (hm : 2 ≤ m) :
    @topTwoRows m n k hm = fun χ p ↦ χ (⟨p.1.1, by have := p.1.isLt; omega⟩, p.2) := by rfl

@[simp, grind =] theorem topTwoRows_apply {m n k : ℕ} (hm : 2 ≤ m)
    (χ : GridColoring m n k) (p : Fin 2 × Fin n) :
    topTwoRows hm χ p = χ (⟨p.1.1, by have := p.1.isLt; omega⟩, p.2) := by rfl

/-- Equivalence between `GridColoring m n k` and `Matrix (Fin m) (Fin n) (Fin k)`. -/
@[expose] def gridColoringEquivMatrix {m n k : ℕ} :
    GridColoring m n k ≃ Matrix (Fin m) (Fin n) (Fin k) where
  toFun χ := Matrix.of fun i j ↦ χ (i, j)
  invFun M := fun p ↦ M p.1 p.2
  left_inv χ := by funext ⟨i, j⟩; rfl
  right_inv M := by ext i j; rfl

@[simp, grind =] theorem gridColoringEquivMatrix_apply {m n k : ℕ}
    (χ : GridColoring m n k) (i : Fin m) (j : Fin n) :
    gridColoringEquivMatrix χ i j = χ (i, j) := by rfl

@[simp, grind =] theorem gridColoringEquivMatrix_symm_apply {m n k : ℕ}
    (M : Matrix (Fin m) (Fin n) (Fin k)) (p : Fin m × Fin n) :
    gridColoringEquivMatrix.symm M p = M p.1 p.2 := by rfl

end

end Papers.arxiv_2012_12582
