module

/- Source paper attribution (adapted work):
   Adapted from Liam H. Harris, Stephanie Perkins, Paul A. Roach
   (https://arxiv.org/abs/2006.16014v1); copyright (c) 2020 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liam H. Harris, Stephanie Perkins, and Paul A.
Roach, "Bishop Independence on the Surface of a Square Prism", arXiv:2006.16014 (v1),
https://arxiv.org/abs/2006.16014v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2006_16014.Defs

/-!
# Canonical Diagonal Labels and Ray Classification on a Square Prism

This module constructs the canonical finite index type `DiagLabel n m` classifying all maximal
diagonals on the surface of an $n \times n \times m$ square prism, computes the exact total and
even-parity-refined label counts, and defines the closed-form square-to-label map
`diagId : PrismSquare n m × Bool → DiagLabel n m` via ray pullback to $z = 0$ and perimeter
reflection normalization. We prove parity preservation, step-invariance across all intra-face and
cross-edge diagonal steps, surjectivity for $1 \le n$ and $1 \le m$, square-face witness existence
for closed labels, and open-label behavior at all eight cuboid corners.

## Main declarations

* `Papers.arxiv_2006_16014.DiagLabel`, `Papers.arxiv_2006_16014.diagLabelEquiv`,
  `Papers.arxiv_2006_16014.instFintypeDiagLabel`: canonical finite diagonal label type.
* `Papers.arxiv_2006_16014.DiagLabel.isClosedLabel`,
  `Papers.arxiv_2006_16014.DiagLabel.parity`: closedness indicator and global vertex parity.
* `Papers.arxiv_2006_16014.card_diagLabel`, `Papers.arxiv_2006_16014.card_open_diagLabel`,
  `Papers.arxiv_2006_16014.card_parity_true_diagLabel_even_even`: exact total, open, and
  even-case $\mathfrak{P}$-parity diagonal label counts.
* `Papers.arxiv_2006_16014.diagLabelOfRay`, `Papers.arxiv_2006_16014.diagId`,
  `Papers.arxiv_2006_16014.parity_diagId`: ray normalization and canonical square-to-label map.
* `Papers.arxiv_2006_16014.diagId_leftSq_pos_step`,
  `Papers.arxiv_2006_16014.diagId_leftSq_neg_step`,
  `Papers.arxiv_2006_16014.diagId_rightSq_pos_step`,
  `Papers.arxiv_2006_16014.diagId_rightSq_neg_step`,
  `Papers.arxiv_2006_16014.diagId_rect_pos_step`,
  `Papers.arxiv_2006_16014.diagId_rect_neg_step`,
  `Papers.arxiv_2006_16014.diagId_leftSq_rect_edges`,
  `Papers.arxiv_2006_16014.diagId_rightSq_rect_edges`: step-invariance of `diagId`.
* `Papers.arxiv_2006_16014.diagId_surjective`,
  `Papers.arxiv_2006_16014.exists_leftSq_and_rightSq_of_isClosedLabel`,
  `Papers.arxiv_2006_16014.isClosedLabel_diagId_of_corner`: surjectivity, square-face witnesses
  for closed labels, and open-label classification at cuboid corners.

## Source correspondence

Formalizes `arXiv:2006.16014v1` (`Ind_SqPrism_Pre_Sub.tex`, lines 76--123 and 216--244):
* : `exists_leftSq_and_rightSq_of_isClosedLabel`.
* : `DiagLabel`, `card_open_diagLabel`, `card_diagLabel`,
  `diagId`, `isClosedLabel_diagId_of_corner`.
*  ($\mathfrak{P}$ vs $\mathfrak{Q}$ parity split):
  `parity_eq_false_of_open_even_even`, `parity_closedFirst_even_even`,
  `parity_closedSecond_even_even`, `card_parity_true_diagLabel_even_even`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2006_16014

/-! ### Canonical Diagonal Labels and Exact Enumeration -/

/-- Canonical index type classifying all maximal diagonals on the surface of an `n × n × m` square
prism (`12` open maximal diagonals and two closed cycle-set families). -/
inductive DiagLabel (n m : ℕ) : Type
  /-- Positive-slope major diagonal (`x = y`) on the left `n × n` square face (`z = 0`). -/
  | openLeftPos : DiagLabel n m
  /-- Negative-slope major diagonal (`x + y + 1 = n`) on the left `n × n` square face (`z = 0`). -/
  | openLeftNeg : DiagLabel n m
  /-- Positive-slope major diagonal (`x = y`) on the right `n × n` square face (`z = m`). -/
  | openRightPos : DiagLabel n m
  /-- Negative-slope major diagonal (`x + y + 1 = n`) on the right `n × n` square face (`z = m`). -/
  | openRightNeg : DiagLabel n m
  /-- Base open diagonal starting from `(q * n, 0)` in the positive perimeter direction. -/
  | openBase (q : Fin 4) : DiagLabel n m
  /-- Auxiliary open diagonal indexed by `q : Fin 4`. -/
  | openAux (q : Fin 4) : DiagLabel n m
  /-- Closed diagonal of the first cycle family (`j.1 + 1 + m % n < n`). -/
  | closedFirst (i : Fin (if Odd (m / n) then 4 else 2))
      (j : Fin (n - 1 - m % n)) : DiagLabel n m
  /-- Closed diagonal of the second cycle family (`n < d + m % n`). -/
  | closedSecond (i : Fin (if Odd (m / n) then 2 else 4))
      (j : Fin (m % n - 1)) : DiagLabel n m
  deriving DecidableEq, Repr

/-- Canonical equivalence decomposing `DiagLabel n m` into the disjoint sum of its eight
constructor families. -/
def diagLabelEquiv (n m : ℕ) :
    DiagLabel n m ≃
      Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin 4 ⊕ Fin 4 ⊕
        (Fin (if Odd (m / n) then 4 else 2) × Fin (n - 1 - m % n)) ⊕
        (Fin (if Odd (m / n) then 2 else 4) × Fin (m % n - 1)) where
  toFun
    | .openLeftPos => .inl () | .openLeftNeg => .inr (.inl ())
    | .openRightPos => .inr (.inr (.inl ())) | .openRightNeg => .inr (.inr (.inr (.inl ())))
    | .openBase q => .inr (.inr (.inr (.inr (.inl q))))
    | .openAux q => .inr (.inr (.inr (.inr (.inr (.inl q)))))
    | .closedFirst i j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j)))))))
    | .closedSecond i j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (i, j)))))))
  invFun
    | .inl () => .openLeftPos | .inr (.inl ()) => .openLeftNeg
    | .inr (.inr (.inl ())) => .openRightPos | .inr (.inr (.inr (.inl ()))) => .openRightNeg
    | .inr (.inr (.inr (.inr (.inl q)))) => .openBase q
    | .inr (.inr (.inr (.inr (.inr (.inl q))))) => .openAux q
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j))))))) => .closedFirst i j
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (i, j))))))) => .closedSecond i j
  left_inv L := by cases L <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | q | q | ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

/-- Finite enumeration of canonical diagonal labels on an `n × n × m` square prism. -/
instance instFintypeDiagLabel (n m : ℕ) : Fintype (DiagLabel n m) :=
  Fintype.ofEquiv _ (diagLabelEquiv n m).symm

/-- Boolean indicator returning `true` on the closed-diagonal constructors `closedFirst` and
`closedSecond`, and `false` on the six open-diagonal constructors. -/
def DiagLabel.isClosedLabel {n m : ℕ} : DiagLabel n m → Bool
  | .openLeftPos | .openLeftNeg | .openRightPos | .openRightNeg
  | .openBase _ | .openAux _ => false
  | .closedFirst _ _ | .closedSecond _ _ => true

/-- Unfolding characterization of `DiagLabel.isClosedLabel` by cases on `DiagLabel`. -/
theorem DiagLabel.isClosedLabel_def {n m : ℕ} (L : DiagLabel n m) :
    L.isClosedLabel =
      match L with
      | .openLeftPos | .openLeftNeg | .openRightPos | .openRightNeg
      | .openBase _ | .openAux _ => false
      | .closedFirst _ _ | .closedSecond _ _ => true := by cases L <;> rfl

/-- `openLeftPos` is an open diagonal label. -/
@[simp, grind =] lemma DiagLabel.isClosedLabel_openLeftPos {n m : ℕ} :
    (DiagLabel.openLeftPos (n := n) (m := m)).isClosedLabel = false := rfl
/-- `openLeftNeg` is an open diagonal label. -/
@[simp, grind =] lemma DiagLabel.isClosedLabel_openLeftNeg {n m : ℕ} :
    (DiagLabel.openLeftNeg (n := n) (m := m)).isClosedLabel = false := rfl
/-- `openRightPos` is an open diagonal label. -/
@[simp, grind =] lemma DiagLabel.isClosedLabel_openRightPos {n m : ℕ} :
    (DiagLabel.openRightPos (n := n) (m := m)).isClosedLabel = false := rfl
/-- `openRightNeg` is an open diagonal label. -/
@[simp, grind =] lemma DiagLabel.isClosedLabel_openRightNeg {n m : ℕ} :
    (DiagLabel.openRightNeg (n := n) (m := m)).isClosedLabel = false := rfl
/-- `openBase q` is an open diagonal label. -/
@[simp, grind =] lemma DiagLabel.isClosedLabel_openBase {n m : ℕ} (q : Fin 4) :
    (DiagLabel.openBase (n := n) (m := m) q).isClosedLabel = false := rfl
/-- `openAux q` is an open diagonal label. -/
@[simp, grind =] lemma DiagLabel.isClosedLabel_openAux {n m : ℕ} (q : Fin 4) :
    (DiagLabel.openAux (n := n) (m := m) q).isClosedLabel = false := rfl
/-- `closedFirst i j` is a closed diagonal label. -/
@[simp, grind =] lemma DiagLabel.isClosedLabel_closedFirst {n m : ℕ}
    (i : Fin (if Odd (m / n) then 4 else 2)) (j : Fin (n - 1 - m % n)) :
    (DiagLabel.closedFirst (n := n) (m := m) i j).isClosedLabel = true := rfl
/-- `closedSecond i j` is a closed diagonal label. -/
@[simp, grind =] lemma DiagLabel.isClosedLabel_closedSecond {n m : ℕ}
    (i : Fin (if Odd (m / n) then 2 else 4)) (j : Fin (m % n - 1)) :
    (DiagLabel.closedSecond (n := n) (m := m) i j).isClosedLabel = true := rfl

/-- The invariant 3D lattice vertex parity (`Bool`) associated with each canonical diagonal
label. -/
def DiagLabel.parity {n m : ℕ} : DiagLabel n m → Bool
  | .openLeftPos => false
  | .openLeftNeg => decide (Odd n)
  | .openRightPos => decide (Odd m)
  | .openRightNeg => decide (Odd (n + m))
  | .openBase q => decide (Odd (n + q.1 * n))
  | .openAux q =>
    if m % n = 0 then decide (Odd (n + q.1 * n)) else decide (Odd (n + q.1 * n + (n - m % n)))
  | .closedFirst i j => decide (Odd (n + i.1 * n + j.1 + 1))
  | .closedSecond i j => decide (Odd (n + i.1 * n + (n - m % n + 1 + j.1)))

/-- Unfolding characterization of `DiagLabel.parity` by cases on `DiagLabel`. -/
theorem DiagLabel.parity_def {n m : ℕ} (L : DiagLabel n m) :
    L.parity =
      match L with
      | .openLeftPos => false
      | .openLeftNeg => decide (Odd n)
      | .openRightPos => decide (Odd m)
      | .openRightNeg => decide (Odd (n + m))
      | .openBase q => decide (Odd (n + q.1 * n))
      | .openAux q =>
        if m % n = 0 then decide (Odd (n + q.1 * n)) else decide (Odd (n + q.1 * n + (n - m % n)))
      | .closedFirst i j => decide (Odd (n + i.1 * n + j.1 + 1))
      | .closedSecond i j => decide (Odd (n + i.1 * n + (n - m % n + 1 + j.1))) := by
  cases L <;> rfl

/-- Vertex parity of `openLeftPos`. -/
@[simp, grind =] lemma DiagLabel.parity_openLeftPos {n m : ℕ} :
    (DiagLabel.openLeftPos (n := n) (m := m)).parity = false := rfl
/-- Vertex parity of `openLeftNeg`. -/
@[simp, grind =] lemma DiagLabel.parity_openLeftNeg {n m : ℕ} :
    (DiagLabel.openLeftNeg (n := n) (m := m)).parity = decide (Odd n) := rfl
/-- Vertex parity of `openRightPos`. -/
@[simp, grind =] lemma DiagLabel.parity_openRightPos {n m : ℕ} :
    (DiagLabel.openRightPos (n := n) (m := m)).parity = decide (Odd m) := rfl
/-- Vertex parity of `openRightNeg`. -/
@[simp, grind =] lemma DiagLabel.parity_openRightNeg {n m : ℕ} :
    (DiagLabel.openRightNeg (n := n) (m := m)).parity = decide (Odd (n + m)) := rfl
/-- Vertex parity of `openBase q`. -/
@[simp, grind =] lemma DiagLabel.parity_openBase {n m : ℕ} (q : Fin 4) :
    (DiagLabel.openBase (n := n) (m := m) q).parity = decide (Odd (n + q.1 * n)) := rfl
/-- Vertex parity of `openAux q`. -/
@[simp, grind =] lemma DiagLabel.parity_openAux {n m : ℕ} (q : Fin 4) :
    (DiagLabel.openAux (n := n) (m := m) q).parity =
      if m % n = 0 then decide (Odd (n + q.1 * n))
      else decide (Odd (n + q.1 * n + (n - m % n))) := rfl
/-- Vertex parity of `closedFirst i j`. -/
@[simp, grind =] lemma DiagLabel.parity_closedFirst {n m : ℕ}
    (i : Fin (if Odd (m / n) then 4 else 2)) (j : Fin (n - 1 - m % n)) :
    (DiagLabel.closedFirst (n := n) (m := m) i j).parity =
      decide (Odd (n + i.1 * n + j.1 + 1)) := rfl
/-- Vertex parity of `closedSecond i j`. -/
@[simp, grind =] lemma DiagLabel.parity_closedSecond {n m : ℕ}
    (i : Fin (if Odd (m / n) then 2 else 4)) (j : Fin (m % n - 1)) :
    (DiagLabel.closedSecond (n := n) (m := m) i j).parity =
      decide (Odd (n + i.1 * n + (n - m % n + 1 + j.1))) := rfl

/-- Exact cardinality of `DiagLabel n m` for `1 ≤ n` in terms of `m / n` and `m % n`. -/
theorem card_diagLabel {n m : ℕ} (hn : 1 ≤ n) :
    Fintype.card (DiagLabel n m) =
      if Odd (m / n) then
        (if m % n = 0 then 4 * n + 8 else 4 * n - 2 * (m % n) + 6)
      else
        (if m % n = 0 then 2 * n + 10 else 2 * n + 2 * (m % n) + 6) := by
  rw [Fintype.card_congr (diagLabelEquiv n m)]
  have hmod : m % n < n := Nat.mod_lt m (by omega)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unique, Fintype.card_fin]
  split_ifs <;> omega

private def openDiagLabelEquiv (n m : ℕ) :
    {L : DiagLabel n m // L.isClosedLabel = false} ≃
      Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin 4 ⊕ Fin 4 where
  toFun
    | ⟨.openLeftPos, _⟩ => .inl () | ⟨.openLeftNeg, _⟩ => .inr (.inl ())
    | ⟨.openRightPos, _⟩ => .inr (.inr (.inl ()))
    | ⟨.openRightNeg, _⟩ => .inr (.inr (.inr (.inl ())))
    | ⟨.openBase q, _⟩ => .inr (.inr (.inr (.inr (.inl q))))
    | ⟨.openAux q, _⟩ => .inr (.inr (.inr (.inr (.inr q))))
    | ⟨.closedFirst _ _, h⟩ | ⟨.closedSecond _ _, h⟩ => nomatch h
  invFun
    | .inl () => ⟨.openLeftPos, rfl⟩ | .inr (.inl ()) => ⟨.openLeftNeg, rfl⟩
    | .inr (.inr (.inl ())) => ⟨.openRightPos, rfl⟩
    | .inr (.inr (.inr (.inl ()))) => ⟨.openRightNeg, rfl⟩
    | .inr (.inr (.inr (.inr (.inl q)))) => ⟨.openBase q, rfl⟩
    | .inr (.inr (.inr (.inr (.inr q)))) => ⟨.openAux q, rfl⟩
  left_inv := fun ⟨L, h⟩ ↦ by cases L <;> first | rfl | exact nomatch h
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | q | q <;> rfl

/-- There are always `12` open diagonal labels in `DiagLabel n m`. -/
theorem card_open_diagLabel (n m : ℕ) :
    (Finset.univ.filter (fun L : DiagLabel n m ↦ L.isClosedLabel = false)).card = 12 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (openDiagLabelEquiv n m)]; simp

private lemma even_mod_of_even {n m : ℕ} (hne : Even n) (hme : Even m) : Even (m % n) := by
  have hdiv : n * (m / n) + m % n = m := Nat.div_add_mod m n
  obtain ⟨c, hc⟩ : Even (n * (m / n)) := hne.mul_right (m / n)
  obtain ⟨b, hb⟩ := hme
  exact ⟨b - c, by omega⟩

/-- When `n` and `m` are both even, all `12` open diagonal labels have vertex parity `false`. -/
lemma parity_eq_false_of_open_even_even {n m : ℕ} (hne : Even n) (hme : Even m)
    {L : DiagLabel n m} (hL : L.isClosedLabel = false) : L.parity = false := by
  obtain ⟨c, hc⟩ : Even (m % n) := even_mod_of_even hne hme
  obtain ⟨a, ha⟩ := hne; obtain ⟨b, hb⟩ := hme
  cases L with
  | openLeftPos => rfl
  | openLeftNeg | openRightPos | openRightNeg =>
    simp only [DiagLabel.parity_def, decide_eq_false_iff_not, Nat.odd_iff]; omega
  | openBase q =>
    obtain ⟨d, hd⟩ : Even (q.1 * n) := ⟨q.1 * a, by rw [ha, Nat.mul_add]⟩
    simp only [DiagLabel.parity_openBase, decide_eq_false_iff_not, Nat.odd_iff]; omega
  | openAux q =>
    obtain ⟨d, hd⟩ : Even (q.1 * n) := ⟨q.1 * a, by rw [ha, Nat.mul_add]⟩
    simp only [DiagLabel.parity_openAux]
    split_ifs <;> simp only [decide_eq_false_iff_not, Nat.odd_iff] <;> omega
  | closedFirst _ _ | closedSecond _ _ => exact nomatch hL

/-- When `n` is even, `closedFirst i j` has vertex parity `true` iff `j.1` is even. -/
lemma parity_closedFirst_even_even {n m : ℕ} (hne : Even n)
    (i : Fin (if Odd (m / n) then 4 else 2)) (j : Fin (n - 1 - m % n)) :
    (DiagLabel.closedFirst (n := n) (m := m) i j).parity = decide (Even j.1) := by
  obtain ⟨d, hd⟩ : Even (i.1 * n) := hne.mul_left i.1; obtain ⟨a, ha⟩ := hne
  simp only [DiagLabel.parity_closedFirst, Nat.odd_iff, Nat.even_iff]
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;> simp [hj] <;> omega

/-- When `n` and `m` are even, `closedSecond i j` has vertex parity `true` iff `j.1` is even. -/
lemma parity_closedSecond_even_even {n m : ℕ} (hne : Even n) (hme : Even m)
    (i : Fin (if Odd (m / n) then 2 else 4)) (j : Fin (m % n - 1)) :
    (DiagLabel.closedSecond (n := n) (m := m) i j).parity = decide (Even j.1) := by
  obtain ⟨c, hc⟩ : Even (m % n) := even_mod_of_even hne hme
  obtain ⟨d, hd⟩ : Even (i.1 * n) := hne.mul_left i.1; obtain ⟨a, ha⟩ := hne
  simp only [DiagLabel.parity_closedSecond, Nat.odd_iff, Nat.even_iff]
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;> simp [hj] <;> omega

private def parityTrueEvenEvenEquiv {n m : ℕ} (hne : Even n) (hme : Even m) :
    {L : DiagLabel n m // L.parity = true} ≃
      (Fin (if Odd (m / n) then 4 else 2) × Fin ((n - 1 - m % n + 1) / 2)) ⊕
        (Fin (if Odd (m / n) then 2 else 4) × Fin ((m % n - 1 + 1) / 2)) where
  toFun := fun ⟨L, hL⟩ ↦
    match L, hL with
    | .openLeftPos, h | .openLeftNeg, h | .openRightPos, h | .openRightNeg, h
    | .openBase _, h | .openAux _, h =>
      nomatch (parity_eq_false_of_open_even_even hne hme rfl).symm.trans h
    | .closedFirst i j, h =>
      .inl (i, ⟨j.1 / 2, by
        rw [parity_closedFirst_even_even hne, decide_eq_true_eq] at h
        obtain ⟨c, hc⟩ := h; have := j.isLt; omega⟩)
    | .closedSecond i j, h =>
      .inr (i, ⟨j.1 / 2, by
        rw [parity_closedSecond_even_even hne hme, decide_eq_true_eq] at h
        obtain ⟨c, hc⟩ := h; have := j.isLt; omega⟩)
  invFun
    | .inl (i, k) =>
      ⟨.closedFirst i ⟨2 * k.1, by have := k.isLt; omega⟩, by
        rw [parity_closedFirst_even_even hne, decide_eq_true_eq]; exact ⟨k.1, by dsimp; omega⟩⟩
    | .inr (i, k) =>
      ⟨.closedSecond i ⟨2 * k.1, by have := k.isLt; omega⟩, by
        rw [parity_closedSecond_even_even hne hme, decide_eq_true_eq]; exact ⟨k.1, by dsimp; omega⟩⟩
  left_inv := fun ⟨L, hL⟩ ↦ by
    cases L with
    | openLeftPos | openLeftNeg | openRightPos | openRightNeg | openBase _ | openAux _ =>
      exact nomatch (parity_eq_false_of_open_even_even hne hme rfl).symm.trans hL
    | closedFirst i j =>
      rw [parity_closedFirst_even_even hne, decide_eq_true_eq] at hL; obtain ⟨c, hc⟩ := hL
      apply Subtype.ext; dsimp; congr 1; apply Fin.ext; dsimp; omega
    | closedSecond i j =>
      rw [parity_closedSecond_even_even hne hme, decide_eq_true_eq] at hL; obtain ⟨c, hc⟩ := hL
      apply Subtype.ext; dsimp; congr 1; apply Fin.ext; dsimp; omega
  right_inv x := by rcases x with ⟨i, k⟩ | ⟨i, k⟩ <;> (dsimp; congr 2; apply Fin.ext; dsimp; omega)

/-- When `1 ≤ n` and both `n` and `m` are even, the number of canonical diagonal labels of vertex
parity `true` equals `2 * n - m % n` if `m / n` is odd and `n + m % n` if `m / n` is even. -/
theorem card_parity_true_diagLabel_even_even {n m : ℕ} (hn : 1 ≤ n) (hne : Even n) (hme : Even m) :
    (Finset.univ.filter (fun L : DiagLabel n m ↦ L.parity = true)).card =
      if Odd (m / n) then 2 * n - m % n else n + m % n := by
  rw [← Fintype.card_subtype, Fintype.card_congr (parityTrueEvenEvenEquiv hne hme)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hmod : m % n < n := Nat.mod_lt m (by omega); obtain ⟨c, hc⟩ := even_mod_of_even hne hme
  obtain ⟨a, ha⟩ := hne; split_ifs <;> omega

/-! ### Closed-Form Ray Normalization and `diagId` -/

/-- Core mapping from a reflection-normalized base ray `(v₁, dr₁)` at `z = 0` (`1 ≤ n`,
`v₁ < 4 * n`) to its canonical `DiagLabel n m`. -/
def diagLabelOfRayCore {n m : ℕ} (hn : 1 ≤ n) (v₁ : ℕ) (hv₁ : v₁ < 4 * n)
    (dr₁ : Bool) : DiagLabel n m :=
  let k : ℕ := m / n
  let r : ℕ := m % n
  have hr : r < n := Nat.mod_lt m (by omega)
  have hq : v₁ / n < 4 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  if hvmod : v₁ % n = 0 then
    let q : Fin 4 := ⟨v₁ / n, hq⟩
    if dr₁ = false then
      if r = 0 then .openAux q
      else
        .openBase
          ⟨(((q.1 : ℤ) - 2 * (k : ℤ) - 2) % 4).toNat,
            (Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))⟩
    else .openBase q
  else
    let q : ℕ := v₁ / n
    let j : ℕ := v₁ % n
    have hj_lt : j < n := Nat.mod_lt v₁ (by omega)
    if haux : 0 < r ∧ j = n - r then .openAux ⟨q, hq⟩
    else if hfirst : j + r < n then
      .closedFirst ⟨if Odd k then q else q % 2, by split_ifs <;> omega⟩ ⟨j - 1, by omega⟩
    else
      .closedSecond
        ⟨if Odd k then q % 2 else q, by
          have : ¬(0 < r ∧ j = n - r) := haux; have : ¬(j + r < n) := hfirst
          split_ifs <;> omega⟩
        ⟨j - (n - r + 1), by
          have : ¬(0 < r ∧ j = n - r) := haux; have : ¬(j + r < n) := hfirst; omega⟩

/-- Maps a base perimeter ray `(v, dr)` at `z = 0` (`1 ≤ n`, `v < 4 * n`, where `dr = true`
indicates perimeter direction `+1` and `dr = false` indicates `-1`) to its canonical
`DiagLabel n m`. -/
def diagLabelOfRay {n m : ℕ} (hn : 1 ≤ n) (v : ℕ) (hv : v < 4 * n) (dr : Bool) :
    DiagLabel n m :=
  if dr = false ∧ v % n ≠ 0 then
    diagLabelOfRayCore hn ((2 * (v / n + 1) * n + 4 * n - v) % (4 * n))
      (Nat.mod_lt _ (by omega)) true
  else
    diagLabelOfRayCore hn v hv dr

/-- Closed-form canonical diagonal identifier mapping each parity-tagged unit square
`p : PrismSquare n m × Bool` on an `n × n × m` square prism to its `DiagLabel n m`. -/
def diagId {n m : ℕ} (p : PrismSquare n m × Bool) : DiagLabel n m :=
  have hn : 1 ≤ n := one_le_of_prismSquare p.1
  have h4n : (0 : ℤ) < 4 * (n : ℤ) := by omega
  let b := p.2
  match p.1 with
  | .leftSq x y =>
    if (decide (Odd (x.1 + y.1)) == b) = true then
      if x.1 = y.1 then .openLeftPos
      else if hyx : y.1 < x.1 then diagLabelOfRay hn (n - (x.1 - y.1)) (by omega) true
      else diagLabelOfRay hn (n + (y.1 - x.1)) (by have := y.isLt; omega) false
    else
      if x.1 + y.1 + 1 = n then .openLeftNeg
      else if hlt : x.1 + y.1 + 1 < n then diagLabelOfRay hn (3 * n + x.1 + y.1 + 1) (by omega) true
      else diagLabelOfRay hn (x.1 + y.1 + 1 - n) (by have := x.isLt; have := y.isLt; omega) false
  | .rightSq x y =>
    if (decide (Odd (x.1 + y.1 + m)) == b) = true then
      if x.1 = y.1 then .openRightPos
      else if y.1 < x.1 then
        diagLabelOfRay hn ((n - (x.1 - y.1) + m) % (4 * n)) (Nat.mod_lt _ (by omega)) false
      else
        diagLabelOfRay hn ((((n + (y.1 - x.1) : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat
          ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ h4n)) true
    else
      if x.1 + y.1 + 1 = n then .openRightNeg
      else if x.1 + y.1 + 1 < n then
        diagLabelOfRay hn ((3 * n + x.1 + y.1 + 1 + m) % (4 * n)) (Nat.mod_lt _ (by omega)) false
      else
        diagLabelOfRay hn ((((x.1 + y.1 + 1 - n : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat
          ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ h4n)) true
  | .rect f u z =>
    let t : ℕ := f.1 * n + u.1
    if (decide (Odd (n + t + z.1)) == b) = true then
      diagLabelOfRay hn (((t : ℤ) - (z.1 : ℤ)) % (4 * (n : ℤ))).toNat
        ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ h4n)) true
    else
      diagLabelOfRay hn ((t + 1 + z.1) % (4 * n)) (Nat.mod_lt _ (by omega)) false

private lemma diagLabelOfRayCore_congr {n m : ℕ} {hn₁ hn₂ : 1 ≤ n} {v₁ v₂ : ℕ}
    {hv₁ : v₁ < 4 * n} {hv₂ : v₂ < 4 * n} {dr₁ dr₂ : Bool} (hv : v₁ = v₂) (hdr : dr₁ = dr₂) :
    diagLabelOfRayCore (m := m) hn₁ v₁ hv₁ dr₁ = diagLabelOfRayCore (m := m) hn₂ v₂ hv₂ dr₂ := by
  subst hv hdr; rfl

/-- Proof-irrelevance congruence for `diagLabelOfRay`. -/
theorem diagLabelOfRay_congr {n m : ℕ} {hn₁ hn₂ : 1 ≤ n} {v₁ v₂ : ℕ}
    {hv₁ : v₁ < 4 * n} {hv₂ : v₂ < 4 * n} {dr₁ dr₂ : Bool} (hv : v₁ = v₂) (hdr : dr₁ = dr₂) :
    diagLabelOfRay (m := m) hn₁ v₁ hv₁ dr₁ = diagLabelOfRay (m := m) hn₂ v₂ hv₂ dr₂ := by
  subst hv hdr; rfl

/-- Evaluation of `diagId` on the left square face `PrismSquare.leftSq`. -/
theorem diagId_leftSq {n m : ℕ} (x y : Fin n) (b : Bool) :
    diagId (PrismSquare.leftSq (m := m) x y, b) =
      have hn : 1 ≤ n := Nat.succ_le_of_lt x.pos
      if (decide (Odd (x.1 + y.1)) == b) = true then
        if x.1 = y.1 then .openLeftPos
        else if hyx : y.1 < x.1 then diagLabelOfRay hn (n - (x.1 - y.1)) (by omega) true
        else diagLabelOfRay hn (n + (y.1 - x.1)) (by have := y.isLt; omega) false
      else
        if x.1 + y.1 + 1 = n then .openLeftNeg
        else if hlt : x.1 + y.1 + 1 < n then
          diagLabelOfRay hn (3 * n + x.1 + y.1 + 1) (by omega) true
        else
          diagLabelOfRay hn (x.1 + y.1 + 1 - n)
            (by have := x.isLt; have := y.isLt; omega) false := rfl

/-- Evaluation of `diagId` on the right square face `PrismSquare.rightSq`. -/
theorem diagId_rightSq {n m : ℕ} (x y : Fin n) (b : Bool) :
    diagId (PrismSquare.rightSq (m := m) x y, b) =
      have hn : 1 ≤ n := Nat.succ_le_of_lt x.pos
      have h4n : (0 : ℤ) < 4 * (n : ℤ) := by omega
      if (decide (Odd (x.1 + y.1 + m)) == b) = true then
        if x.1 = y.1 then .openRightPos
        else if y.1 < x.1 then
          diagLabelOfRay hn ((n - (x.1 - y.1) + m) % (4 * n)) (Nat.mod_lt _ (by omega)) false
        else
          diagLabelOfRay hn ((((n + (y.1 - x.1) : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat
            ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ h4n)) true
      else
        if x.1 + y.1 + 1 = n then .openRightNeg
        else if x.1 + y.1 + 1 < n then
          diagLabelOfRay hn ((3 * n + x.1 + y.1 + 1 + m) % (4 * n)) (Nat.mod_lt _ (by omega)) false
        else
          diagLabelOfRay hn ((((x.1 + y.1 + 1 - n : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat
            ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ h4n)) true := rfl

/-- Evaluation of `diagId` on a rectangular lateral face `PrismSquare.rect`. -/
theorem diagId_rect {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m) (b : Bool) :
    diagId (PrismSquare.rect f u z, b) =
      have hn : 1 ≤ n := Nat.succ_le_of_lt u.pos
      have h4n : (0 : ℤ) < 4 * (n : ℤ) := by omega
      let t : ℕ := f.1 * n + u.1
      if (decide (Odd (n + t + z.1)) == b) = true then
        diagLabelOfRay hn (((t : ℤ) - (z.1 : ℤ)) % (4 * (n : ℤ))).toNat
          ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ h4n)) true
      else
        diagLabelOfRay hn ((t + 1 + z.1) % (4 * n)) (Nat.mod_lt _ (by omega)) false := rfl

private lemma mul_add_div_eq {n q j : ℕ} (hj : j < n) : (q * n + j) / n = q := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
private lemma mul_add_mod_eq {n q j : ℕ} (hj : j < n) : (q * n + j) % n = j := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
private lemma lt_four_cases {q : ℕ} (hq : q < 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
private lemma mul_add_lt_four {n q j : ℕ} (hq : q < 4) (hj : j < n) : q * n + j < 4 * n := by
  have := Nat.mul_le_mul_right n (show q ≤ 3 by omega); omega
private lemma mul_lt_four {n q : ℕ} (hn : 1 ≤ n) (hq : q < 4) : q * n < 4 * n := by
  simpa using mul_add_lt_four hq hn

private lemma reflect_perim_eq {n q j : ℕ} (hq : q < 4) (hj₁ : 1 ≤ j) (hj₂ : j < n) :
    (2 * (q + 1) * n + 4 * n - (q * n + j)) % (4 * n) = ((q + 1) % 4) * n + (n - j) := by
  rcases lt_four_cases hq with rfl | rfl | rfl | rfl
  · rw [show 2 * 1 * n + 4 * n - (0 * n + j) = 4 * n + (1 * n + (n - j)) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [show 2 * 2 * n + 4 * n - (1 * n + j) = 4 * n + (2 * n + (n - j)) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [show 2 * 3 * n + 4 * n - (2 * n + j) = 4 * n + (3 * n + (n - j)) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [show 2 * 4 * n + 4 * n - (3 * n + j) = 4 * n + (4 * n + (0 * n + (n - j))) by omega,
      Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Evaluation of `diagLabelOfRay` on a positive-direction corner ray `(q * n, true)`. -/
theorem diagLabelOfRay_mul_true {n m : ℕ} (hn : 1 ≤ n) (q : Fin 4) :
    diagLabelOfRay (m := m) hn (q.1 * n) (Nat.mul_lt_mul_of_pos_right q.isLt hn) true =
      .openBase q := by
  have hmod : (q.1 * n) % n = 0 := by have := mul_add_mod_eq (q := q.1) (j := 0) hn; omega
  have hdiv : (q.1 * n) / n = q.1 := by have := mul_add_div_eq (q := q.1) (j := 0) hn; omega
  dsimp only [diagLabelOfRay, diagLabelOfRayCore]
  simp only [Bool.true_eq_false, false_and, ↓reduceIte, hmod]
  exact congrArg DiagLabel.openBase (Fin.ext hdiv)

/-- Evaluation of `diagLabelOfRay` on a negative-direction corner ray `(q * n, false)`. -/
theorem diagLabelOfRay_mul_false {n m : ℕ} (hn : 1 ≤ n) (q : Fin 4) :
    diagLabelOfRay (m := m) hn (q.1 * n) (Nat.mul_lt_mul_of_pos_right q.isLt hn) false =
      if m % n = 0 then .openAux q
      else .openBase ⟨(((q.1 : ℤ) - 2 * ((m / n : ℕ) : ℤ) - 2) % 4).toNat,
        (Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))⟩ := by
  have hmod : (q.1 * n) % n = 0 := by have := mul_add_mod_eq (q := q.1) (j := 0) hn; omega
  have hdiv : (q.1 * n) / n = q.1 := by have := mul_add_div_eq (q := q.1) (j := 0) hn; omega
  dsimp only [diagLabelOfRay, diagLabelOfRayCore]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hmod])),
    dite_eq_left_of_eq_true (eq_true hmod)]
  simp only [↓reduceIte]
  rw [show (⟨(q.1 * n) / n, (Nat.div_lt_iff_lt_mul (by omega)).2 (mul_lt_four hn q.isLt)⟩ : Fin 4) =
      q from Fin.ext hdiv]
  split_ifs
  · rfl
  · apply congrArg DiagLabel.openBase; apply Fin.ext; dsimp only; rw [hdiv]

/-- Evaluation of `diagLabelOfRay` on a positive-direction interior ray `(q * n + j, true)`. -/
theorem diagLabelOfRay_true_of_mod_ne_zero {n m : ℕ} (hn : 1 ≤ n) {q j : ℕ}
    (hq : q < 4) (hj₁ : 1 ≤ j) (hj₂ : j < n) :
    diagLabelOfRay (m := m) hn (q * n + j)
        (by have := Nat.mul_le_mul_right n (show q ≤ 3 by omega); omega) true =
      let k := m / n; let r := m % n
      have hr : r < n := Nat.mod_lt m (by omega)
      if haux : 0 < r ∧ j = n - r then .openAux ⟨q, hq⟩
      else if hfirst : j + r < n then
        .closedFirst ⟨if Odd k then q else q % 2, by split_ifs <;> omega⟩ ⟨j - 1, by omega⟩
      else .closedSecond
        ⟨if Odd k then q % 2 else q, by
          have : ¬(0 < r ∧ j = n - r) := haux; have : ¬(j + r < n) := hfirst; split_ifs <;> omega⟩
        ⟨j - (n - r + 1), by
          have : ¬(0 < r ∧ j = n - r) := haux; have : ¬(j + r < n) := hfirst; omega⟩ := by
  have hmod : (q * n + j) % n = j := mul_add_mod_eq hj₂
  have hdiv : (q * n + j) / n = q := mul_add_div_eq hj₂
  dsimp only [diagLabelOfRay, diagLabelOfRayCore]
  simp only [Bool.true_eq_false, false_and, ↓reduceIte]
  rw [dite_eq_right_of_eq_false (eq_false (show ¬(q * n + j) % n = 0 by omega))]
  by_cases haux : 0 < m % n ∧ j = n - m % n
  · rw [dite_eq_left_of_eq_true (eq_true (by rwa [hmod])), dite_eq_left_of_eq_true (eq_true haux)]
    exact congrArg DiagLabel.openAux (Fin.ext hdiv)
  · rw [dite_eq_right_of_eq_false (eq_false (by rwa [hmod])),
      dite_eq_right_of_eq_false (eq_false haux)]
    by_cases hfirst : j + m % n < n
    · rw [dite_eq_left_of_eq_true (eq_true (by rwa [hmod])),
        dite_eq_left_of_eq_true (eq_true hfirst)]
      congr 1 <;> (apply Fin.ext; dsimp only; first | rw [hdiv] | rw [hmod])
    · rw [dite_eq_right_of_eq_false (eq_false (by rwa [hmod])),
        dite_eq_right_of_eq_false (eq_false hfirst)]
      congr 1 <;> (apply Fin.ext; dsimp only; first | rw [hdiv] | rw [hmod])

/-- Reflection normalization of a negative-direction interior ray `(q * n + j, false)`. -/
theorem diagLabelOfRay_false_of_mod_ne_zero {n m : ℕ} (hn : 1 ≤ n) {q j : ℕ}
    (hq : q < 4) (hj₁ : 1 ≤ j) (hj₂ : j < n) :
    diagLabelOfRay (m := m) hn (q * n + j)
        (by have := Nat.mul_le_mul_right n (show q ≤ 3 by omega); omega) false =
      diagLabelOfRay (m := m) hn (((q + 1) % 4) * n + (n - j))
        (by have := Nat.mul_le_mul_right n (show (q + 1) % 4 ≤ 3 by omega); omega) true := by
  dsimp only [diagLabelOfRay]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, by rw [mul_add_mod_eq hj₂]; omega⟩)]
  simp only [Bool.true_eq_false, false_and, ↓reduceIte]
  apply diagLabelOfRayCore_congr _ rfl; rw [mul_add_div_eq hj₂]; exact reflect_perim_eq hq hj₁ hj₂

private lemma toNat_emod_four_mul_mod_two {n : ℕ} (hn : 1 ≤ n) (z : ℤ) :
    (((z % (4 * (n : ℤ))).toNat : ℕ) : ℤ) % 2 = z % 2 := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))]
  have hdiv := Int.emod_add_mul_ediv z (4 * (n : ℤ))
  rw [Int.mul_assoc 4 (n : ℤ)] at hdiv; omega

private lemma nat_mod_four_mul_mod_two (n a : ℕ) : (a % (4 * n)) % 2 = a % 2 := by
  have hdiv : 4 * (n * (a / (4 * n))) + a % (4 * n) = a := by
    rw [← Nat.mul_assoc]; exact Nat.div_add_mod a (4 * n)
  omega

private lemma decide_odd_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    decide (Odd a) = decide (Odd b) := by simp only [Nat.odd_iff, h]

private lemma decide_odd_of_beq_eq_false {a : ℕ} {b : Bool}
    (h : ¬(decide (Odd a) == b) = true) : b = decide (Odd (a + 1)) := by
  have h1 : decide (Odd (a + 1)) = !decide (Odd a) := by
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · have ha1 : (a + 1) % 2 = 1 := by omega
      simp [Nat.odd_iff, ha, ha1]
    · have ha1 : (a + 1) % 2 = 0 := by omega
      simp [Nat.odd_iff, ha, ha1]
  rw [h1]; cases hd : decide (Odd a) <;> cases b <;> simp_all

private lemma parity_diagLabelOfRay_true {n m : ℕ} (hn : 1 ≤ n) (v : ℕ) (hv : v < 4 * n) :
    (diagLabelOfRay (m := m) hn v hv true).parity = decide (Odd (n + v)) := by
  set q : ℕ := v / n
  have hq : q < 4 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have hj : v % n < n := Nat.mod_lt v (by omega)
  have hv_eq : v = q * n + v % n := by
    dsimp [q]; rw [Nat.mul_comm]; exact (Nat.div_add_mod v n).symm
  by_cases hvmod : v % n = 0
  · have hv0 : v = q * n := by omega
    rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_lt_four hn hq) hv0 rfl,
      diagLabelOfRay_mul_true hn ⟨q, hq⟩, DiagLabel.parity_openBase]
    exact decide_odd_eq_of_mod_two_eq (by dsimp only; omega)
  · rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four hq hj) hv_eq rfl,
      diagLabelOfRay_true_of_mod_ne_zero hn hq (by omega) hj]; dsimp only
    by_cases haux : 0 < m % n ∧ v % n = n - m % n
    · rw [dite_eq_left_of_eq_true (eq_true haux), DiagLabel.parity_openAux]
      rcases haux with ⟨hr_pos, hj_eq⟩
      simp only [show m % n ≠ 0 by omega, ↓reduceIte]; exact decide_odd_eq_of_mod_two_eq (by omega)
    · rw [dite_eq_right_of_eq_false (eq_false haux)]
      by_cases hfirst : v % n + m % n < n
      · rw [dite_eq_left_of_eq_true (eq_true hfirst), DiagLabel.parity_closedFirst]
        apply decide_odd_eq_of_mod_two_eq; dsimp only
        rcases lt_four_cases hq with h | h | h | h <;> (rw [h] at hv_eq ⊢; split_ifs <;> omega)
      · rw [dite_eq_right_of_eq_false (eq_false hfirst), DiagLabel.parity_closedSecond]
        apply decide_odd_eq_of_mod_two_eq; dsimp only
        have hr : m % n < n := Nat.mod_lt m (by omega)
        rcases lt_four_cases hq with h | h | h | h <;> (rw [h] at hv_eq ⊢; split_ifs <;> omega)

private lemma parity_diagLabelOfRay {n m : ℕ} (hn : 1 ≤ n) (v : ℕ) (hv : v < 4 * n) (dr : Bool) :
    (diagLabelOfRay (m := m) hn v hv dr).parity = decide (Odd (n + v)) := by
  cases dr with
  | true => exact parity_diagLabelOfRay_true hn v hv
  | false =>
    set q : ℕ := v / n
    have hq : q < 4 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    have hj : v % n < n := Nat.mod_lt v (by omega)
    have hv_eq : v = q * n + v % n := by
      dsimp [q]; rw [Nat.mul_comm]; exact (Nat.div_add_mod v n).symm
    by_cases hvmod : v % n = 0
    · have hv0 : v = q * n := by omega
      rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_lt_four hn hq) hv0 rfl,
        diagLabelOfRay_mul_false hn ⟨q, hq⟩]
      split_ifs with hr
      · rw [DiagLabel.parity_openAux]; simp only [hr, ↓reduceIte]
        exact decide_odd_eq_of_mod_two_eq (by omega)
      · rw [DiagLabel.parity_openBase]; apply decide_odd_eq_of_mod_two_eq; dsimp only
        set z : ℤ := (q : ℤ) - 2 * ((m / n : ℕ) : ℤ) - 2
        have hz0 : 0 ≤ z % 4 := Int.emod_nonneg z (by omega)
        set q₂ : ℕ := (z % 4).toNat
        have hq₂_coe : (q₂ : ℤ) = z % 4 := Int.toNat_of_nonneg hz0
        have hq₂_mod : (q₂ : ℤ) % 2 = (q : ℤ) % 2 := by dsimp [z] at hq₂_coe; omega
        have hq₂_lt : q₂ < 4 := (Int.toNat_lt hz0).2 (Int.emod_lt_of_pos z (by omega))
        rcases lt_four_cases hq with h₁ | h₁ | h₁ | h₁ <;>
          rcases lt_four_cases hq₂_lt with h₂ | h₂ | h₂ | h₂ <;>
          (rw [h₁] at hv0 hq₂_mod; rw [h₂] at hq₂_mod ⊢; omega)
    · rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four hq hj) hv_eq rfl,
        diagLabelOfRay_false_of_mod_ne_zero hn hq (by omega) hj, parity_diagLabelOfRay_true]
      apply decide_odd_eq_of_mod_two_eq
      rcases lt_four_cases hq with h | h | h | h <;> (rw [h] at hv_eq ⊢; omega)

/-! ### Parity Preservation and Step-Invariance of `diagId` -/

/-- `diagId` preserves the global vertex parity tag `p.2` on every parity-tagged unit square. -/
@[simp]
theorem parity_diagId {n m : ℕ} (p : PrismSquare n m × Bool) :
    (diagId p).parity = p.2 := by
  rcases p with ⟨s, b⟩
  cases s with
  | leftSq x y =>
    have := x.isLt; have := y.isLt; rw [diagId_leftSq]; dsimp only; split_ifs with hsl hxy
    · simp only [beq_iff_eq] at hsl; rw [← hsl, hxy]; simp [Nat.odd_iff]; omega
    all_goals first
      | (simp only [beq_iff_eq] at hsl; rw [← hsl, parity_diagLabelOfRay]
         exact decide_odd_eq_of_mod_two_eq (by omega))
      | (rw [decide_odd_of_beq_eq_false hsl, DiagLabel.parity_openLeftNeg]
         exact decide_odd_eq_of_mod_two_eq (by omega))
      | (rw [decide_odd_of_beq_eq_false hsl, parity_diagLabelOfRay]
         exact decide_odd_eq_of_mod_two_eq (by omega))
  | rightSq x y =>
    have hn : 1 ≤ n := Nat.succ_le_of_lt x.pos; have := x.isLt; have := y.isLt
    rw [diagId_rightSq]; dsimp only; split_ifs with hsl hxy
    · simp only [beq_iff_eq] at hsl; rw [← hsl, hxy, DiagLabel.parity_openRightPos]
      exact decide_odd_eq_of_mod_two_eq (by omega)
    · simp only [beq_iff_eq] at hsl; rw [← hsl, parity_diagLabelOfRay]
      have := nat_mod_four_mul_mod_two n (n - (x.1 - y.1) + m)
      exact decide_odd_eq_of_mod_two_eq (by omega)
    · simp only [beq_iff_eq] at hsl; rw [← hsl, parity_diagLabelOfRay]
      have := toNat_emod_four_mul_mod_two hn (((n + (y.1 - x.1) : ℕ) : ℤ) - (m : ℤ))
      exact decide_odd_eq_of_mod_two_eq (by omega)
    · rw [decide_odd_of_beq_eq_false hsl, DiagLabel.parity_openRightNeg]
      exact decide_odd_eq_of_mod_two_eq (by omega)
    · rw [decide_odd_of_beq_eq_false hsl, parity_diagLabelOfRay]
      have := nat_mod_four_mul_mod_two n (3 * n + x.1 + y.1 + 1 + m)
      exact decide_odd_eq_of_mod_two_eq (by omega)
    · rw [decide_odd_of_beq_eq_false hsl, parity_diagLabelOfRay]
      have := toNat_emod_four_mul_mod_two hn (((x.1 + y.1 + 1 - n : ℕ) : ℤ) - (m : ℤ))
      exact decide_odd_eq_of_mod_two_eq (by omega)
  | rect f u z =>
    have hn : 1 ≤ n := Nat.succ_le_of_lt u.pos; rw [diagId_rect]; dsimp only; split_ifs with hsl
    · simp only [beq_iff_eq] at hsl; rw [← hsl, parity_diagLabelOfRay]
      have := toNat_emod_four_mul_mod_two hn (((f.1 * n + u.1 : ℕ) : ℤ) - (z.1 : ℤ))
      exact decide_odd_eq_of_mod_two_eq (by omega)
    · rw [decide_odd_of_beq_eq_false hsl, parity_diagLabelOfRay]
      have := nat_mod_four_mul_mod_two n (f.1 * n + u.1 + 1 + z.1)
      exact decide_odd_eq_of_mod_two_eq (by omega)

/-- Positive-slope diagonal step invariance on the left square face `PrismSquare.leftSq`. -/
theorem diagId_leftSq_pos_step {n m x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < n) :
    diagId (PrismSquare.leftSq (m := m) ⟨x, by omega⟩ ⟨y, by omega⟩, decide (Odd (x + y))) =
      diagId (PrismSquare.leftSq (m := m) ⟨x + 1, hx⟩ ⟨y + 1, hy⟩, decide (Odd (x + y))) := by
  have hpar : decide (Odd ((x + 1) + (y + 1))) = decide (Odd (x + y)) :=
    decide_odd_eq_of_mod_two_eq (by omega)
  rw [diagId_leftSq, diagId_leftSq]; dsimp only; rw [hpar]
  simp only [beq_self_eq_true, ↓reduceIte]
  split_ifs <;> first | rfl | omega | exact diagLabelOfRay_congr (by omega) rfl

/-- Negative-slope diagonal step invariance on the left square face `PrismSquare.leftSq`. -/
theorem diagId_leftSq_neg_step {n m x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < n) :
    diagId (PrismSquare.leftSq (m := m) ⟨x, by omega⟩ ⟨y + 1, hy⟩, decide (Odd (x + y))) =
      diagId (PrismSquare.leftSq (m := m) ⟨x + 1, hx⟩ ⟨y, by omega⟩, decide (Odd (x + y))) := by
  have h1 : (decide (Odd (x + (y + 1))) == decide (Odd (x + y))) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, decide_eq_decide, Nat.odd_iff]; omega
  have h2 : (decide (Odd ((x + 1) + y)) == decide (Odd (x + y))) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, decide_eq_decide, Nat.odd_iff]; omega
  rw [diagId_leftSq, diagId_leftSq]; dsimp only; rw [h1, h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> first | rfl | omega | exact diagLabelOfRay_congr (by omega) rfl

/-- Positive-slope diagonal step invariance on the right square face `PrismSquare.rightSq`. -/
theorem diagId_rightSq_pos_step {n m x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < n) :
    diagId (PrismSquare.rightSq (m := m) ⟨x, by omega⟩ ⟨y, by omega⟩, decide (Odd (x + y + m))) =
      diagId (PrismSquare.rightSq (m := m) ⟨x + 1, hx⟩ ⟨y + 1, hy⟩, decide (Odd (x + y + m))) := by
  have hpar : decide (Odd ((x + 1) + (y + 1) + m)) = decide (Odd (x + y + m)) :=
    decide_odd_eq_of_mod_two_eq (by omega)
  rw [diagId_rightSq, diagId_rightSq]; dsimp only; rw [hpar]
  simp only [beq_self_eq_true, ↓reduceIte]
  split_ifs <;> first | rfl | omega | exact diagLabelOfRay_congr (by congr 2; omega) rfl

/-- Negative-slope diagonal step invariance on the right square face `PrismSquare.rightSq`. -/
theorem diagId_rightSq_neg_step {n m x y : ℕ} (hx : x + 1 < n) (hy : y + 1 < n) :
    diagId (PrismSquare.rightSq (m := m) ⟨x, by omega⟩ ⟨y + 1, hy⟩, decide (Odd (x + y + m))) =
      diagId
        (PrismSquare.rightSq (m := m) ⟨x + 1, hx⟩ ⟨y, by omega⟩, decide (Odd (x + y + m))) := by
  have h1 : (decide (Odd (x + (y + 1) + m)) == decide (Odd (x + y + m))) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, decide_eq_decide, Nat.odd_iff]; omega
  have h2 : (decide (Odd ((x + 1) + y + m)) == decide (Odd (x + y + m))) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, decide_eq_decide, Nat.odd_iff]; omega
  rw [diagId_rightSq, diagId_rightSq]; dsimp only; rw [h1, h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> first | rfl | omega | exact diagLabelOfRay_congr (by congr 2; omega) rfl

/-- Positive-slope diagonal step invariance across rectangular lateral faces (`(t, z)` to
`((t + 1) % (4 * n), z + 1)`). -/
theorem diagId_rect_pos_step {n m t z : ℕ} (ht : t < 4 * n) (hz : z + 1 < m) :
    diagId
        (PrismSquare.rect ⟨t / n, (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩
          ⟨t % n, Nat.mod_lt t (by omega)⟩ ⟨z, by omega⟩, decide (Odd (n + t + z))) =
      diagId
        (PrismSquare.rect
          ⟨((t + 1) % (4 * n)) / n,
            (Nat.div_lt_iff_lt_mul (by omega)).2
              (by have := Nat.mod_lt (t + 1) (show 0 < 4 * n by omega); omega)⟩
          ⟨((t + 1) % (4 * n)) % n, Nat.mod_lt _ (by omega)⟩ ⟨z + 1, hz⟩,
          decide (Odd (n + t + z))) := by
  have ht_eq : (t / n) * n + t % n = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t n
  set t' := (t + 1) % (4 * n)
  have ht'_eq : (t' / n) * n + t' % n = t' := by rw [Nat.mul_comm]; exact Nat.div_add_mod t' n
  have ht'_mod2 : t' % 2 = (t + 1) % 2 := nat_mod_four_mul_mod_two n (t + 1)
  rw [diagId_rect, diagId_rect]; dsimp only
  rw [ht_eq, ht'_eq, show decide (Odd (n + t' + (z + 1))) = decide (Odd (n + t + z)) from
    decide_odd_eq_of_mod_two_eq (by omega)]
  simp only [beq_self_eq_true, ↓reduceIte]; apply diagLabelOfRay_congr _ rfl; congr 1
  have hcast : (t' : ℤ) % (4 * (n : ℤ)) = ((t + 1 : ℕ) : ℤ) % (4 * (n : ℤ)) := by
    have hdivZ : (t' : ℤ) + (4 * (n : ℤ)) * (((t + 1) / (4 * n) : ℕ) : ℤ) = ((t + 1 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.add_comm _ _).trans (Nat.div_add_mod (t + 1) (4 * n))
    rw [← hdivZ, Int.add_mul_emod_self_left]
  rw [Int.sub_emod ((t' : ℤ)) (((z + 1 : ℕ) : ℤ)), hcast, ← Int.sub_emod]; congr 1; push_cast; omega

/-- Negative-slope diagonal step invariance across rectangular lateral faces (`(t, z + 1)` to
`((t + 1) % (4 * n), z)`). -/
theorem diagId_rect_neg_step {n m t z : ℕ} (ht : t < 4 * n) (hz : z + 1 < m) :
    diagId
        (PrismSquare.rect ⟨t / n, (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩
          ⟨t % n, Nat.mod_lt t (by omega)⟩ ⟨z + 1, hz⟩, decide (Odd (n + t + z))) =
      diagId
        (PrismSquare.rect
          ⟨((t + 1) % (4 * n)) / n,
            (Nat.div_lt_iff_lt_mul (by omega)).2
              (by have := Nat.mod_lt (t + 1) (show 0 < 4 * n by omega); omega)⟩
          ⟨((t + 1) % (4 * n)) % n, Nat.mod_lt _ (by omega)⟩ ⟨z, by omega⟩,
          decide (Odd (n + t + z))) := by
  have ht_eq : (t / n) * n + t % n = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t n
  set t' := (t + 1) % (4 * n)
  have ht'_eq : (t' / n) * n + t' % n = t' := by rw [Nat.mul_comm]; exact Nat.div_add_mod t' n
  have ht'_mod2 : t' % 2 = (t + 1) % 2 := nat_mod_four_mul_mod_two n (t + 1)
  rw [diagId_rect, diagId_rect]; dsimp only; rw [ht_eq, ht'_eq]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by
      simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega))]
  apply diagLabelOfRay_congr _ rfl
  rw [show t' + 1 + z = t' + (1 + z) by omega, Nat.mod_add_mod]; congr 1; omega

private lemma nat_mul_add_mod_four_mul {n : ℕ} (a : ℕ) {b : ℕ} (hb : b < n) :
    (a * n + b) % (4 * n) = (a % 4) * n + b := by
  have ha : a = a % 4 + 4 * (a / 4) := (Nat.mod_add_div a 4).symm
  have hexp : a * n + b = ((a % 4) * n + b) + (4 * n) * (a / 4) := by
    conv_lhs => rw [ha]
    rw [Nat.add_mul, Nat.mul_assoc 4 (a / 4) n, Nat.mul_comm (a / 4) n, ← Nat.mul_assoc]; omega
  rw [hexp, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (mul_add_lt_four (Nat.mod_lt _ (by omega)) hb)]

private lemma int_mul_add_emod_four_mul_toNat {n : ℕ} (a : ℤ) {b : ℕ} (hb : b < n) :
    ((a * (n : ℤ) + (b : ℤ)) % (4 * (n : ℤ))).toNat = (a % 4).toNat * n + b := by
  have ha0 : 0 ≤ a % 4 := Int.emod_nonneg a (by omega)
  set qa : ℕ := (a % 4).toNat
  have hqa_coe : (qa : ℤ) = a % 4 := Int.toNat_of_nonneg ha0
  have hqa_lt : qa < 4 := (Int.toNat_lt ha0).2 (Int.emod_lt_of_pos a (by omega))
  have ha : a = (qa : ℤ) + 4 * (a / 4) := by rw [hqa_coe]; exact (Int.emod_add_mul_ediv a 4).symm
  have hexp : a * (n : ℤ) + (b : ℤ) = ((qa * n + b : ℕ) : ℤ) + (4 * (n : ℤ)) * (a / 4) := by
    conv_lhs => rw [ha]
    push_cast
    rw [Int.add_mul, Int.mul_assoc 4 (a / 4) (n : ℤ), Int.mul_comm (a / 4) (n : ℤ), ← Int.mul_assoc]
    omega
  rw [hexp, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast mul_add_lt_four hqa_lt hb)]
  exact Int.toNat_natCast (qa * n + b)

private lemma diagId_rect_zero_pos {n m : ℕ} (hm : 1 ≤ m) (f : Fin 4) {j : ℕ} (hj₂ : j < n)
    {b : Bool} (hb : b = decide (Odd (n + (f.1 * n + j))) := by simp) :
    diagId (PrismSquare.rect (n := n) f ⟨j, hj₂⟩ ⟨0, hm⟩, b) =
      diagLabelOfRay (by omega) (f.1 * n + j) (mul_add_lt_four f.isLt hj₂) true := by
  subst hb; rw [diagId_rect]; dsimp only
  simp only [Nat.add_zero, beq_self_eq_true, ↓reduceIte, Nat.cast_zero, Int.sub_zero]
  apply diagLabelOfRay_congr _ rfl
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast mul_add_lt_four f.isLt hj₂)]
  exact Int.toNat_natCast _

private lemma diagId_rect_zero_neg {n m : ℕ} (hm : 1 ≤ m) (f : Fin 4) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j < n) {b : Bool}
    (hb : b = decide (Odd (n + (f.1 * n + j))) := by simp) :
    diagId (PrismSquare.rect (n := n) f ⟨j - 1, by omega⟩ ⟨0, hm⟩, b) =
      diagLabelOfRay (by omega) (f.1 * n + j) (mul_add_lt_four f.isLt hj₂) false := by
  subst hb; rw [diagId_rect]; dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega))]
  apply diagLabelOfRay_congr _ rfl
  rw [show f.1 * n + (j - 1) + 1 + 0 = f.1 * n + j by omega,
    Nat.mod_eq_of_lt (mul_add_lt_four f.isLt hj₂)]

/-- Step invariance of `diagId` across all eight boundary diagonal transitions between the left
square face `PrismSquare.leftSq` and the four rectangular faces `PrismSquare.rect` at `z = 0` for
`1 ≤ j < n` and `1 ≤ m`. -/
theorem diagId_leftSq_rect_edges {n m j : ℕ} (hm : 1 ≤ m) (hj₁ : 1 ≤ j) (hj₂ : j < n) :
    (diagId (PrismSquare.leftSq (n := n) ⟨n - 1, by omega⟩ ⟨j - 1, by omega⟩,
        decide (Odd (n + j))) =
        diagId (PrismSquare.rect 0 ⟨j, hj₂⟩ ⟨0, hm⟩, decide (Odd (n + j)))) ∧
      (diagId (PrismSquare.leftSq ⟨n - 1, by omega⟩ ⟨j, hj₂⟩, decide (Odd (n + j))) =
        diagId (PrismSquare.rect (n := n) 0 ⟨j - 1, by omega⟩ ⟨0, hm⟩, decide (Odd (n + j)))) ∧
      (diagId (PrismSquare.leftSq (n := n) ⟨n - j, by omega⟩ ⟨n - 1, by omega⟩,
        decide (Odd (n + (n + j)))) =
        diagId (PrismSquare.rect 1 ⟨j, hj₂⟩ ⟨0, hm⟩, decide (Odd (n + (n + j))))) ∧
      (diagId (PrismSquare.leftSq (n := n) ⟨n - 1 - j, by omega⟩ ⟨n - 1, by omega⟩,
        decide (Odd (n + (n + j)))) =
        diagId (PrismSquare.rect (n := n) 1 ⟨j - 1, by omega⟩ ⟨0, hm⟩,
          decide (Odd (n + (n + j))))) ∧
      (diagId (PrismSquare.leftSq (n := n) ⟨0, by omega⟩ ⟨n - j, by omega⟩,
        decide (Odd (n + (2 * n + j)))) =
        diagId (PrismSquare.rect 2 ⟨j, hj₂⟩ ⟨0, hm⟩, decide (Odd (n + (2 * n + j))))) ∧
      (diagId (PrismSquare.leftSq (n := n) ⟨0, by omega⟩ ⟨n - 1 - j, by omega⟩,
        decide (Odd (n + (2 * n + j)))) =
        diagId (PrismSquare.rect (n := n) 2 ⟨j - 1, by omega⟩ ⟨0, hm⟩,
          decide (Odd (n + (2 * n + j))))) ∧
      (diagId (PrismSquare.leftSq (n := n) ⟨j - 1, by omega⟩ ⟨0, by omega⟩,
        decide (Odd (n + (3 * n + j)))) =
        diagId (PrismSquare.rect 3 ⟨j, hj₂⟩ ⟨0, hm⟩, decide (Odd (n + (3 * n + j))))) ∧
      (diagId (PrismSquare.leftSq ⟨j, hj₂⟩ ⟨0, by omega⟩, decide (Odd (n + (3 * n + j)))) =
        diagId (PrismSquare.rect (n := n) 3 ⟨j - 1, by omega⟩ ⟨0, hm⟩,
          decide (Odd (n + (3 * n + j))))) := by
  have hn : 1 ≤ n := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [diagId_rect_zero_pos hm 0 hj₂, diagId_leftSq]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [Nat.odd_iff]; omega))]
    split_ifs <;> first | omega | exact diagLabelOfRay_congr (by omega) rfl
  · rw [diagId_rect_zero_neg hm 0 hj₁ hj₂, diagId_leftSq]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [Nat.odd_iff]; omega))]
    split_ifs <;> first | omega | exact diagLabelOfRay_congr (by omega) rfl
  · rw [diagId_rect_zero_pos hm 1 hj₂, diagId_leftSq]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [Nat.odd_iff]; omega))]
    split_ifs <;> first | omega |
      (rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four (by omega) (by omega))
          (show (n - j) + (n - 1) + 1 - n = 0 * n + (n - j) by omega) rfl,
        diagLabelOfRay_false_of_mod_ne_zero hn (by omega) (by omega) (by omega)]
       exact diagLabelOfRay_congr (by omega) rfl)
  · rw [diagId_rect_zero_neg hm 1 hj₁ hj₂, diagId_leftSq]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [Nat.odd_iff]; omega))]
    split_ifs <;> first | omega | exact diagLabelOfRay_congr (by omega) rfl
  · rw [diagId_rect_zero_pos hm 2 hj₂, diagId_leftSq]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [Nat.odd_iff]; omega))]
    split_ifs <;> first | omega |
      (rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four (by omega) (by omega))
          (show n + (n - j - 0) = 1 * n + (n - j) by omega) rfl,
        diagLabelOfRay_false_of_mod_ne_zero hn (by omega) (by omega) (by omega)]
       exact diagLabelOfRay_congr (by omega) rfl)
  · rw [diagId_rect_zero_neg hm 2 hj₁ hj₂, diagId_leftSq]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [Nat.odd_iff]; omega))]
    split_ifs <;> first | omega |
      (symm
       rw [diagLabelOfRay_false_of_mod_ne_zero hn (q := (2 : Fin 4).1) (j := j) (by decide) hj₁ hj₂]
       exact diagLabelOfRay_congr (by dsimp; omega) rfl)
  · rw [diagId_rect_zero_pos hm 3 hj₂, diagId_leftSq]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [Nat.odd_iff]; omega))]
    split_ifs <;> first | omega | exact diagLabelOfRay_congr (by dsimp; omega) rfl
  · rw [diagId_rect_zero_neg hm 3 hj₁ hj₂, diagId_leftSq]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [Nat.odd_iff]; omega))]
    split_ifs <;> first | omega |
      (symm
       rw [diagLabelOfRay_false_of_mod_ne_zero hn (q := (3 : Fin 4).1) (j := j) (by decide) hj₁ hj₂]
       exact diagLabelOfRay_congr (by dsimp; omega) rfl)

private lemma diagLabelOfRay_pullback_eq {n m q d : ℕ} (hn : 1 ≤ n)
    (hd₁ : 1 ≤ d) (hd₂ : d < n) :
    diagLabelOfRay (m := m) hn ((((q * n + d : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat
        ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))) true =
      diagLabelOfRay (m := m) hn ((((q + 1) % 4) * n + (n - d) + m) % (4 * n))
        (Nat.mod_lt _ (by omega)) false := by
  set k : ℕ := m / n; set r : ℕ := m % n
  have hr : r < n := Nat.mod_lt m (by omega)
  have hm_eq : m = k * n + r := by dsimp [k, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod m n).symm
  rcases lt_trichotomy d r with hdr | hdeq | hrd
  · set qL : ℕ := (((q : ℤ) - (k : ℤ) - 1) % 4).toNat
    have hqL0 : 0 ≤ ((q : ℤ) - (k : ℤ) - 1) % 4 := Int.emod_nonneg _ (by omega)
    have hqL_lt : qL < 4 := (Int.toNat_lt hqL0).2 (Int.emod_lt_of_pos _ (by omega))
    have hqL_coe : (qL : ℤ) = ((q : ℤ) - (k : ℤ) - 1) % 4 := Int.toNat_of_nonneg hqL0
    have hLHS_val :
        ((((q * n + d : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat = qL * n + (n + d - r) := by
      rw [show (((q * n + d : ℕ) : ℤ) - (m : ℤ)) =
          ((q : ℤ) - (k : ℤ) - 1) * (n : ℤ) + ((n + d - r : ℕ) : ℤ) by
        rw [hm_eq]; push_cast; rw [Int.sub_mul, Int.sub_mul, Int.one_mul,
          show ((n + d - r : ℕ) : ℤ) = (n : ℤ) + (d : ℤ) - (r : ℤ) by omega]; omega]
      exact int_mul_add_emod_four_mul_toNat _ (by omega)
    set qR : ℕ := ((q + 1) % 4 + k + 1) % 4
    have hqR_lt : qR < 4 := Nat.mod_lt _ (by omega)
    have hRHS_val : (((q + 1) % 4) * n + (n - d) + m) % (4 * n) = qR * n + (r - d) := by
      rw [show ((q + 1) % 4) * n + (n - d) + m = ((q + 1) % 4 + k + 1) * n + (r - d) by
        rw [hm_eq, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega]
      exact nat_mul_add_mod_four_mul _ (by omega)
    rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four hqL_lt (by omega)) hLHS_val rfl,
      diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four hqR_lt (by omega)) hRHS_val rfl,
      diagLabelOfRay_false_of_mod_ne_zero hn hqR_lt (by omega) (by omega),
      diagLabelOfRay_congr (hn₂ := hn)
        (hv₂ := mul_add_lt_four (Nat.mod_lt _ (by omega)) (by omega))
        (show ((qR + 1) % 4) * n + (n - (r - d)) = ((qR + 1) % 4) * n + (n + d - r) by omega) rfl,
      diagLabelOfRay_true_of_mod_ne_zero hn hqL_lt (by omega) (by omega),
      diagLabelOfRay_true_of_mod_ne_zero hn (Nat.mod_lt _ (by omega)) (by omega) (by omega)]
    dsimp only
    have hna : ¬(0 < m % n ∧ n + d - r = n - m % n) := by dsimp [r] at *; omega
    have hnf : ¬(n + d - r + m % n < n) := by dsimp [r] at *; omega
    rw [dite_eq_right_of_eq_false (eq_false hna), dite_eq_right_of_eq_false (eq_false hnf),
      dite_eq_right_of_eq_false (eq_false hna), dite_eq_right_of_eq_false (eq_false hnf)]
    congr 1; apply Fin.ext; dsimp only; split_ifs with hk
    · dsimp [qR] at *; omega
    · rw [Nat.not_odd_iff_even] at hk; obtain ⟨c, hc⟩ := hk; dsimp [qR] at *; omega
  · subst hdeq
    set qL : ℕ := (((q : ℤ) - (k : ℤ)) % 4).toNat
    have hqL0 : 0 ≤ ((q : ℤ) - (k : ℤ)) % 4 := Int.emod_nonneg _ (by omega)
    have hqL_lt : qL < 4 := (Int.toNat_lt hqL0).2 (Int.emod_lt_of_pos _ (by omega))
    have hqL_coe : (qL : ℤ) = ((q : ℤ) - (k : ℤ)) % 4 := Int.toNat_of_nonneg hqL0
    have hLHS_val : ((((q * n + r : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat = qL * n := by
      rw [show (((q * n + r : ℕ) : ℤ) - (m : ℤ)) = ((q : ℤ) - (k : ℤ)) * (n : ℤ) + ((0 : ℕ) : ℤ) by
        rw [hm_eq]; push_cast; rw [Int.sub_mul]; omega]
      simpa using int_mul_add_emod_four_mul_toNat _ hn
    set qR : ℕ := ((q + 1) % 4 + k + 1) % 4
    have hqR_lt : qR < 4 := Nat.mod_lt _ (by omega)
    have hRHS_val : (((q + 1) % 4) * n + (n - r) + m) % (4 * n) = qR * n := by
      rw [show ((q + 1) % 4) * n + (n - r) + m = ((q + 1) % 4 + k + 1) * n + 0 by
        rw [hm_eq, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega]
      simpa using nat_mul_add_mod_four_mul _ hn
    rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_lt_four hn hqL_lt) hLHS_val rfl,
      diagLabelOfRay_mul_true hn ⟨qL, hqL_lt⟩,
      diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_lt_four hn hqR_lt) hRHS_val rfl,
      diagLabelOfRay_mul_false hn ⟨qR, hqR_lt⟩]
    simp only [show m % n ≠ 0 by dsimp [r] at hd₁; omega, ↓reduceIte]
    apply congrArg DiagLabel.openBase; apply Fin.ext; dsimp only
    set zR : ℤ := (qR : ℤ) - 2 * (k : ℤ) - 2
    have hzR_coe : ((zR % 4).toNat : ℤ) = zR % 4 :=
      Int.toNat_of_nonneg (Int.emod_nonneg zR (by omega))
    dsimp [qR, zR, k] at *; omega
  · set qL : ℕ := (((q : ℤ) - (k : ℤ)) % 4).toNat
    have hqL0 : 0 ≤ ((q : ℤ) - (k : ℤ)) % 4 := Int.emod_nonneg _ (by omega)
    have hqL_lt : qL < 4 := (Int.toNat_lt hqL0).2 (Int.emod_lt_of_pos _ (by omega))
    have hqL_coe : (qL : ℤ) = ((q : ℤ) - (k : ℤ)) % 4 := Int.toNat_of_nonneg hqL0
    have hLHS_val :
        ((((q * n + d : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat = qL * n + (d - r) := by
      rw [show (((q * n + d : ℕ) : ℤ) - (m : ℤ)) =
          ((q : ℤ) - (k : ℤ)) * (n : ℤ) + ((d - r : ℕ) : ℤ) by
        rw [hm_eq]; push_cast; rw [Int.sub_mul, show ((d - r : ℕ) : ℤ) = (d : ℤ) - (r : ℤ) by omega]
        omega]
      exact int_mul_add_emod_four_mul_toNat _ (by omega)
    set qR : ℕ := ((q + 1) % 4 + k) % 4
    have hqR_lt : qR < 4 := Nat.mod_lt _ (by omega)
    have hRHS_val : (((q + 1) % 4) * n + (n - d) + m) % (4 * n) = qR * n + (n - d + r) := by
      rw [show ((q + 1) % 4) * n + (n - d) + m = ((q + 1) % 4 + k) * n + (n - d + r) by
        rw [hm_eq, Nat.add_mul]; omega]
      exact nat_mul_add_mod_four_mul _ (by omega)
    rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four hqL_lt (by omega)) hLHS_val rfl,
      diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four hqR_lt (by omega)) hRHS_val rfl,
      diagLabelOfRay_false_of_mod_ne_zero hn hqR_lt (by omega) (by omega),
      diagLabelOfRay_congr (hn₂ := hn)
        (hv₂ := mul_add_lt_four (Nat.mod_lt _ (by omega)) (by omega))
        (show ((qR + 1) % 4) * n + (n - (n - d + r)) = ((qR + 1) % 4) * n + (d - r) by omega) rfl,
      diagLabelOfRay_true_of_mod_ne_zero hn hqL_lt (by omega) (by omega),
      diagLabelOfRay_true_of_mod_ne_zero hn (Nat.mod_lt _ (by omega)) (by omega) (by omega)]
    dsimp only
    have hna : ¬(0 < m % n ∧ d - r = n - m % n) := by dsimp [r] at *; omega
    have hf : d - r + m % n < n := by dsimp [r] at *; omega
    rw [dite_eq_right_of_eq_false (eq_false hna), dite_eq_left_of_eq_true (eq_true hf),
      dite_eq_right_of_eq_false (eq_false hna), dite_eq_left_of_eq_true (eq_true hf)]
    congr 1; apply Fin.ext; dsimp only; split_ifs with hk
    · obtain ⟨c, hc⟩ := hk; dsimp [qR] at *; omega
    · dsimp [qR] at *; omega

private lemma diagId_rect_last_neg {n m : ℕ} (hm : 1 ≤ m) (f : Fin 4) {j : ℕ} (hj₂ : j < n)
    {b : Bool} (hb : b = decide (Odd (n + (f.1 * n + j) + m)) := by simp) :
    diagId (PrismSquare.rect (n := n) (m := m) f ⟨j, hj₂⟩ ⟨m - 1, by omega⟩, b) =
      diagLabelOfRay (by omega) ((f.1 * n + j + m) % (4 * n)) (Nat.mod_lt _ (by omega)) false := by
  subst hb
  have h1 : (decide (Odd (n + (f.1 * n + j) + (m - 1))) ==
      decide (Odd (n + (f.1 * n + j) + m))) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, decide_eq_decide, Nat.odd_iff]; omega
  rw [diagId_rect]; dsimp only; rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact diagLabelOfRay_congr (by congr 1; omega) rfl

private lemma diagId_rect_last_pos {n m : ℕ} (hm : 1 ≤ m) (f : Fin 4) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j < n) {b : Bool}
    (hb : b = decide (Odd (n + (f.1 * n + j) + m)) := by simp) :
    diagId (PrismSquare.rect (n := n) (m := m) f ⟨j - 1, by omega⟩ ⟨m - 1, by omega⟩, b) =
      diagLabelOfRay (by omega) ((((f.1 * n + j : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat
        ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2
          (Int.emod_lt_of_pos _ (by omega))) true := by
  subst hb
  have h1 : (decide (Odd (n + (f.1 * n + (j - 1)) + (m - 1))) ==
      decide (Odd (n + (f.1 * n + j) + m))) = true := by
    simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega
  rw [diagId_rect]; dsimp only; rw [h1]; simp only [↓reduceIte]
  apply diagLabelOfRay_congr _ rfl; congr 2; omega

/-- Step invariance of `diagId` across all eight boundary diagonal transitions between the right
square face `PrismSquare.rightSq` and the four rectangular faces `PrismSquare.rect` at `z = m - 1`
for `1 ≤ j < n` and `1 ≤ m`. -/
theorem diagId_rightSq_rect_edges {n m j : ℕ} (hm : 1 ≤ m) (hj₁ : 1 ≤ j) (hj₂ : j < n) :
    (diagId (PrismSquare.rightSq (n := n) ⟨n - 1, by omega⟩ ⟨j - 1, by omega⟩,
        decide (Odd (n + j + m))) =
        diagId (PrismSquare.rect (m := m) 0 ⟨j, hj₂⟩ ⟨m - 1, by omega⟩, decide (Odd (n + j + m)))) ∧
      (diagId (PrismSquare.rightSq ⟨n - 1, by omega⟩ ⟨j, hj₂⟩, decide (Odd (n + j + m))) =
        diagId (PrismSquare.rect (n := n) (m := m) 0 ⟨j - 1, by omega⟩ ⟨m - 1, by omega⟩,
          decide (Odd (n + j + m)))) ∧
      (diagId (PrismSquare.rightSq (n := n) ⟨n - j, by omega⟩ ⟨n - 1, by omega⟩,
        decide (Odd (n + (n + j) + m))) =
        diagId (PrismSquare.rect (m := m) 1 ⟨j, hj₂⟩ ⟨m - 1, by omega⟩,
          decide (Odd (n + (n + j) + m)))) ∧
      (diagId (PrismSquare.rightSq (n := n) ⟨n - 1 - j, by omega⟩ ⟨n - 1, by omega⟩,
        decide (Odd (n + (n + j) + m))) =
        diagId (PrismSquare.rect (n := n) (m := m) 1 ⟨j - 1, by omega⟩ ⟨m - 1, by omega⟩,
          decide (Odd (n + (n + j) + m)))) ∧
      (diagId (PrismSquare.rightSq (n := n) ⟨0, by omega⟩ ⟨n - j, by omega⟩,
        decide (Odd (n + (2 * n + j) + m))) =
        diagId (PrismSquare.rect (m := m) 2 ⟨j, hj₂⟩ ⟨m - 1, by omega⟩,
          decide (Odd (n + (2 * n + j) + m)))) ∧
      (diagId (PrismSquare.rightSq (n := n) ⟨0, by omega⟩ ⟨n - 1 - j, by omega⟩,
        decide (Odd (n + (2 * n + j) + m))) =
        diagId (PrismSquare.rect (n := n) (m := m) 2 ⟨j - 1, by omega⟩ ⟨m - 1, by omega⟩,
          decide (Odd (n + (2 * n + j) + m)))) ∧
      (diagId (PrismSquare.rightSq (n := n) ⟨j - 1, by omega⟩ ⟨0, by omega⟩,
        decide (Odd (n + (3 * n + j) + m))) =
        diagId (PrismSquare.rect (m := m) 3 ⟨j, hj₂⟩ ⟨m - 1, by omega⟩,
          decide (Odd (n + (3 * n + j) + m)))) ∧
      (diagId (PrismSquare.rightSq ⟨j, hj₂⟩ ⟨0, by omega⟩, decide (Odd (n + (3 * n + j) + m))) =
        diagId (PrismSquare.rect (n := n) (m := m) 3 ⟨j - 1, by omega⟩ ⟨m - 1, by omega⟩,
          decide (Odd (n + (3 * n + j) + m)))) := by
  have hn : 1 ≤ n := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [diagId_rect_last_neg hm 0 hj₂, diagId_rightSq]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by
      simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega))]
    split_ifs <;> first | omega | exact diagLabelOfRay_congr (by congr 1; omega) rfl
  · rw [diagId_rect_last_pos hm 0 hj₁ hj₂, diagId_rightSq]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega))]
    split_ifs <;> first | omega | exact diagLabelOfRay_congr (by congr 2; dsimp; omega) rfl
  · rw [diagId_rect_last_neg hm 1 hj₂, diagId_rightSq]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega))]
    split_ifs <;> first | omega |
      (trans diagLabelOfRay hn ((((0 * n + (n - j) : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat
          ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))) true
       · exact diagLabelOfRay_congr
           (by congr 2; rw [show (n - j) + (n - 1) + 1 - n = 0 * n + (n - j) by omega]) rfl
       · rw [diagLabelOfRay_pullback_eq hn (by omega) (by omega)]
         exact diagLabelOfRay_congr (by congr 1; omega) rfl)
  · rw [diagId_rect_last_pos hm 1 hj₁ hj₂, diagId_rightSq]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by
      simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega))]
    split_ifs <;> first | omega | exact diagLabelOfRay_congr (by congr 2; dsimp; omega) rfl
  · rw [diagId_rect_last_neg hm 2 hj₂, diagId_rightSq]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by
      simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega))]
    split_ifs <;> first | omega |
      (trans diagLabelOfRay hn ((((1 * n + (n - j) : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat
          ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))) true
       · exact diagLabelOfRay_congr
           (by congr 2; rw [show n + (n - j - 0) = 1 * n + (n - j) by omega]) rfl
       · rw [diagLabelOfRay_pullback_eq hn (by omega) (by omega)]
         exact diagLabelOfRay_congr (by congr 1; omega) rfl)
  · rw [diagId_rect_last_pos hm 2 hj₁ hj₂, diagId_rightSq]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega))]
    split_ifs <;> first | omega |
      (symm; rw [diagLabelOfRay_pullback_eq hn (q := (2 : Fin 4).1) (d := j) hj₁ hj₂]
       exact diagLabelOfRay_congr (by dsimp; congr 1; omega) rfl)
  · rw [diagId_rect_last_neg hm 3 hj₂, diagId_rightSq]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega))]
    split_ifs <;> first | omega | exact diagLabelOfRay_congr (by congr 1; omega) rfl
  · rw [diagId_rect_last_pos hm 3 hj₁ hj₂, diagId_rightSq]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by
      simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega))]
    split_ifs <;> first | omega |
      (symm; rw [diagLabelOfRay_pullback_eq hn (q := (3 : Fin 4).1) (d := j) hj₁ hj₂]
       exact diagLabelOfRay_congr (by dsimp; congr 1; omega) rfl)

/-! ### Surjectivity, Square-Face Witnesses, and Cuboid Corners -/

private lemma exists_leftSq_and_rightSq_of_ray {n m q d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hq : q < 4) (hd₁ : 1 ≤ d) (hd₂ : d < n) (hw_mod : (d + m % n) % n ≠ 0) :
    (∃ x y : Fin n, ∃ b : Bool,
        diagId (PrismSquare.leftSq (m := m) x y, b) =
          diagLabelOfRay hn (q * n + d) (mul_add_lt_four hq hd₂) true) ∧
      (∃ x y : Fin n, ∃ b : Bool,
        diagId (PrismSquare.rightSq (m := m) x y, b) =
          diagLabelOfRay hn (q * n + d) (mul_add_lt_four hq hd₂) true) := by
  refine ⟨?_, ?_⟩
  · have hedges := diagId_leftSq_rect_edges (n := n) hm hd₁ hd₂
    rcases lt_four_cases hq with rfl | rfl | rfl | rfl
    · exact ⟨⟨n - 1, by omega⟩, ⟨d - 1, by omega⟩, _,
        hedges.1.trans ((diagId_rect_zero_pos hm 0 hd₂).trans (diagLabelOfRay_congr (by simp) rfl))⟩
    · exact ⟨⟨n - d, by omega⟩, ⟨n - 1, by omega⟩, _,
        hedges.2.2.1.trans ((diagId_rect_zero_pos hm 1 hd₂).trans
          (diagLabelOfRay_congr (by simp) rfl))⟩
    · exact ⟨⟨0, by omega⟩, ⟨n - d, by omega⟩, _,
        hedges.2.2.2.2.1.trans (diagId_rect_zero_pos hm 2 hd₂)⟩
    · exact ⟨⟨d - 1, by omega⟩, ⟨0, by omega⟩, _,
        hedges.2.2.2.2.2.2.1.trans (diagId_rect_zero_pos hm 3 hd₂)⟩
  · set w : ℕ := (q * n + d + m) % (4 * n)
    have hw_lt : w < 4 * n := Nat.mod_lt _ (by omega)
    set qR : ℕ := w / n; set dR : ℕ := w % n
    have hqR : qR < 4 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    have hdR_lt : dR < n := Nat.mod_lt w (by omega)
    have hdR_pos : 1 ≤ dR := by
      have h4 : w % n = (q * n + d + m) % n := Nat.mod_mod_of_dvd _ (dvd_mul_left n 4)
      have hm_eq : m = (m / n) * n + m % n := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod m n).symm
      rw [show q * n + d + m = (d + m % n) + n * (q + m / n) by
        (conv_lhs => rw [hm_eq])
        rw [Nat.mul_add n q (m / n), Nat.mul_comm n q, Nat.mul_comm n (m / n)]; omega,
        Nat.add_mul_mod_self_left] at h4; dsimp [dR]; omega
    have hw_eq : qR * n + dR = w := by dsimp [qR, dR]; rw [Nat.mul_comm]; exact Nat.div_add_mod w n
    have hpull : ((((qR * n + dR : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat = q * n + d := by
      rw [hw_eq]
      have hdivZ : (w : ℤ) - (m : ℤ) =
          ((q * n + d : ℕ) : ℤ) + (4 * (n : ℤ)) * (-((((q * n + d + m) / (4 * n) : ℕ) : ℤ))) := by
        have hZ : (w : ℤ) + (4 * (n : ℤ)) * (((q * n + d + m) / (4 * n) : ℕ) : ℤ) =
            ((q * n + d : ℕ) : ℤ) + (m : ℤ) := by
          exact_mod_cast (Nat.add_comm _ _).trans (Nat.div_add_mod (q * n + d + m) (4 * n))
        rw [Int.mul_neg]; omega
      rw [hdivZ, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast mul_add_lt_four hq hd₂), Int.toNat_natCast]
    have hedges := diagId_rightSq_rect_edges (n := n) hm hdR_pos hdR_lt
    rcases lt_four_cases hqR with h0 | h1 | h2 | h3
    · exact ⟨⟨n - 1, by omega⟩, ⟨dR, hdR_lt⟩, _, hedges.2.1.trans
        ((diagId_rect_last_pos hm 0 hdR_pos hdR_lt).trans
          (diagLabelOfRay_congr (by rw [h0] at hpull; exact hpull) rfl))⟩
    · exact ⟨⟨n - 1 - dR, by omega⟩, ⟨n - 1, by omega⟩, _, hedges.2.2.2.1.trans
        ((diagId_rect_last_pos hm 1 hdR_pos hdR_lt).trans
          (diagLabelOfRay_congr (by rw [h1] at hpull; exact hpull) rfl))⟩
    · exact ⟨⟨0, by omega⟩, ⟨n - 1 - dR, by omega⟩, _, hedges.2.2.2.2.2.1.trans
        ((diagId_rect_last_pos hm 2 hdR_pos hdR_lt).trans
          (diagLabelOfRay_congr (by rw [h2] at hpull; exact hpull) rfl))⟩
    · exact ⟨⟨dR, hdR_lt⟩, ⟨0, by omega⟩, _, hedges.2.2.2.2.2.2.2.trans
        ((diagId_rect_last_pos hm 3 hdR_pos hdR_lt).trans
          (diagLabelOfRay_congr (by rw [h3] at hpull; exact hpull) rfl))⟩

/-- Every closed diagonal label (`L.isClosedLabel = true`) on an `n × n × m` square prism (`1 ≤ n`,
`1 ≤ m`) is visited by at least one tagged square on `PrismSquare.leftSq` and at least one tagged
square on `PrismSquare.rightSq`. -/
theorem exists_leftSq_and_rightSq_of_isClosedLabel {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {L : DiagLabel n m} (hL : L.isClosedLabel = true) :
    (∃ x y : Fin n, ∃ b : Bool, diagId (PrismSquare.leftSq x y, b) = L) ∧
      (∃ x y : Fin n, ∃ b : Bool, diagId (PrismSquare.rightSq x y, b) = L) := by
  have hr : m % n < n := Nat.mod_lt m (by omega)
  cases L with
  | openLeftPos | openLeftNeg | openRightPos | openRightNeg | openBase _ | openAux _ =>
    exact nomatch hL
  | closedFirst i j =>
    have hi : i.1 < 4 := by have := i.isLt; split_ifs at this <;> omega
    have hj := j.isLt
    have hmod : (j.1 + 1 + m % n) % n ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have heq : diagLabelOfRay (m := m) hn (i.1 * n + (j.1 + 1))
        (mul_add_lt_four hi (by omega)) true = .closedFirst i j := by
      rw [diagLabelOfRay_true_of_mod_ne_zero hn hi (by omega) (by omega)]; dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1; apply Fin.ext; dsimp only; have hi' := i.isLt; split_ifs at hi' ⊢ <;> omega
    rw [← heq]; exact exists_leftSq_and_rightSq_of_ray hn hm hi (by omega) (by omega) hmod
  | closedSecond i j =>
    have hi : i.1 < 4 := by have := i.isLt; split_ifs at this <;> omega
    have hj := j.isLt; let d := n - m % n + 1 + j.1
    have hmod : (d + m % n) % n ≠ 0 := by
      rw [show d + m % n = (j.1 + 1) + n * 1 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]; omega
    have heq : diagLabelOfRay (m := m) hn (i.1 * n + d) (mul_add_lt_four hi (by omega)) true =
        .closedSecond i j := by
      rw [diagLabelOfRay_true_of_mod_ne_zero hn hi (by omega) (by omega)]; dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega))]
      congr 1
      · apply Fin.ext; dsimp only; have hi' := i.isLt; split_ifs at hi' ⊢ <;> omega
      · apply Fin.ext; dsimp only; omega
    rw [← heq]; exact exists_leftSq_and_rightSq_of_ray hn hm hi (by omega) (by omega) hmod

/-- For `1 ≤ n` and `1 ≤ m`, every canonical diagonal label in `DiagLabel n m` is realized by some
parity-tagged unit square under `diagId`. -/
theorem diagId_surjective {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Function.Surjective (diagId (n := n) (m := m)) := by
  intro L; have hr : m % n < n := Nat.mod_lt m (by omega)
  cases L with
  | openLeftPos =>
    exact ⟨(PrismSquare.leftSq ⟨0, hn⟩ ⟨0, hn⟩, false), by
      rw [diagId_leftSq]; dsimp only
      rw [show (decide (Odd (0 + 0)) == false) = true by decide]; simp⟩
  | openLeftNeg =>
    refine ⟨(PrismSquare.leftSq ⟨0, hn⟩ ⟨n - 1, by omega⟩, decide (Odd n)), ?_⟩
    rw [diagId_leftSq]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
        simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega)),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  | openRightPos =>
    exact ⟨(PrismSquare.rightSq ⟨0, hn⟩ ⟨0, hn⟩, decide (Odd m)), by
      rw [diagId_rightSq]; dsimp only; simp⟩
  | openRightNeg =>
    refine ⟨(PrismSquare.rightSq ⟨0, hn⟩ ⟨n - 1, by omega⟩, decide (Odd (n + m))), ?_⟩
    rw [diagId_rightSq]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
        simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff]; omega)),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  | openBase q =>
    exact ⟨(PrismSquare.rect q ⟨0, hn⟩ ⟨0, hm⟩, decide (Odd (n + q.1 * n))), by
      simpa [diagLabelOfRay_mul_true hn q] using diagId_rect_zero_pos (n := n) (m := m) hm q hn⟩
  | openAux q =>
    by_cases hmod0 : m % n = 0
    · let q' : Fin 4 := ⟨(q.1 + 3) % 4, Nat.mod_lt _ (by omega)⟩
      refine ⟨(PrismSquare.rect q' ⟨n - 1, by omega⟩ ⟨0, hm⟩, decide (Odd (n + q.1 * n))), ?_⟩
      have hpar : (decide (Odd (n + (q'.1 * n + (n - 1)) + 0)) ==
          decide (Odd (n + q.1 * n))) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, decide_eq_decide, Nat.odd_iff]
        rcases lt_four_cases q.isLt with h | h | h | h <;> (dsimp [q']; rw [h]; omega)
      rw [diagId_rect]; dsimp only; rw [hpar]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_lt_four hn q.isLt)
          (show (q'.1 * n + (n - 1) + 1 + 0) % (4 * n) = q.1 * n by
            rw [show q'.1 * n + (n - 1) + 1 + 0 = (q'.1 + 1) * n + 0 by
                rw [Nat.add_mul, Nat.one_mul]; omega,
              nat_mul_add_mod_four_mul _ hn, show (q'.1 + 1) % 4 = q.1 by dsimp [q']; omega,
              Nat.add_zero]) rfl,
        diagLabelOfRay_mul_false hn q]; simp [hmod0]
    · refine ⟨(PrismSquare.rect q ⟨n - m % n, by omega⟩ ⟨0, hm⟩,
          decide (Odd (n + (q.1 * n + (n - m % n))))), ?_⟩
      rw [diagId_rect_zero_pos hm q (by omega),
        diagLabelOfRay_true_of_mod_ne_zero hn q.isLt (by omega) (by omega)]; dsimp only
      exact dite_eq_left_of_eq_true (eq_true ⟨by omega, rfl⟩)
  | closedFirst i j =>
    obtain ⟨x, y, b, h⟩ :=
      (exists_leftSq_and_rightSq_of_isClosedLabel hn hm (L := .closedFirst i j) rfl).1
    exact ⟨(_, b), h⟩
  | closedSecond i j =>
    obtain ⟨x, y, b, h⟩ :=
      (exists_leftSq_and_rightSq_of_isClosedLabel hn hm (L := .closedSecond i j) rfl).1
    exact ⟨(_, b), h⟩

private lemma perimPoint_mod_eq_zero_of_cuboid_xy {n t : ℕ} (hn : 1 ≤ n)
    (hx : (perimPoint n t).1 = 0 ∨ (perimPoint n t).1 = (n : ℤ))
    (hy : (perimPoint n t).2 = 0 ∨ (perimPoint n t).2 = (n : ℤ)) :
    t % n = 0 := by
  rw [(Nat.mod_mod_of_dvd t (dvd_mul_left n 4)).symm]
  rw [perimPoint_def] at hx hy; dsimp only at hx hy
  set t' := t % (4 * n)
  have ht' : t' < 4 * n := Nat.mod_lt t (by omega)
  split_ifs at hx hy
  · dsimp at hx hy; rw [show t' = 0 by omega, Nat.zero_mod]
  · dsimp at hx hy; rw [show t' = 1 * n + 0 by omega, mul_add_mod_eq hn]
  · dsimp at hx hy; rw [show t' = 2 * n + 0 by omega, mul_add_mod_eq hn]
  · dsimp at hx hy; rw [show t' = 3 * n + 0 by omega, mul_add_mod_eq hn]

private lemma isClosedLabel_diagLabelOfRay_of_mod_eq_zero {n m : ℕ} (hn : 1 ≤ n)
    {v : ℕ} (hv : v < 4 * n) (dr : Bool) (hmod : v % n = 0) :
    (diagLabelOfRay (m := m) hn v hv dr).isClosedLabel = false := by
  set q : ℕ := v / n
  have hq : q < 4 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have hv0 : v = q * n := by
    have := Nat.div_add_mod v n; rw [Nat.mul_comm] at this; dsimp [q]; omega
  cases dr with
  | true =>
    rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_lt_four hn hq) hv0 rfl,
      diagLabelOfRay_mul_true hn ⟨q, hq⟩]; rfl
  | false =>
    rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_lt_four hn hq) hv0 rfl,
      diagLabelOfRay_mul_false hn ⟨q, hq⟩]; split_ifs <;> rfl

private lemma vertexParity_squareCornerAt_rect_zero {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m) :
    vertexParity (squareCornerAt (PrismSquare.rect f u z) 0) =
      decide (Odd (n + (f.1 * n + u.1) + z.1)) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt u.pos; have := u.isLt
  simp only [squareCornerAt_rect_zero, vertexParity_mk]
  rcases lt_four_cases f.isLt with h | h | h | h
  · rw [h]; simp only [Nat.zero_mul, Nat.zero_add]; rw [perimPoint_side_zero hn (by omega)]
    simp only [decide_eq_decide, Int.odd_iff, Nat.odd_iff]; omega
  · rw [h, show 1 * n + u.1 = n + u.1 by omega, perimPoint_side_one hn (by omega)]
    simp only [decide_eq_decide, Int.odd_iff, Nat.odd_iff]; omega
  · rw [h, perimPoint_side_two hn (by omega)]
    simp only [decide_eq_decide, Int.odd_iff, Nat.odd_iff]; omega
  · rw [h, perimPoint_side_three hn (by omega)]
    simp only [decide_eq_decide, Int.odd_iff, Nat.odd_iff]; omega

private lemma isClosedLabel_diagId_leftSq_major {n m : ℕ} (x y : Fin n) {b : Bool}
    (h : ((decide (Odd (x.1 + y.1)) == b) = true ∧ x.1 = y.1) ∨
      ((decide (Odd (x.1 + y.1)) == b) = false ∧ x.1 + y.1 + 1 = n)) :
    (diagId (PrismSquare.leftSq (m := m) x y, b)).isClosedLabel = false := by
  rw [diagId_leftSq]; dsimp only
  rcases h with ⟨hsl, hxy⟩ | ⟨hsl, hsum⟩
  · rw [hsl, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_left_of_eq_true _ _ (eq_true hxy)]; rfl
  · rw [hsl, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      ite_eq_left_of_eq_true _ _ (eq_true hsum)]; rfl

private lemma isClosedLabel_diagId_rightSq_major {n m : ℕ} (x y : Fin n) {b : Bool}
    (h : ((decide (Odd (x.1 + y.1 + m)) == b) = true ∧ x.1 = y.1) ∨
      ((decide (Odd (x.1 + y.1 + m)) == b) = false ∧ x.1 + y.1 + 1 = n)) :
    (diagId (PrismSquare.rightSq (m := m) x y, b)).isClosedLabel = false := by
  rw [diagId_rightSq]; dsimp only
  rcases h with ⟨hsl, hxy⟩ | ⟨hsl, hsum⟩
  · rw [hsl, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_left_of_eq_true _ _ (eq_true hxy)]; rfl
  · rw [hsl, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      ite_eq_left_of_eq_true _ _ (eq_true hsum)]; rfl

/-- Any parity-tagged unit square `p : PrismSquare n m × Bool` possessing a cuboid-corner vertex
`v ∈ {0, n} × {0, n} × {0, m}` of matching parity `vertexParity v = p.2` maps under `diagId` to an
open diagonal label (`(diagId p).isClosedLabel = false`). -/
theorem isClosedLabel_diagId_of_corner {n m : ℕ} {p : PrismSquare n m × Bool}
    {v : ℤ × ℤ × ℤ} (hv : v ∈ squareCorners p.1) (hpar : vertexParity v = p.2)
    (hx : v.1 = 0 ∨ v.1 = (n : ℤ)) (hy : v.2.1 = 0 ∨ v.2.1 = (n : ℤ))
    (hz : v.2.2 = 0 ∨ v.2.2 = (m : ℤ)) :
    (diagId p).isClosedLabel = false := by
  rcases p with ⟨s, b⟩; dsimp only at hv hpar; subst hpar
  rcases mem_squareCorners_iff.mp hv with ⟨c, rfl⟩
  have hc : (c = 0 ∨ c = 2) ∨ (c = 1 ∨ c = 3) := by
    rcases c with ⟨_ | _ | _ | _ | i, hi⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
    · omega
  cases s with
  | leftSq x y =>
    have := x.isLt; have := y.isLt
    rcases hc with h02 | h13
    · rcases h02 with rfl | rfl <;>
        (simp only [squareCornerAt_leftSq_zero, squareCornerAt_leftSq_two,
           vertexParity_mk] at hx hy ⊢
         exact isClosedLabel_diagId_leftSq_major x y (Or.inl
           ⟨by simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff, Int.odd_iff]; omega,
             by omega⟩))
    · rcases h13 with rfl | rfl <;>
        (simp only [squareCornerAt_leftSq_one, squareCornerAt_leftSq_three,
           vertexParity_mk] at hx hy ⊢
         exact isClosedLabel_diagId_leftSq_major x y (Or.inr
           ⟨by simp only [beq_eq_false_iff_ne, ne_eq, decide_eq_decide, Nat.odd_iff, Int.odd_iff]
               omega, by omega⟩))
  | rightSq x y =>
    have := x.isLt; have := y.isLt
    rcases hc with h02 | h13
    · rcases h02 with rfl | rfl <;>
        (simp only [squareCornerAt_rightSq_zero, squareCornerAt_rightSq_two,
           vertexParity_mk] at hx hy ⊢
         exact isClosedLabel_diagId_rightSq_major x y (Or.inl
           ⟨by simp only [beq_iff_eq, decide_eq_decide, Nat.odd_iff, Int.odd_iff]; omega,
             by omega⟩))
    · rcases h13 with rfl | rfl <;>
        (simp only [squareCornerAt_rightSq_one, squareCornerAt_rightSq_three,
           vertexParity_mk] at hx hy ⊢
         exact isClosedLabel_diagId_rightSq_major x y (Or.inr
           ⟨by simp only [beq_eq_false_iff_ne, ne_eq, decide_eq_decide, Nat.odd_iff, Int.odd_iff]
               omega, by omega⟩))
  | rect f u z =>
    have hn : 1 ≤ n := Nat.succ_le_of_lt u.pos; have := z.isLt
    set k := m / n; set r := m % n
    have hr : r < n := Nat.mod_lt m (by omega)
    have hm_eq : m = k * n + r := by
      dsimp [k, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod m n).symm
    have hneg_beq : (decide (Odd (n + (f.1 * n + u.1) + z.1)) ==
        !decide (Odd (n + (f.1 * n + u.1) + z.1))) = false := by
      cases decide (Odd (n + (f.1 * n + u.1) + z.1)) <;> rfl
    rcases hc with (rfl | rfl) | (rfl | rfl)
    · simp only [squareCornerAt_rect_zero] at hx hy hz
      have hz0 : z.1 = 0 := by omega
      have hu0 : u.1 = 0 := by
        have ht := perimPoint_mod_eq_zero_of_cuboid_xy hn hx hy; rwa [mul_add_mod_eq u.isLt] at ht
      rw [vertexParity_squareCornerAt_rect_zero, diagId_rect]; dsimp only
      simp only [beq_self_eq_true, ↓reduceIte]
      apply isClosedLabel_diagLabelOfRay_of_mod_eq_zero hn
      rw [hu0, hz0, Nat.cast_zero, Int.sub_zero,
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast mul_add_lt_four f.isLt hn),
        Int.toNat_natCast]
      exact mul_add_mod_eq hn
    · simp only [squareCornerAt_rect_two] at hx hy hz
      have hzm : z.1 + 1 = m := by omega
      have ht1_mod : (f.1 * n + u.1 + 1) % n = 0 := perimPoint_mod_eq_zero_of_cuboid_xy hn hx hy
      have hu1 : u.1 + 1 = n := by
        rcases (by have := u.isLt; omega : u.1 + 1 < n ∨ u.1 + 1 = n) with hlt | heq
        · exfalso; have hmod := mul_add_mod_eq (q := f.1) (j := u.1 + 1) hlt
          rw [show f.1 * n + (u.1 + 1) = f.1 * n + u.1 + 1 by omega, ht1_mod] at hmod; omega
        · exact heq
      rw [vertexParity_squareCornerAt_two, vertexParity_squareCornerAt_rect_zero, diagId_rect]
      dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
      have ht1_eq : f.1 * n + u.1 + 1 = (f.1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
      by_cases hr0 : r = 0
      · apply isClosedLabel_diagLabelOfRay_of_mod_eq_zero hn
        rw [show ((f.1 * n + u.1 : ℕ) : ℤ) - (z.1 : ℤ) =
            ((f.1 : ℤ) + 1 - (k : ℤ)) * (n : ℤ) + ((0 : ℕ) : ℤ) by
          rw [Int.sub_mul, Int.add_mul, Int.one_mul]; omega,
          int_mul_add_emod_four_mul_toNat _ hn, mul_add_mod_eq hn]
      · set qL := (((f.1 : ℤ) - (k : ℤ)) % 4).toNat
        have hqL : qL < 4 := (Int.toNat_lt (Int.emod_nonneg _ (by omega))).2
          (Int.emod_lt_of_pos _ (by omega))
        have hval : ((((f.1 * n + u.1 : ℕ) : ℤ) - (z.1 : ℤ)) % (4 * (n : ℤ))).toNat =
            qL * n + (n - r) := by
          rw [show ((f.1 * n + u.1 : ℕ) : ℤ) - (z.1 : ℤ) =
              ((f.1 : ℤ) - (k : ℤ)) * (n : ℤ) + ((n - r : ℕ) : ℤ) by
            rw [Int.sub_mul, show ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) by omega]; omega]
          exact int_mul_add_emod_four_mul_toNat _ (by omega)
        rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four hqL (by omega)) hval rfl,
          diagLabelOfRay_true_of_mod_ne_zero hn hqL (by omega) (by omega)]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true ⟨by dsimp [r] at hr0; omega, rfl⟩)]; rfl
    · simp only [squareCornerAt_rect_one] at hx hy hz
      have hz0 : z.1 = 0 := by omega
      rw [vertexParity_squareCornerAt_one, vertexParity_squareCornerAt_rect_zero, diagId_rect]
      dsimp only; rw [hneg_beq]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply isClosedLabel_diagLabelOfRay_of_mod_eq_zero hn
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left n 4), hz0, Nat.add_zero]
      exact perimPoint_mod_eq_zero_of_cuboid_xy hn hx hy
    · simp only [squareCornerAt_rect_three] at hx hy hz
      have hzm : z.1 + 1 = m := by omega
      have hu0 : u.1 = 0 := by
        have ht := perimPoint_mod_eq_zero_of_cuboid_xy hn hx hy; rwa [mul_add_mod_eq u.isLt] at ht
      rw [vertexParity_squareCornerAt_three, vertexParity_squareCornerAt_one,
        vertexParity_squareCornerAt_rect_zero, diagId_rect]; dsimp only
      rw [hneg_beq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsum : f.1 * n + u.1 + 1 + z.1 = (f.1 + k) * n + r := by
        rw [hu0, Nat.add_zero, show f.1 * n + 1 + z.1 = f.1 * n + m by omega, hm_eq, Nat.add_mul]
        omega
      by_cases hr0 : r = 0
      · apply isClosedLabel_diagLabelOfRay_of_mod_eq_zero hn
        rw [hsum, hr0, Nat.add_zero, Nat.mod_mod_of_dvd _ (dvd_mul_left n 4), Nat.mul_mod_left]
      · have hval : (f.1 * n + u.1 + 1 + z.1) % (4 * n) = ((f.1 + k) % 4) * n + r := by
          rw [hsum]; exact nat_mul_add_mod_four_mul _ hr
        rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := mul_add_lt_four (Nat.mod_lt _ (by omega)) hr) hval rfl,
          diagLabelOfRay_false_of_mod_ne_zero hn (Nat.mod_lt _ (by omega)) (by omega) hr,
          diagLabelOfRay_true_of_mod_ne_zero hn (Nat.mod_lt _ (by omega)) (by omega) (by omega)]
        dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨by dsimp [r] at hr0; omega, rfl⟩)]; rfl

end Papers.arxiv_2006_16014
