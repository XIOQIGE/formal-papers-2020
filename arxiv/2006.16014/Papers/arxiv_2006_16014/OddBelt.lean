module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liam H. Harris, Stephanie Perkins, Paul A.
   Roach, "Bishop Independence on the Surface of a Square Prism", arXiv:2006.16014,
   https://arxiv.org/abs/2006.16014v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liam H. Harris, Stephanie Perkins, and Paul A.
Roach, "Bishop Independence on the Surface of a Square Prism", arXiv:2006.16014 (v1),
https://arxiv.org/abs/2006.16014v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md.
-/

public import Papers.arxiv_2006_16014.Defs
public import Papers.arxiv_2006_16014.DiagLabels

/-!
# Equatorial and Meridian Belt Coordinates for Odd-Dimension Square Prisms

This module defines the three integer-indexed surface belt parametrizations `leftH`, `rightH`, and
`rightV` centered at the middle cells of `PrismSquare.leftSq` and `PrismSquare.rightSq` on an
$n \times n \times m$ square prism with $n$ odd, together with closed-form `diagId` and
`diagLabelOfRay` evaluations shared by both odd-$n$ independent bishop constructions
(`Odd (m / n)` and `Even (m / n)`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_16014.leftH`, `Papers.arxiv_2006_16014.rightH`,
  `Papers.arxiv_2006_16014.rightV`: horizontal equatorial and vertical meridian belt maps
  centered on the middle cells of the left and right $n \times n$ square faces.
* `Papers.arxiv_2006_16014.diagId_leftH_zero`, `Papers.arxiv_2006_16014.diagId_rightH_zero`,
  `Papers.arxiv_2006_16014.diagId_rightV_zero`, `Papers.arxiv_2006_16014.diagId_leftH_pos`,
  `Papers.arxiv_2006_16014.diagId_leftH_neg`, `Papers.arxiv_2006_16014.diagId_leftH_n`,
  `Papers.arxiv_2006_16014.diagId_leftH_r`: closed-form `diagId` evaluations at belt centers,
  along `leftH`, and at the open-diagonal intersection offsets `±n` and `±(m % n)`.
* `Papers.arxiv_2006_16014.diagLabelOfRay_int_mul_true`,
  `Papers.arxiv_2006_16014.diagLabelOfRay_nat_mul_false_r0`,
  `Papers.arxiv_2006_16014.diagLabelOfRay_nat_mul_false_rpos`,
  `Papers.arxiv_2006_16014.diagLabelOfRay_closedFirst`,
  `Papers.arxiv_2006_16014.diagLabelOfRay_closedSecond`: `diagLabelOfRay` evaluations on open
  corner-multiple rays and closed-cycle segments.

## Source correspondence

Formalizes the shared belt geometry underlying  and
 in Section 3 of `arXiv:2006.16014v1`
(`Ind_SqPrism_Pre_Sub.tex`, lines 187--214).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2006_16014

/-! ### Arithmetic Preliminaries -/

private lemma odd_center_eq {n : ℕ} (hno : Odd n) : 2 * ((n - 1) / 2) + 1 = n := by
  obtain ⟨t, ht⟩ := hno; omega

private lemma one_le_of_odd {n : ℕ} (hno : Odd n) : 1 ≤ n := by
  obtain ⟨t, ht⟩ := hno; omega

private lemma lt_four_mul_of_lt {n q j : ℕ} (hq : q < 4) (hj : j < n) : q * n + j < 4 * n := by
  have := Nat.mul_le_mul_right n (show q ≤ 3 by omega); omega

private lemma mul_lt_four_n {n q : ℕ} (hn : 1 ≤ n) (hq : q < 4) : q * n < 4 * n := by
  simpa using lt_four_mul_of_lt hq hn

private lemma nat_mul_add_mod4 {n : ℕ} (a : ℕ) {b : ℕ} (hb : b < n) :
    (a * n + b) % (4 * n) = (a % 4) * n + b := by
  have ha : a = a % 4 + 4 * (a / 4) := (Nat.mod_add_div a 4).symm
  have hexp : a * n + b = ((a % 4) * n + b) + (4 * n) * (a / 4) := by
    conv_lhs => rw [ha]
    rw [Nat.add_mul, Nat.mul_assoc 4 (a / 4) n, Nat.mul_comm (a / 4) n, ← Nat.mul_assoc]; omega
  rw [hexp, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (lt_four_mul_of_lt (Nat.mod_lt _ (by omega)) hb)]

private lemma int_mul_add_emod4 {n : ℕ} (a : ℤ) {b : ℕ} (hb : b < n) :
    ((a * (n : ℤ) + (b : ℤ)) % (4 * (n : ℤ))).toNat = (a % 4).toNat * n + b := by
  have ha0 : 0 ≤ a % 4 := Int.emod_nonneg a (by omega)
  set qa : ℕ := (a % 4).toNat
  have hqa_coe : (qa : ℤ) = a % 4 := Int.toNat_of_nonneg ha0
  have hqa_lt : qa < 4 := (Int.toNat_lt ha0).2 (Int.emod_lt_of_pos a (by omega))
  have ha : a = (qa : ℤ) + 4 * (a / 4) := by
    rw [hqa_coe]; exact (Int.emod_add_mul_ediv a 4).symm
  have hexp : a * (n : ℤ) + (b : ℤ) = ((qa * n + b : ℕ) : ℤ) + (4 * (n : ℤ)) * (a / 4) := by
    conv_lhs => rw [ha]
    rw [Int.add_mul, Int.mul_assoc 4 (a / 4) (n : ℤ), Int.mul_comm (a / 4) (n : ℤ),
      ← Int.mul_assoc]
    push_cast; omega
  rw [hexp, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast lt_four_mul_of_lt hqa_lt hb)]
  exact Int.toNat_natCast (qa * n + b)

private lemma int_mul_emod4 {n : ℕ} (hn : 1 ≤ n) (a : ℤ) :
    ((a * (n : ℤ)) % (4 * (n : ℤ))).toNat = (a % 4).toNat * n := by
  simpa using int_mul_add_emod4 (n := n) a (b := 0) hn

private lemma nat_mul_mod4 {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    (a * n) % (4 * n) = (a % 4) * n := by
  simpa using nat_mul_add_mod4 (n := n) a (b := 0) hn

private lemma decide_odd_eq_of_mod2 {a b : ℕ} (h : a % 2 = b % 2) :
    decide (Odd a) = decide (Odd b) := by
  simp only [Nat.odd_iff, h]

private lemma beq_odd_succ_eq_false {a : ℕ} {b : Bool} (hb : b = decide (Odd a)) :
    (decide (Odd (a + 1)) == b) = false := by
  rw [hb]; simp only [beq_eq_false_iff_ne, ne_eq, decide_eq_decide, Nat.odd_iff]; omega

private lemma beq_odd_succ_eq_true {a : ℕ} {b : Bool} (hb : b ≠ decide (Odd a)) :
    (decide (Odd (a + 1)) == b) = true := by
  have h1 : decide (Odd (a + 1)) = !decide (Odd a) := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [Nat.odd_iff, h] <;> omega
  rw [h1]; cases hb' : b <;> cases hd : decide (Odd a) <;> simp_all

/-! ### Equatorial and Meridian Belt Maps -/

/-- Horizontal equatorial belt map centered at the middle cell `((n - 1) / 2, (n - 1) / 2)` of
`PrismSquare.leftSq` for odd `n`, continuing for positive offsets onto the middle row of `rect 0`
(and into `rightSq` if `m` is exceeded) and for negative offsets onto the middle row of `rect 2`
(and into `rightSq` if `m` is exceeded). -/
def leftH {n m : ℕ} (hno : Odd n) (s : ℤ) : PrismSquare n m :=
  let c := (n - 1) / 2
  have hc : 2 * c + 1 = n := odd_center_eq hno
  if h1 : -(c : ℤ) ≤ s ∧ s ≤ c then
    .leftSq ⟨(c + s).toNat, by omega⟩ ⟨c, by omega⟩
  else if h2 : (c : ℤ) < s then
    let z := (s - c - 1).toNat
    if hz : z < m then .rect 0 ⟨c, by omega⟩ ⟨z, hz⟩
    else if hz2 : z - m < n then .rightSq ⟨n - 1 - (z - m), by omega⟩ ⟨c, by omega⟩
    else .leftSq ⟨c, by omega⟩ ⟨c, by omega⟩
  else
    let z := (-s - c - 1).toNat
    if hz : z < m then .rect 2 ⟨c, by omega⟩ ⟨z, hz⟩
    else if hz2 : z - m < n then .rightSq ⟨z - m, hz2⟩ ⟨c, by omega⟩
    else .leftSq ⟨c, by omega⟩ ⟨c, by omega⟩

/-- Horizontal equatorial belt map centered at the middle cell `((n - 1) / 2, (n - 1) / 2)` of
`PrismSquare.rightSq` for odd `n`, continuing for positive offsets onto the middle row of `rect 0`
and for negative offsets onto the middle row of `rect 2`. -/
def rightH {n m : ℕ} (hno : Odd n) (s : ℤ) : PrismSquare n m :=
  let c := (n - 1) / 2
  have hc : 2 * c + 1 = n := odd_center_eq hno
  if h1 : -(c : ℤ) ≤ s ∧ s ≤ c then
    .rightSq ⟨(c + s).toNat, by omega⟩ ⟨c, by omega⟩
  else if h2 : (c : ℤ) < s then
    if hz : (s - c).toNat ≤ m then
      .rect 0 ⟨c, by omega⟩ ⟨m - (s - c).toNat, by omega⟩
    else .rightSq ⟨c, by omega⟩ ⟨c, by omega⟩
  else
    if hz : (-s - c).toNat ≤ m then
      .rect 2 ⟨c, by omega⟩ ⟨m - (-s - c).toNat, by omega⟩
    else .rightSq ⟨c, by omega⟩ ⟨c, by omega⟩

/-- Vertical meridian belt map centered at the middle cell `((n - 1) / 2, (n - 1) / 2)` of
`PrismSquare.rightSq` for odd `n`, continuing for positive offsets onto the middle column of
`rect 1` and for negative offsets onto the middle column of `rect 3`. -/
def rightV {n m : ℕ} (hno : Odd n) (s : ℤ) : PrismSquare n m :=
  let c := (n - 1) / 2
  have hc : 2 * c + 1 = n := odd_center_eq hno
  if h1 : -(c : ℤ) ≤ s ∧ s ≤ c then
    .rightSq ⟨c, by omega⟩ ⟨(c + s).toNat, by omega⟩
  else if h2 : (c : ℤ) < s then
    if hz : (s - c).toNat ≤ m then
      .rect 1 ⟨c, by omega⟩ ⟨m - (s - c).toNat, by omega⟩
    else .rightSq ⟨c, by omega⟩ ⟨c, by omega⟩
  else
    if hz : (-s - c).toNat ≤ m then
      .rect 3 ⟨c, by omega⟩ ⟨m - (-s - c).toNat, by omega⟩
    else .rightSq ⟨c, by omega⟩ ⟨c, by omega⟩

/-- Nonnegative interior evaluation of `rightH`: for `s ≤ (n - 1) / 2`, `rightH hno s` lies on
`PrismSquare.rightSq` at `((n - 1) / 2 + s, (n - 1) / 2)`. -/
theorem rightH_of_le_pos {n m : ℕ} (hno : Odd n) {s : ℕ} (hs : s ≤ (n - 1) / 2)
    {hx : (n - 1) / 2 + s < n} {hy : (n - 1) / 2 < n} :
    rightH (m := m) hno (s : ℤ) = .rightSq ⟨(n - 1) / 2 + s, hx⟩ ⟨(n - 1) / 2, hy⟩ := by
  dsimp only [rightH]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]; rfl

/-- Nonpositive interior evaluation of `rightH`: for `s ≤ (n - 1) / 2`, `rightH hno (-s)` lies on
`PrismSquare.rightSq` at `((n - 1) / 2 - s, (n - 1) / 2)`. -/
theorem rightH_of_le_neg {n m : ℕ} (hno : Odd n) {s : ℕ} (hs : s ≤ (n - 1) / 2)
    {hx : (n - 1) / 2 - s < n} {hy : (n - 1) / 2 < n} :
    rightH (m := m) hno (-(s : ℤ)) = .rightSq ⟨(n - 1) / 2 - s, hx⟩ ⟨(n - 1) / 2, hy⟩ := by
  dsimp only [rightH]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  exact congrArg (PrismSquare.rightSq · _) (Fin.ext (by dsimp; omega))

/-- Positive exterior evaluation of `rightH`: for `(n - 1) / 2 < s` and `s - (n - 1) / 2 ≤ m`,
`rightH hno s` lies on `PrismSquare.rect 0` at `((n - 1) / 2, m - (s - (n - 1) / 2))`. -/
theorem rightH_of_gt_pos {n m : ℕ} (hno : Odd n) {s : ℕ} (hs1 : (n - 1) / 2 < s)
    (hs2 : s - (n - 1) / 2 ≤ m) {hu : (n - 1) / 2 < n} {hz : m - (s - (n - 1) / 2) < m} :
    rightH (m := m) hno (s : ℤ) = .rect 0 ⟨(n - 1) / 2, hu⟩ ⟨m - (s - (n - 1) / 2), hz⟩ := by
  dsimp only [rightH]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true (by omega)),
    dite_eq_left_of_eq_true (eq_true (by omega))]
  congr 1; apply Fin.ext; dsimp; omega

/-- Negative exterior evaluation of `rightH`: for `(n - 1) / 2 < s` and `s - (n - 1) / 2 ≤ m`,
`rightH hno (-s)` lies on `PrismSquare.rect 2` at `((n - 1) / 2, m - (s - (n - 1) / 2))`. -/
theorem rightH_of_gt_neg {n m : ℕ} (hno : Odd n) {s : ℕ} (hs1 : (n - 1) / 2 < s)
    (hs2 : s - (n - 1) / 2 ≤ m) {hu : (n - 1) / 2 < n} {hz : m - (s - (n - 1) / 2) < m} :
    rightH (m := m) hno (-(s : ℤ)) = .rect 2 ⟨(n - 1) / 2, hu⟩ ⟨m - (s - (n - 1) / 2), hz⟩ := by
  dsimp only [rightH]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true (by omega))]
  congr 1; apply Fin.ext; dsimp; omega

/-- Nonnegative interior evaluation of `rightV`: for `s ≤ (n - 1) / 2`, `rightV hno s` lies on
`PrismSquare.rightSq` at `((n - 1) / 2, (n - 1) / 2 + s)`. -/
theorem rightV_of_le_pos {n m : ℕ} (hno : Odd n) {s : ℕ} (hs : s ≤ (n - 1) / 2)
    {hx : (n - 1) / 2 < n} {hy : (n - 1) / 2 + s < n} :
    rightV (m := m) hno (s : ℤ) = .rightSq ⟨(n - 1) / 2, hx⟩ ⟨(n - 1) / 2 + s, hy⟩ := by
  dsimp only [rightV]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]; rfl

/-- Nonpositive interior evaluation of `rightV`: for `s ≤ (n - 1) / 2`, `rightV hno (-s)` lies on
`PrismSquare.rightSq` at `((n - 1) / 2, (n - 1) / 2 - s)`. -/
theorem rightV_of_le_neg {n m : ℕ} (hno : Odd n) {s : ℕ} (hs : s ≤ (n - 1) / 2)
    {hx : (n - 1) / 2 < n} {hy : (n - 1) / 2 - s < n} :
    rightV (m := m) hno (-(s : ℤ)) = .rightSq ⟨(n - 1) / 2, hx⟩ ⟨(n - 1) / 2 - s, hy⟩ := by
  dsimp only [rightV]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  exact congrArg (PrismSquare.rightSq _) (Fin.ext (by dsimp; omega))

/-- Positive exterior evaluation of `rightV`: for `(n - 1) / 2 < s` and `s - (n - 1) / 2 ≤ m`,
`rightV hno s` lies on `PrismSquare.rect 1` at `((n - 1) / 2, m - (s - (n - 1) / 2))`. -/
theorem rightV_of_gt_pos {n m : ℕ} (hno : Odd n) {s : ℕ} (hs1 : (n - 1) / 2 < s)
    (hs2 : s - (n - 1) / 2 ≤ m) {hu : (n - 1) / 2 < n} {hz : m - (s - (n - 1) / 2) < m} :
    rightV (m := m) hno (s : ℤ) = .rect 1 ⟨(n - 1) / 2, hu⟩ ⟨m - (s - (n - 1) / 2), hz⟩ := by
  dsimp only [rightV]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true (by omega)),
    dite_eq_left_of_eq_true (eq_true (by omega))]
  congr 1; apply Fin.ext; dsimp; omega

/-- Negative exterior evaluation of `rightV`: for `(n - 1) / 2 < s` and `s - (n - 1) / 2 ≤ m`,
`rightV hno (-s)` lies on `PrismSquare.rect 3` at `((n - 1) / 2, m - (s - (n - 1) / 2))`. -/
theorem rightV_of_gt_neg {n m : ℕ} (hno : Odd n) {s : ℕ} (hs1 : (n - 1) / 2 < s)
    (hs2 : s - (n - 1) / 2 ≤ m) {hu : (n - 1) / 2 < n} {hz : m - (s - (n - 1) / 2) < m} :
    rightV (m := m) hno (-(s : ℤ)) = .rect 3 ⟨(n - 1) / 2, hu⟩ ⟨m - (s - (n - 1) / 2), hz⟩ := by
  dsimp only [rightV]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true (by omega))]
  congr 1; apply Fin.ext; dsimp; omega

/-! ### `diagId` Evaluation at Belt Centers and Along `leftH` -/

/-- At offset `0`, `leftH hno 0` lies at the center of `leftSq`, where `diagId` evaluates to
`.openLeftPos` for `b = false` and `.openLeftNeg` for `b = true`. -/
theorem diagId_leftH_zero {n m : ℕ} (hno : Odd n) (b : Bool) :
    diagId (leftH (m := m) hno 0, b) = if b = false then .openLeftPos else .openLeftNeg := by
  have hc := odd_center_eq hno
  have hL : leftH (m := m) hno 0 =
      .leftSq ⟨(n - 1) / 2, by omega⟩ ⟨(n - 1) / 2, by omega⟩ := by
    dsimp only [leftH]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]; rfl
  rw [hL, diagId_leftSq]; dsimp only
  have hpar : decide (Odd ((n - 1) / 2 + (n - 1) / 2)) = false := by
    simp only [decide_eq_false_iff_not, Nat.odd_iff]; omega
  rw [hpar]
  cases b
  · simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; rfl

/-- At offset `0`, `rightH hno 0` lies at the center of `rightSq`, where `diagId` evaluates to
`.openRightPos` when `b = decide (Odd m)` and `.openRightNeg` otherwise. -/
theorem diagId_rightH_zero {n m : ℕ} (hno : Odd n) (b : Bool) :
    diagId (rightH (m := m) hno 0, b) =
      if b = decide (Odd m) then .openRightPos else .openRightNeg := by
  have hc := odd_center_eq hno
  have hR : rightH (m := m) hno 0 =
      .rightSq ⟨(n - 1) / 2, by omega⟩ ⟨(n - 1) / 2, by omega⟩ :=
    rightH_of_le_pos hno (s := 0) (by omega)
  rw [hR, diagId_rightSq]; dsimp only
  have hpar : decide (Odd ((n - 1) / 2 + (n - 1) / 2 + m)) = decide (Odd m) :=
    decide_odd_eq_of_mod2 (by omega)
  rw [hpar]
  by_cases hb : b = decide (Odd m)
  · subst hb; simp
  · rw [ite_eq_right_of_eq_false _ _
        (eq_false (by simp only [beq_iff_eq]; exact fun h ↦ hb h.symm)),
      ite_eq_right_of_eq_false _ _ (eq_false hb),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega))]

/-- At offset `0`, `rightV hno 0` coincides with `rightH hno 0` at the center of `rightSq`, giving
`.openRightPos` when `b = decide (Odd m)` and `.openRightNeg` otherwise. -/
theorem diagId_rightV_zero {n m : ℕ} (hno : Odd n) (b : Bool) :
    diagId (rightV (m := m) hno 0, b) =
      if b = decide (Odd m) then .openRightPos else .openRightNeg := by
  have hc := odd_center_eq hno
  have hR : rightV (m := m) hno 0 = rightH (m := m) hno 0 := by
    dsimp only [rightV, rightH]
    rw [dite_eq_left_of_eq_true (eq_true (by omega)),
      dite_eq_left_of_eq_true (eq_true (by omega))]
    rfl
  rw [hR, diagId_rightH_zero]

/-- Uniform ray pullback formula for `diagId (leftH hno s, b)` along positive belt offsets
`1 ≤ s ≤ 2 * n - 1` when `n` is odd (`1 ≤ n`) and `n ≤ m`. -/
theorem diagId_leftH_pos {n m : ℕ} (hno : Odd n) (hn : 1 ≤ n) (hnm : n ≤ m) {s : ℕ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * n - 1) (b : Bool) :
    diagId (leftH (m := m) hno (s : ℤ), b) =
      if b = decide (Odd s) then
        diagLabelOfRay hn ((((n : ℤ) - (s : ℤ)) % (4 * (n : ℤ))).toNat)
          ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega)))
          true
      else
        diagLabelOfRay hn (s % (4 * n)) (Nat.mod_lt _ (by omega)) false := by
  set c := (n - 1) / 2
  have hc : 2 * c + 1 = n := odd_center_eq hno
  by_cases hsc : s ≤ c
  · have hL : leftH (m := m) hno (s : ℤ) = .leftSq ⟨c + s, by omega⟩ ⟨c, by omega⟩ := by
      dsimp only [leftH]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]; rfl
    rw [hL, diagId_leftSq]; dsimp only
    rw [decide_odd_eq_of_mod2 (b := s) (by omega)]
    by_cases hb : b = decide (Odd s)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hb])),
        ite_eq_left_of_eq_true _ _ (eq_true hb),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        dite_eq_left_of_eq_true (eq_true (by omega))]
      apply diagLabelOfRay_congr _ rfl
      rw [show (n : ℤ) - (s : ℤ) = ((n - s : ℕ) : ℤ) by omega,
        Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]; omega
    · rw [ite_eq_right_of_eq_false _ _
          (eq_false (by simp only [beq_iff_eq]; exact fun h ↦ hb h.symm)),
        ite_eq_right_of_eq_false _ _ (eq_false hb),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega))]
      apply diagLabelOfRay_congr _ rfl
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  · set z := s - c - 1
    by_cases hzm : z < m
    · have hL : leftH (m := m) hno (s : ℤ) = .rect 0 ⟨c, by omega⟩ ⟨z, hzm⟩ := by
        dsimp only [leftH]
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
          dite_eq_left_of_eq_true (eq_true (by omega)),
          dite_eq_left_of_eq_true (eq_true (by dsimp [z] at hzm; omega))]
        congr 1; apply Fin.ext; dsimp [z]; omega
      rw [hL, diagId_rect]; dsimp only
      have h0 : (0 : Fin 4).1 = 0 := rfl; rw [h0]
      rw [decide_odd_eq_of_mod2 (b := s) (by dsimp [z]; omega)]
      by_cases hb : b = decide (Odd s)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hb])),
          ite_eq_left_of_eq_true _ _ (eq_true hb)]
        apply diagLabelOfRay_congr _ rfl; congr 2; dsimp [z]; omega
      · rw [ite_eq_right_of_eq_false _ _
            (eq_false (by simp only [beq_iff_eq]; exact fun h ↦ hb h.symm)),
          ite_eq_right_of_eq_false _ _ (eq_false hb)]
        apply diagLabelOfRay_congr _ rfl; congr 1; dsimp [z]; omega
    · have hsn : n < s := by dsimp [c, z] at hzm; omega
      have hz2 : z - m < n := by dsimp [c, z]; omega
      have hL : leftH (m := m) hno (s : ℤ) =
          .rightSq ⟨n - 1 - (z - m), by omega⟩ ⟨c, by omega⟩ := by
        dsimp only [leftH]
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
          dite_eq_left_of_eq_true (eq_true (by omega)),
          dite_eq_right_of_eq_false (eq_false (by dsimp [z] at hzm; omega)),
          dite_eq_left_of_eq_true (eq_true (by dsimp [z] at hz2; omega))]
        exact congrArg (PrismSquare.rightSq · _) (Fin.ext (by dsimp [c, z]; omega))
      rw [hL, diagId_rightSq]; dsimp only
      rw [decide_odd_eq_of_mod2 (b := s + 1) (by dsimp [z]; omega)]
      by_cases hb : b = decide (Odd s)
      · rw [beq_odd_succ_eq_false hb, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
          ite_eq_left_of_eq_true _ _ (eq_true hb),
          ite_eq_right_of_eq_false _ _ (eq_false (by dsimp [z]; omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by dsimp [z]; omega))]
        apply diagLabelOfRay_congr _ rfl; congr 2; dsimp [z]; omega
      · rw [beq_odd_succ_eq_true hb, ite_eq_left_of_eq_true _ _ (eq_true rfl),
          ite_eq_right_of_eq_false _ _ (eq_false hb),
          ite_eq_right_of_eq_false _ _ (eq_false (by dsimp [z]; omega)),
          ite_eq_left_of_eq_true _ _ (eq_true (by dsimp [z]; omega))]
        apply diagLabelOfRay_congr _ rfl; congr 1; dsimp [z]; omega

/-- Uniform ray pullback formula for `diagId (leftH hno (-a), b)` along negative belt offsets
`1 ≤ a ≤ 2 * n - 1` when `n` is odd (`1 ≤ n`) and `n ≤ m`. -/
theorem diagId_leftH_neg {n m : ℕ} (hno : Odd n) (hn : 1 ≤ n) (hnm : n ≤ m) {a : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * n - 1) (b : Bool) :
    diagId (leftH (m := m) hno (-(a : ℤ)), b) =
      if b = decide (Odd a) then
        diagLabelOfRay hn (((3 * (n : ℤ) - (a : ℤ)) % (4 * (n : ℤ))).toNat)
          ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega)))
          true
      else
        diagLabelOfRay hn ((2 * n + a) % (4 * n)) (Nat.mod_lt _ (by omega)) false := by
  set c := (n - 1) / 2
  have hc : 2 * c + 1 = n := odd_center_eq hno
  by_cases hac : a ≤ c
  · have hL : leftH (m := m) hno (-(a : ℤ)) = .leftSq ⟨c - a, by omega⟩ ⟨c, by omega⟩ := by
      dsimp only [leftH]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
      exact congrArg (PrismSquare.leftSq · _) (Fin.ext (by dsimp [c]; omega))
    rw [hL, diagId_leftSq]; dsimp only
    rw [decide_odd_eq_of_mod2 (b := a) (by omega)]
    by_cases hb : b = decide (Odd a)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hb])),
        ite_eq_left_of_eq_true _ _ (eq_true hb),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega))]
      rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 1) (by decide) (by omega))
            (show n + (c - (c - a)) = 1 * n + a by omega) rfl,
        diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) (by omega)]
      apply diagLabelOfRay_congr _ rfl
      rw [show 3 * (n : ℤ) - (a : ℤ) = ((2 * n + (n - a) : ℕ) : ℤ) by omega,
        Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    · rw [ite_eq_right_of_eq_false _ _
          (eq_false (by simp only [beq_iff_eq]; exact fun h ↦ hb h.symm)),
        ite_eq_right_of_eq_false _ _ (eq_false hb),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        dite_eq_left_of_eq_true (eq_true (by omega))]
      have hlt2 : 2 * n + a < 4 * n := by omega
      have h1 := diagLabelOfRay_congr (m := m) (hn₁ := hn) (hn₂ := hn)
        (hv₁ := Nat.mod_lt (2 * n + a) (by omega)) (hv₂ := hlt2)
        (dr₁ := false) (dr₂ := false) (Nat.mod_eq_of_lt hlt2) rfl
      have h2 := diagLabelOfRay_false_of_mod_ne_zero (m := m) hn (q := 2) (j := a)
        (by decide) ha1 (by omega)
      rw [h1, h2]
      apply diagLabelOfRay_congr _ rfl; omega
  · set z := a - c - 1
    by_cases hzm : z < m
    · have hL : leftH (m := m) hno (-(a : ℤ)) = .rect 2 ⟨c, by omega⟩ ⟨z, hzm⟩ := by
        dsimp only [leftH]
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
          dite_eq_right_of_eq_false (eq_false (by omega)),
          dite_eq_left_of_eq_true (eq_true (by dsimp [z] at hzm; omega))]
        congr 1; apply Fin.ext; dsimp [z]; omega
      rw [hL, diagId_rect]; dsimp only
      have h2 : (2 : Fin 4).1 = 2 := rfl; rw [h2]
      rw [decide_odd_eq_of_mod2 (b := a) (by dsimp [z]; omega)]
      by_cases hb : b = decide (Odd a)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hb])),
          ite_eq_left_of_eq_true _ _ (eq_true hb)]
        apply diagLabelOfRay_congr _ rfl; congr 2; dsimp [z]; omega
      · rw [ite_eq_right_of_eq_false _ _
            (eq_false (by simp only [beq_iff_eq]; exact fun h ↦ hb h.symm)),
          ite_eq_right_of_eq_false _ _ (eq_false hb)]
        apply diagLabelOfRay_congr _ rfl; congr 1; dsimp [z]; omega
    · have han : n < a := by dsimp [c, z] at hzm; omega
      have hz2 : z - m < n := by dsimp [c, z]; omega
      have hL : leftH (m := m) hno (-(a : ℤ)) = .rightSq ⟨z - m, hz2⟩ ⟨c, by omega⟩ := by
        dsimp only [leftH]
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
          dite_eq_right_of_eq_false (eq_false (by omega)),
          dite_eq_right_of_eq_false (eq_false (by dsimp [z] at hzm; omega)),
          dite_eq_left_of_eq_true (eq_true (by dsimp [z] at hz2; omega))]
        exact congrArg (PrismSquare.rightSq · _) (Fin.ext (by dsimp [c, z]; omega))
      rw [hL, diagId_rightSq]; dsimp only
      rw [decide_odd_eq_of_mod2 (b := a + 1) (by dsimp [z]; omega)]
      by_cases hb : b = decide (Odd a)
      · rw [beq_odd_succ_eq_false hb, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
          ite_eq_left_of_eq_true _ _ (eq_true hb),
          ite_eq_right_of_eq_false _ _ (eq_false (by dsimp [z]; omega)),
          ite_eq_left_of_eq_true _ _ (eq_true (by dsimp [z]; omega))]
        have h1 : (3 * n + (z - m) + c + 1 + m) % (4 * n) = 0 * n + (a - n) := by
          rw [show 3 * n + (z - m) + c + 1 + m = (a - n) + (4 * n) * 1 by dsimp [z]; omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.zero_mul, Nat.zero_add]
        rw [diagLabelOfRay_congr (hn₂ := hn)
              (hv₂ := lt_four_mul_of_lt (q := 0) (by decide) (by omega)) h1 rfl,
          diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) (by omega)]
        apply diagLabelOfRay_congr _ rfl
        rw [show 3 * (n : ℤ) - (a : ℤ) = ((n + (2 * n - a) : ℕ) : ℤ) by omega,
          Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]; omega
      · rw [beq_odd_succ_eq_true hb, ite_eq_left_of_eq_true _ _ (eq_true rfl),
          ite_eq_right_of_eq_false _ _ (eq_false hb),
          ite_eq_right_of_eq_false _ _ (eq_false (by dsimp [z]; omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by dsimp [z]; omega))]
        have h1 : ((((n + (c - (z - m)) : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat =
            2 * n - a := by
          rw [show ((n + (c - (z - m)) : ℕ) : ℤ) - (m : ℤ) = ((2 * n - a : ℕ) : ℤ) by
              dsimp [z]; omega,
            Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
        have h2 := diagLabelOfRay_congr (m := m) (hn₁ := hn) (hn₂ := hn)
          (hv₁ := Nat.mod_lt (2 * n + a) (by omega))
          (hv₂ := lt_four_mul_of_lt (q := 3) (by decide) (by omega))
          (dr₁ := false) (dr₂ := false)
          (show (2 * n + a) % (4 * n) = 3 * n + (a - n) by
            rw [Nat.mod_eq_of_lt (by omega)]; omega)
          rfl
        rw [h2, diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) (by omega)]
        apply diagLabelOfRay_congr _ rfl; rw [h1]; omega

/-! ### Open-Diagonal and Closed-Cycle Ray Evaluations -/

/-- Positive-direction `diagLabelOfRay` evaluation at an integer multiple of `n` modulo
`4 * n`. -/
theorem diagLabelOfRay_int_mul_true {n m : ℕ} (hn : 1 ≤ n) (a : ℤ)
    (v : ℕ) (hv : v < 4 * n) (h : v = ((a * (n : ℤ)) % (4 * (n : ℤ))).toNat)
    {ha : (a % 4).toNat < 4} :
    diagLabelOfRay (m := m) hn v hv true = .openBase ⟨(a % 4).toNat, ha⟩ := by
  have ha' : (a % 4).toNat < 4 :=
    (Int.toNat_lt (Int.emod_nonneg a (by omega))).2 (Int.emod_lt_of_pos a (by omega))
  have hv' : v = (a % 4).toNat * n := h.trans (int_mul_emod4 hn a)
  rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_lt_four_n hn ha') hv' rfl,
    diagLabelOfRay_mul_true hn ⟨(a % 4).toNat, ha'⟩]

/-- Negative-direction `diagLabelOfRay` evaluation at a natural multiple of `n` modulo `4 * n`
when `m % n = 0`. -/
theorem diagLabelOfRay_nat_mul_false_r0 {n m : ℕ} (hn : 1 ≤ n) (hr0 : m % n = 0)
    (a : ℕ) (v : ℕ) (hv : v < 4 * n) (h : v = (a * n) % (4 * n)) {ha : a % 4 < 4} :
    diagLabelOfRay (m := m) hn v hv false = .openAux ⟨a % 4, ha⟩ := by
  have hv' : v = (a % 4) * n := h.trans (nat_mul_mod4 hn a)
  rw [diagLabelOfRay_congr (hn₂ := hn)
      (hv₂ := mul_lt_four_n hn (Nat.mod_lt a (by omega))) hv' rfl,
    diagLabelOfRay_mul_false hn ⟨a % 4, Nat.mod_lt _ (by omega)⟩]
  simp [hr0]

/-- Negative-direction `diagLabelOfRay` evaluation at a natural multiple of `n` modulo `4 * n`
when `0 < m % n`. -/
theorem diagLabelOfRay_nat_mul_false_rpos {n m : ℕ} (hn : 1 ≤ n) (hr : 0 < m % n)
    (a : ℕ) (b : ℤ) (v : ℕ) (hv : v < 4 * n) (h : v = (a * n) % (4 * n))
    (hmod : (((a % 4 : ℕ) : ℤ) - 2 * ((m / n : ℕ) : ℤ) - 2) % 4 = b % 4)
    {hb : (b % 4).toNat < 4} :
    diagLabelOfRay (m := m) hn v hv false = .openBase ⟨(b % 4).toNat, hb⟩ := by
  have hv' : v = (a % 4) * n := h.trans (nat_mul_mod4 hn a)
  rw [diagLabelOfRay_congr (hn₂ := hn)
      (hv₂ := mul_lt_four_n hn (Nat.mod_lt a (by omega))) hv' rfl,
    diagLabelOfRay_mul_false hn ⟨a % 4, Nat.mod_lt _ (by omega)⟩]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  apply congrArg DiagLabel.openBase; apply Fin.ext; dsimp only; rw [hmod]

/-- Closed-form `diagId` evaluation on `leftH` at the open-diagonal intersection offsets `±n`
when `m % n = 0`. -/
theorem diagId_leftH_n {n m : ℕ} (hno : Odd n) (hnm : n ≤ m) (hr0 : m % n = 0) (b : Bool) :
    diagId (leftH (m := m) hno (n : ℤ), b) = (if b then .openBase 0 else .openAux 1) ∧
    diagId (leftH (m := m) hno (-(n : ℤ)), b) = (if b then .openBase 2 else .openAux 3) := by
  have hn : 1 ≤ n := one_le_of_odd hno
  have hodd : decide (Odd n) = true := decide_eq_true hno
  refine ⟨?_, ?_⟩
  · rw [diagId_leftH_pos hno hn hnm hn (by omega) b, hodd]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (diagLabelOfRay_nat_mul_false_r0 hn hr0 1 _ _ (by rw [Nat.one_mul])
        (ha := by decide)).trans rfl
    · simp only [↓reduceIte]
      exact (diagLabelOfRay_int_mul_true hn 0 _ _ (by simp) (ha := by decide)).trans rfl
  · rw [diagId_leftH_neg hno hn hnm hn (by omega) b, hodd]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (diagLabelOfRay_nat_mul_false_r0 hn hr0 3 _ _
        (by congr 1; omega) (ha := by decide)).trans rfl
    · simp only [↓reduceIte]
      exact (diagLabelOfRay_int_mul_true hn 2 _ _
        (by congr 2; omega) (ha := by decide)).trans rfl

/-- Closed-form `diagId` evaluation on `leftH` at the open-diagonal intersection offsets
`±(m % n)` when `0 < m % n`. -/
theorem diagId_leftH_r {n m : ℕ} (hno : Odd n) (hnm : n ≤ m) (hr : 0 < m % n) (b : Bool) :
    diagId (leftH (m := m) hno ((m % n : ℕ) : ℤ), b) =
      (if b = decide (Odd (m % n)) then .openAux 0 else .openAux 1) ∧
    diagId (leftH (m := m) hno (-((m % n : ℕ) : ℤ)), b) =
      (if b = decide (Odd (m % n)) then .openAux 2 else .openAux 3) := by
  have hn : 1 ≤ n := one_le_of_odd hno; set r := m % n
  have hrlt : r < n := Nat.mod_lt m hn
  refine ⟨?_, ?_⟩
  · rw [diagId_leftH_pos hno hn hnm hr (by omega) b]
    split_ifs
    · rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 0) (by decide) (by omega))
            (show (((n : ℤ) - (r : ℤ)) % (4 * (n : ℤ))).toNat = 0 * n + (n - r) by
              rw [show (n : ℤ) - (r : ℤ) = ((n - r : ℕ) : ℤ) by omega,
                Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, Nat.zero_mul,
                Nat.zero_add]) rfl,
        diagLabelOfRay_true_of_mod_ne_zero hn (by decide) (by omega) (by omega)]
      dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨hr, rfl⟩)]; rfl
    · rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 0) (by decide) hrlt)
            (show r % (4 * n) = 0 * n + r by
              rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mul, Nat.zero_add]) rfl,
        diagLabelOfRay_false_of_mod_ne_zero hn (by decide) hr hrlt,
        diagLabelOfRay_true_of_mod_ne_zero hn (by decide) (by omega) (by omega)]
      dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨hr, rfl⟩)]; rfl
  · rw [diagId_leftH_neg hno hn hnm hr (by omega) b]
    split_ifs
    · rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 2) (by decide) (by omega))
            (show (((3 * (n : ℤ) - (r : ℤ)) % (4 * (n : ℤ))).toNat) = 2 * n + (n - r) by
              rw [show 3 * (n : ℤ) - (r : ℤ) = ((2 * n + (n - r) : ℕ) : ℤ) by omega,
                Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]) rfl,
        diagLabelOfRay_true_of_mod_ne_zero hn (by decide) (by omega) (by omega)]
      dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨hr, rfl⟩)]; rfl
    · rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 2) (by decide) hrlt)
            (show (2 * n + r) % (4 * n) = 2 * n + r by rw [Nat.mod_eq_of_lt (by omega)]) rfl,
        diagLabelOfRay_false_of_mod_ne_zero hn (by decide) hr hrlt,
        diagLabelOfRay_true_of_mod_ne_zero hn (by decide) (by omega) (by omega)]
      dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨hr, rfl⟩)]; rfl

/-- Positive-direction `diagLabelOfRay` evaluation on the first closed-cycle segment
(`1 ≤ j` and `j + m % n < n`). -/
theorem diagLabelOfRay_closedFirst {n m q j : ℕ} (hn : 1 ≤ n)
    (hq : q < 4) (hj1 : 1 ≤ j) (hjr : j + m % n < n) {hv : q * n + j < 4 * n} :
    diagLabelOfRay (m := m) hn (q * n + j) hv true =
      .closedFirst ⟨if Odd (m / n) then q else q % 2, by split_ifs <;> omega⟩
        ⟨j - 1, by omega⟩ := by
  rw [diagLabelOfRay_true_of_mod_ne_zero hn hq hj1 (by omega)]; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_left_of_eq_true (eq_true hjr)]

/-- Positive-direction `diagLabelOfRay` evaluation on the second closed-cycle segment
(`n - m % n < j < n`). -/
theorem diagLabelOfRay_closedSecond {n m q j : ℕ} (hn : 1 ≤ n)
    (hq : q < 4) (hj1 : n - m % n < j) (hj2 : j < n) {hv : q * n + j < 4 * n} :
    diagLabelOfRay (m := m) hn (q * n + j) hv true =
      .closedSecond ⟨if Odd (m / n) then q % 2 else q, by split_ifs <;> omega⟩
        ⟨j - (n - m % n + 1), by have := Nat.mod_lt m hn; omega⟩ := by
  have hrlt : m % n < n := Nat.mod_lt m hn
  rw [diagLabelOfRay_true_of_mod_ne_zero hn hq (by omega) hj2]; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]

end Papers.arxiv_2006_16014
