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
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2006_16014.Defs
public import Papers.arxiv_2006_16014.DiagLabels
public import Papers.arxiv_2006_16014.Diagonals

/-!
# Even-Dimension Independent Bishop Placement Constructions

This module formalizes the two independent bishop placement constructions on the surface of an
$n \times n \times m$ square prism when $1 \le n \le m$ and both $n$ and $m$ are even, under
standard Lean axioms: `placementEvenNOddK` of size $2 n - (m \bmod n)$ when $m / n$ is odd, and
`placementEvenNEvenK` of size $n + (m \bmod n)$ when $m / n$ is even. Both place bishops along
middle row $y = n / 2$ of `leftSq`, extending onto `rect 0` and `rect 2`. We prove exact
cardinalities, `diagId` injectivity on both parities, and independence in
`squarePrismBishopGraph`.

## Main declarations

* `Papers.arxiv_2006_16014.evenRowRight`, `Papers.arxiv_2006_16014.evenRowLeft`: right-going
  and left-going cell parametrizations from the center of row $y = n / 2$ on `leftSq`.
* `Papers.arxiv_2006_16014.placementEvenNOddK`,
  `Papers.arxiv_2006_16014.card_placementEvenNOddK`,
  `Papers.arxiv_2006_16014.injOn_diagId_placementEvenNOddK`,
  `Papers.arxiv_2006_16014.isIndepSet_placementEvenNOddK`: odd-quotient placement of size
  $2 n - (m \bmod n)$, diagonal-label injectivity, and bishop independence.
* `Papers.arxiv_2006_16014.placementEvenNEvenK`,
  `Papers.arxiv_2006_16014.card_placementEvenNEvenK`,
  `Papers.arxiv_2006_16014.injOn_diagId_placementEvenNEvenK`,
  `Papers.arxiv_2006_16014.isIndepSet_placementEvenNEvenK`: even-quotient placement of size
  $n + (m \bmod n)$, diagonal-label injectivity, and bishop independence.

## Source correspondence

Formalizes Section 3 of `arXiv:2006.16014v1` (`Ind_SqPrism_Pre_Sub.tex`, lines 129--155):
*  (lines 129--140): `placementEvenNOddK`,
  `card_placementEvenNOddK`, `injOn_diagId_placementEvenNOddK`,
  `isIndepSet_placementEvenNOddK`, `isIndepSet_placementEvenNOddK_six_eight`.
*  (lines 143--154): `placementEvenNEvenK`,
  `card_placementEvenNEvenK`, `injOn_diagId_placementEvenNEvenK`,
  `isIndepSet_placementEvenNEvenK`, `isIndepSet_placementEvenNEvenK_six_fourteen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2006_16014

/-! ### Middle-Row Cell Parametrizations on `leftSq`, `rect 0`, and `rect 2` -/

private lemma even_half_bounds {n : ℕ} (hn : 1 ≤ n) (hne : Even n) :
    2 ≤ n ∧ 1 ≤ n / 2 ∧ 2 * (n / 2) = n ∧ n / 2 < n ∧ n / 2 - 1 < n := by
  have ⟨a, ha⟩ := hne; omega

private lemma even_mod_of_even_even {n m : ℕ} (hne : Even n) (hme : Even m) : Even (m % n) := by
  have hdiv : n * (m / n) + m % n = m := Nat.div_add_mod m n
  have ⟨c, hc⟩ : Even (n * (m / n)) := hne.mul_right (m / n)
  have ⟨d, hd⟩ := hme; exact ⟨d - c, by omega⟩

/-- The `t`-th unit square (`0 ≤ t < n`) to the right of center along middle row `y = n / 2` of
`PrismSquare.leftSq`, continuing onto `PrismSquare.rect 0` when `n / 2 ≤ t`. -/
def evenRowRight {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n) (t : Fin n) :
    PrismSquare n m :=
  if ht : t.1 < n / 2 then
    .leftSq ⟨n / 2 + t.1, by have ⟨a, ha⟩ := hne; omega⟩ ⟨n / 2, Nat.div_lt_self hn (by decide)⟩
  else
    .rect 0 ⟨n / 2, Nat.div_lt_self hn (by decide)⟩ ⟨t.1 - n / 2, by have := t.isLt; omega⟩

/-- Unfolding characterization of `evenRowRight` by comparison with `n / 2`. -/
theorem evenRowRight_def {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n) (t : Fin n) :
    evenRowRight hn hnm hne t =
      if ht : t.1 < n / 2 then
        .leftSq ⟨n / 2 + t.1, by have ⟨a, ha⟩ := hne; omega⟩
          ⟨n / 2, Nat.div_lt_self hn (by decide)⟩
      else
        .rect 0 ⟨n / 2, Nat.div_lt_self hn (by decide)⟩
          ⟨t.1 - n / 2, by have := t.isLt; omega⟩ := by rfl

@[simp, grind =]
lemma evenRowRight_of_lt {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (t : Fin n) (ht : t.1 < n / 2) :
    evenRowRight hn hnm hne t =
      .leftSq ⟨n / 2 + t.1, by have ⟨a, ha⟩ := hne; omega⟩
        ⟨n / 2, Nat.div_lt_self hn (by decide)⟩ := by
  rw [evenRowRight_def, dite_eq_left_of_eq_true (eq_true ht)]

@[simp, grind =]
lemma evenRowRight_of_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (t : Fin n) (ht : n / 2 ≤ t.1) :
    evenRowRight hn hnm hne t =
      .rect 0 ⟨n / 2, Nat.div_lt_self hn (by decide)⟩
        ⟨t.1 - n / 2, by have := t.isLt; omega⟩ := by
  rw [evenRowRight_def, dite_eq_right_of_eq_false (eq_false (by omega))]

/-- The `t`-th unit square (`0 ≤ t < n`) to the left of center along middle row `y = n / 2` of
`PrismSquare.leftSq`, continuing onto `PrismSquare.rect 2` at offset `n / 2 - 1` when
`n / 2 ≤ t`. -/
def evenRowLeft {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n) (t : Fin n) :
    PrismSquare n m :=
  if ht : t.1 < n / 2 then
    .leftSq ⟨n / 2 - 1 - t.1, by have ⟨a, ha⟩ := hne; omega⟩
      ⟨n / 2, Nat.div_lt_self hn (by decide)⟩
  else
    .rect 2 ⟨n / 2 - 1, by have ⟨a, ha⟩ := hne; omega⟩ ⟨t.1 - n / 2, by have := t.isLt; omega⟩

/-- Unfolding characterization of `evenRowLeft` by comparison with `n / 2`. -/
theorem evenRowLeft_def {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n) (t : Fin n) :
    evenRowLeft hn hnm hne t =
      if ht : t.1 < n / 2 then
        .leftSq ⟨n / 2 - 1 - t.1, by have ⟨a, ha⟩ := hne; omega⟩
          ⟨n / 2, Nat.div_lt_self hn (by decide)⟩
      else
        .rect 2 ⟨n / 2 - 1, by have ⟨a, ha⟩ := hne; omega⟩
          ⟨t.1 - n / 2, by have := t.isLt; omega⟩ := by rfl

@[simp, grind =]
lemma evenRowLeft_of_lt {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (t : Fin n) (ht : t.1 < n / 2) :
    evenRowLeft hn hnm hne t =
      .leftSq ⟨n / 2 - 1 - t.1, by have ⟨a, ha⟩ := hne; omega⟩
        ⟨n / 2, Nat.div_lt_self hn (by decide)⟩ := by
  rw [evenRowLeft_def, dite_eq_left_of_eq_true (eq_true ht)]

@[simp, grind =]
lemma evenRowLeft_of_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (t : Fin n) (ht : n / 2 ≤ t.1) :
    evenRowLeft hn hnm hne t =
      .rect 2 ⟨n / 2 - 1, by have ⟨a, ha⟩ := hne; omega⟩
        ⟨t.1 - n / 2, by have := t.isLt; omega⟩ := by
  rw [evenRowLeft_def, dite_eq_right_of_eq_false (eq_false (by omega))]

/-- `evenRowRight` is injective on `Fin n`. -/
theorem evenRowRight_injective {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n) :
    Function.Injective (evenRowRight hn hnm hne) := by
  intro t₁ t₂ h; rw [evenRowRight_def, evenRowRight_def] at h; split_ifs at h
  · have := congrArg Fin.val (PrismSquare.leftSq.inj h).1; dsimp at this; exact Fin.ext (by omega)
  · have := congrArg Fin.val (PrismSquare.rect.inj h).2.2; dsimp at this; exact Fin.ext (by omega)

/-- `evenRowLeft` is injective on `Fin n`. -/
theorem evenRowLeft_injective {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n) :
    Function.Injective (evenRowLeft hn hnm hne) := by
  intro t₁ t₂ h; rw [evenRowLeft_def, evenRowLeft_def] at h; split_ifs at h
  · have := congrArg Fin.val (PrismSquare.leftSq.inj h).1; dsimp at this; exact Fin.ext (by omega)
  · have := congrArg Fin.val (PrismSquare.rect.inj h).2.2; dsimp at this; exact Fin.ext (by omega)

/-- Every right-going row square `evenRowRight` is distinct from every left-going row square
`evenRowLeft`. -/
theorem evenRowRight_ne_evenRowLeft {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (t₁ t₂ : Fin n) : evenRowRight hn hnm hne t₁ ≠ evenRowLeft hn hnm hne t₂ := by
  have hb := even_half_bounds hn hne; intro h; rw [evenRowRight_def, evenRowLeft_def] at h
  split_ifs at h
  · have hx := congrArg Fin.val (PrismSquare.leftSq.inj h).1; dsimp only at hx; omega
  · exact nomatch (PrismSquare.rect.inj h).1

/-! ### Canonical Diagonal Label Evaluation along `evenRowRight` and `evenRowLeft` -/

private lemma beq_eq_false_of_ne {a b : Bool} (h : b ≠ a) : (a == b) = false := by
  cases a <;> cases b <;> simp_all

private lemma mul_add_lt_four_n {n q j : ℕ} (hq : q < 4) (hj : j < n) : q * n + j < 4 * n := by
  have := Nat.mul_le_mul_right n (show q ≤ 3 by omega); omega

private lemma openBase_one_false_odd (k : ℕ) :
    (((1 : ℤ) - 2 * (k : ℤ) - 2) % 4).toNat % 2 = 1 := by
  set z : ℤ := (1 : ℤ) - 2 * (k : ℤ) - 2
  have hcoe : (((z % 4).toNat : ℕ) : ℤ) = z % 4 :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
  omega

private lemma diagLabelOfRay_sub_true {n m q t : ℕ} (hn : 1 ≤ n) (hq : q < 4)
    (ht₁ : 1 ≤ t) (ht₂ : t < n) :
    diagLabelOfRay (m := m) hn (q * n + (n - t)) (mul_add_lt_four_n hq (by omega)) true =
      if htr : t = m % n then .openAux ⟨q, hq⟩
      else if hgt : m % n < t then
        .closedFirst ⟨if Odd (m / n) then q else q % 2, by split_ifs <;> omega⟩
          ⟨n - 1 - t, by omega⟩
      else
        .closedSecond ⟨if Odd (m / n) then q % 2 else q, by split_ifs <;> omega⟩
          ⟨m % n - 1 - t, by omega⟩ := by
  have hr : m % n < n := Nat.mod_lt m hn
  rw [diagLabelOfRay_true_of_mod_ne_zero hn hq (by omega) (by omega)]; dsimp only
  by_cases htr : t = m % n
  · rw [dite_eq_left_of_eq_true (eq_true htr),
      dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩)]
  · rw [dite_eq_right_of_eq_false (eq_false htr), dite_eq_right_of_eq_false (eq_false (by omega))]
    by_cases hgt : m % n < t
    · rw [dite_eq_left_of_eq_true (eq_true hgt), dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1; apply Fin.ext; dsimp; omega
    · rw [dite_eq_right_of_eq_false (eq_false hgt),
        dite_eq_right_of_eq_false (eq_false (by omega))]
      congr 1; apply Fin.ext; dsimp; omega

private lemma diagLabelOfRay_sub_one_true {n m q t : ℕ} (hn : 1 ≤ n) (hq : q < 4)
    (ht : t < n - 1) :
    diagLabelOfRay (m := m) hn (q * n + (n - 1 - t)) (mul_add_lt_four_n hq (by omega)) true =
      if htr : t + 1 = m % n then .openAux ⟨q, hq⟩
      else if hge : m % n ≤ t then
        .closedFirst ⟨if Odd (m / n) then q else q % 2, by split_ifs <;> omega⟩
          ⟨n - 2 - t, by omega⟩
      else
        .closedSecond ⟨if Odd (m / n) then q % 2 else q, by split_ifs <;> omega⟩
          ⟨m % n - 2 - t, by omega⟩ := by
  have hr : m % n < n := Nat.mod_lt m hn
  rw [diagLabelOfRay_true_of_mod_ne_zero hn hq (by omega) (by omega)]; dsimp only
  by_cases htr : t + 1 = m % n
  · rw [dite_eq_left_of_eq_true (eq_true htr),
      dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩)]
  · rw [dite_eq_right_of_eq_false (eq_false htr), dite_eq_right_of_eq_false (eq_false (by omega))]
    by_cases hge : m % n ≤ t
    · rw [dite_eq_left_of_eq_true (eq_true hge), dite_eq_left_of_eq_true (eq_true (by omega))]
      congr 1; apply Fin.ext; dsimp; omega
    · rw [dite_eq_right_of_eq_false (eq_false hge),
        dite_eq_right_of_eq_false (eq_false (by omega))]
      congr 1; apply Fin.ext; dsimp; omega

private lemma diagId_evenRowRight_ray {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (t : Fin n) (b : Bool) :
    diagId (evenRowRight hn hnm hne t, b) =
      if b = decide (Odd t.1) then
        if ht0 : t.1 = 0 then .openLeftPos
        else diagLabelOfRay hn (0 * n + (n - t.1))
          (mul_add_lt_four_n (by decide) (by have := t.isLt; omega)) true
      else if t.1 = n - 1 then
        diagLabelOfRay hn ((1 : Fin 4).1 * n) (Nat.mul_lt_mul_of_pos_right (by decide) hn) false
      else
        diagLabelOfRay hn (1 * n + (n - 1 - t.1))
          (mul_add_lt_four_n (by decide) (by omega)) true := by
  have hb_half := even_half_bounds hn hne; have hlt_n := t.isLt
  have h0n : 0 * n = 0 := Nat.zero_mul n
  by_cases ht : t.1 < n / 2
  · rw [evenRowRight_of_lt hn hnm hne t ht, diagId_leftSq]; dsimp only
    rw [show decide (Odd (n / 2 + t.1 + n / 2)) = decide (Odd t.1) by
      simp only [decide_eq_decide, Nat.odd_iff]; omega]
    by_cases hcond : b = decide (Odd t.1)
    · subst hcond; simp only [beq_self_eq_true, ↓reduceIte]
      by_cases ht0 : t.1 = 0
      · simp [ht0]
      · rw [dite_eq_right_of_eq_false (eq_false ht0),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          dite_eq_left_of_eq_true (eq_true (by omega))]
        exact diagLabelOfRay_congr (by omega) rfl
    · rw [beq_eq_false_of_ne hcond, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
        ite_eq_right_of_eq_false _ _ (eq_false hcond),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        diagLabelOfRay_congr (hn₂ := hn)
          (hv₂ := mul_add_lt_four_n (q := 0) (by decide) (by omega))
          (show n / 2 + t.1 + n / 2 + 1 - n = 0 * n + (t.1 + 1) by omega) rfl,
        diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) (by omega)]
      exact diagLabelOfRay_congr (by omega) rfl
  · rw [evenRowRight_of_le hn hnm hne t (by omega), diagId_rect]; dsimp only
    have h0 : (0 : Fin 4).1 = 0 := rfl; rw [h0]
    rw [show decide (Odd (n + (0 * n + n / 2) + (t.1 - n / 2))) = decide (Odd t.1) by
      simp only [decide_eq_decide, Nat.odd_iff]; omega]
    by_cases hcond : b = decide (Odd t.1)
    · subst hcond; simp only [beq_self_eq_true, ↓reduceIte]
      rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      apply diagLabelOfRay_congr _ rfl
      rw [show ((0 * n + n / 2 : ℕ) : ℤ) - ((t.1 - n / 2 : ℕ) : ℤ) = ((n - t.1 : ℕ) : ℤ) by omega,
        Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, h0n, Nat.zero_add]
    · rw [beq_eq_false_of_ne hcond, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
        ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      have hmod : (0 * n + n / 2 + 1 + (t.1 - n / 2)) % (4 * n) = t.1 + 1 := by
        rw [show 0 * n + n / 2 + 1 + (t.1 - n / 2) = t.1 + 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
      by_cases htn : t.1 = n - 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true htn)]
        exact diagLabelOfRay_congr (by rw [hmod]; dsimp; omega) rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false htn),
          diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := mul_add_lt_four_n (q := 0) (by decide) (by omega))
            (show (0 * n + n / 2 + 1 + (t.1 - n / 2)) % (4 * n) = 0 * n + (t.1 + 1) by
              rw [hmod, h0n, Nat.zero_add]) rfl,
          diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) (by omega)]
        exact diagLabelOfRay_congr (by omega) rfl

private lemma diagId_evenRowLeft_ray {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (t : Fin n) (b : Bool) :
    diagId (evenRowLeft hn hnm hne t, b) =
      if b = decide (Even t.1) then
        if t.1 = n - 1 then .openBase 2
        else diagLabelOfRay hn (2 * n + (n - 1 - t.1))
          (mul_add_lt_four_n (by decide) (by omega)) true
      else if ht0 : t.1 = 0 then .openLeftNeg
      else diagLabelOfRay hn (3 * n + (n - t.1))
        (mul_add_lt_four_n (by decide) (by have := t.isLt; omega)) true := by
  have hb_half := even_half_bounds hn hne; have hlt_n := t.isLt
  by_cases ht : t.1 < n / 2
  · rw [evenRowLeft_of_lt hn hnm hne t ht, diagId_leftSq]; dsimp only
    rw [show decide (Odd (n / 2 - 1 - t.1 + n / 2)) = decide (Even t.1) by
      simp only [Nat.odd_iff, Nat.even_iff]
      rcases Nat.mod_two_eq_zero_or_one t.1 with h | h <;> simp [h] <;> omega]
    by_cases hcond : b = decide (Even t.1)
    · subst hcond; simp only [beq_self_eq_true, ↓reduceIte]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega)),
        diagLabelOfRay_congr (hn₂ := hn)
          (hv₂ := mul_add_lt_four_n (q := 1) (by decide) (by omega))
          (show n + (n / 2 - (n / 2 - 1 - t.1)) = 1 * n + (t.1 + 1) by omega) rfl,
        diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) (by omega)]
      exact diagLabelOfRay_congr (by omega) rfl
    · rw [beq_eq_false_of_ne hcond, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
        ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      by_cases ht0 : t.1 = 0
      · rw [dite_eq_left_of_eq_true (eq_true ht0),
          ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      · rw [dite_eq_right_of_eq_false (eq_false ht0),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          dite_eq_left_of_eq_true (eq_true (by omega))]
        exact diagLabelOfRay_congr (by omega) rfl
  · rw [evenRowLeft_of_le hn hnm hne t (by omega), diagId_rect]; dsimp only
    have h2 : (2 : Fin 4).1 = 2 := rfl; rw [h2]
    rw [show decide (Odd (n + (2 * n + (n / 2 - 1)) + (t.1 - n / 2))) = decide (Even t.1) by
      simp only [Nat.odd_iff, Nat.even_iff]
      rcases Nat.mod_two_eq_zero_or_one t.1 with h | h <;> simp [h] <;> omega]
    by_cases hcond : b = decide (Even t.1)
    · subst hcond; simp only [beq_self_eq_true, ↓reduceIte]
      have hval : ((((2 * n + (n / 2 - 1) : ℕ) : ℤ) - ((t.1 - n / 2 : ℕ) : ℤ)) %
          (4 * (n : ℤ))).toNat = 2 * n + (n - 1 - t.1) := by
        rw [show ((2 * n + (n / 2 - 1) : ℕ) : ℤ) - ((t.1 - n / 2 : ℕ) : ℤ) =
            ((2 * n + (n - 1 - t.1) : ℕ) : ℤ) by omega,
          Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      by_cases htn : t.1 = n - 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true htn),
          diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := Nat.mul_lt_mul_of_pos_right (show (2 : Fin 4).1 < 4 by decide) hn)
            (by rw [hval]; dsimp; omega) rfl]
        exact diagLabelOfRay_mul_true hn 2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false htn)]; exact diagLabelOfRay_congr hval rfl
    · rw [beq_eq_false_of_ne hcond, ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
        ite_eq_right_of_eq_false _ _ (eq_false hcond),
        dite_eq_right_of_eq_false (eq_false (by omega)),
        diagLabelOfRay_congr (hn₂ := hn)
          (hv₂ := mul_add_lt_four_n (q := 2) (by decide) t.isLt)
          (show (2 * n + (n / 2 - 1) + 1 + (t.1 - n / 2)) % (4 * n) = 2 * n + t.1 by
            rw [show 2 * n + (n / 2 - 1) + 1 + (t.1 - n / 2) = 2 * n + t.1 by omega,
              Nat.mod_eq_of_lt (by omega)]) rfl]
      exact diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) t.isLt

/-! ### Even-Even Parity Specialization and Left-Inverse Step Recovery -/

private def rowStepOfLabel (n m : ℕ) : DiagLabel n m → Bool × ℕ
  | .openLeftPos => (true, 0)
  | .openLeftNeg | .openRightPos | .openRightNeg => (false, 0)
  | .openBase q => (decide (q.1 % 2 = 1), n - 1)
  | .openAux q =>
    if q.1 = 0 then (true, m % n)
    else if q.1 = 1 then (true, if m % n = 0 then n - 1 else m % n - 1)
    else if q.1 = 2 then (false, m % n - 1)
    else (false, m % n)
  | .closedFirst i j =>
    (decide (i.1 < 2), if i.1 = 0 ∨ i.1 = 3 then n - 1 - j.1 else n - 2 - j.1)
  | .closedSecond i j =>
    (decide (i.1 < 2), if i.1 = 0 ∨ i.1 = 3 then m % n - 1 - j.1 else m % n - 2 - j.1)

private lemma rowStepOfLabel_evenRowRight_true {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hme : Even m) (t : Fin n) :
    (diagId (evenRowRight hn hnm hne t, true)).isClosedLabel = true ∧
      rowStepOfLabel n m (diagId (evenRowRight hn hnm hne t, true)) = (true, t.1) := by
  have ⟨c, hc⟩ := even_mod_of_even_even hne hme; have ⟨a, ha⟩ := hne; have hlt_n := t.isLt
  rw [diagId_evenRowRight_ray hn hnm hne t true]
  by_cases hodd : Odd t.1
  · have ⟨d, hd⟩ := hodd
    rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hodd).symm),
      dite_eq_right_of_eq_false (eq_false (by omega)),
      diagLabelOfRay_sub_true hn (by decide) (by omega) hlt_n,
      dite_eq_right_of_eq_false (eq_false (by omega))]
    split_ifs <;> exact ⟨rfl, Prod.ext rfl (by dsimp [rowStepOfLabel]; omega)⟩
  · have ⟨d, hd⟩ := Nat.not_odd_iff_even.mp hodd
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [decide_eq_false hodd]; decide)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      diagLabelOfRay_sub_one_true hn (by decide) (by omega),
      dite_eq_right_of_eq_false (eq_false (by omega))]
    split_ifs <;> exact ⟨rfl, Prod.ext rfl (by dsimp [rowStepOfLabel]; omega)⟩

private lemma rowStepOfLabel_evenRowRight {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hme : Even m) (t : Fin n) (b : Bool) :
    rowStepOfLabel n m (diagId (evenRowRight hn hnm hne t, b)) = (true, t.1) := by
  have hlt_n := t.isLt
  cases b with
  | true => exact (rowStepOfLabel_evenRowRight_true hn hnm hne hme t).2
  | false =>
    rw [diagId_evenRowRight_ray hn hnm hne t false]
    by_cases hcond : (false = decide (Odd t.1))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      by_cases ht0 : t.1 = 0
      · simp [ht0, rowStepOfLabel]
      · rw [dite_eq_right_of_eq_false (eq_false ht0),
          diagLabelOfRay_sub_true hn (by decide) (by omega) hlt_n]
        by_cases htr : t.1 = m % n
        · simp [htr, rowStepOfLabel]
        · rw [dite_eq_right_of_eq_false (eq_false htr)]
          split_ifs <;> exact Prod.ext rfl (by dsimp [rowStepOfLabel]; omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      by_cases htn : t.1 = n - 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true htn), diagLabelOfRay_mul_false hn 1]
        by_cases hr0 : m % n = 0
        · simp [hr0, htn, rowStepOfLabel]
        · simp only [hr0, ↓reduceIte, rowStepOfLabel, htn, Prod.mk.injEq, and_true,
            decide_eq_true_eq]
          exact openBase_one_false_odd (m / n)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false htn),
          diagLabelOfRay_sub_one_true hn (by decide) (by omega)]
        by_cases htr : t.1 + 1 = m % n
        · rw [dite_eq_left_of_eq_true (eq_true htr)]
          exact Prod.ext rfl (by dsimp [rowStepOfLabel]; split_ifs <;> omega)
        · rw [dite_eq_right_of_eq_false (eq_false htr)]
          split_ifs <;> exact Prod.ext rfl (by dsimp [rowStepOfLabel]; omega)

private lemma rowStepOfLabel_evenRowLeft_oddK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hko : Odd (m / n)) (t : Fin n) (htr : m % n ≤ t.1) (b : Bool) :
    rowStepOfLabel n m (diagId (evenRowLeft hn hnm hne t, b)) = (false, t.1) := by
  have hlt_n := t.isLt
  rw [diagId_evenRowLeft_ray hn hnm hne t b]
  by_cases hcond : b = decide (Even t.1)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    by_cases htn : t.1 = n - 1
    · simp [htn, rowStepOfLabel]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htn),
        diagLabelOfRay_sub_one_true hn (by decide) (by omega),
        dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true htr)]
      exact Prod.ext (by simp [rowStepOfLabel, hko])
        (by simp only [rowStepOfLabel, hko, ↓reduceIte,
          show ¬((2 : ℕ) = 0 ∨ 2 = 3) by decide]; omega)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    by_cases ht0 : t.1 = 0
    · simp [ht0, rowStepOfLabel]
    · rw [dite_eq_right_of_eq_false (eq_false ht0),
        diagLabelOfRay_sub_true hn (by decide) (by omega) hlt_n]
      by_cases heq : t.1 = m % n
      · simp [heq, rowStepOfLabel]
      · rw [dite_eq_right_of_eq_false (eq_false heq),
          dite_eq_left_of_eq_true (eq_true (by omega))]
        exact Prod.ext (by simp [rowStepOfLabel, hko])
          (by simp only [rowStepOfLabel, hko, or_true, ↓reduceIte]; omega)

private lemma rowStepOfLabel_evenRowLeft_evenK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hke : Even (m / n)) (t : Fin n) (htr : t.1 < m % n) (b : Bool) :
    rowStepOfLabel n m (diagId (evenRowLeft hn hnm hne t, b)) = (false, t.1) := by
  have hlt_n := t.isLt; have hr : m % n < n := Nat.mod_lt m hn
  have hno : ¬ Odd (m / n) := Nat.not_odd_iff_even.mpr hke
  rw [diagId_evenRowLeft_ray hn hnm hne t b]
  by_cases hcond : b = decide (Even t.1)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      diagLabelOfRay_sub_one_true hn (by decide) (by omega)]
    by_cases heq : t.1 + 1 = m % n
    · rw [dite_eq_left_of_eq_true (eq_true heq)]
      exact Prod.ext rfl (by dsimp [rowStepOfLabel]; omega)
    · rw [dite_eq_right_of_eq_false (eq_false heq),
        dite_eq_right_of_eq_false (eq_false (by omega))]
      exact Prod.ext (by simp [rowStepOfLabel, hno])
        (by simp only [rowStepOfLabel, hno, ↓reduceIte,
          show ¬((2 : ℕ) = 0 ∨ 2 = 3) by decide]; omega)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    by_cases ht0 : t.1 = 0
    · simp [ht0, rowStepOfLabel]
    · rw [dite_eq_right_of_eq_false (eq_false ht0),
        diagLabelOfRay_sub_true hn (by decide) (by omega) hlt_n,
        dite_eq_right_of_eq_false (eq_false (by omega)),
        dite_eq_right_of_eq_false (eq_false (by omega))]
      exact Prod.ext (by simp [rowStepOfLabel, hno])
        (by simp only [rowStepOfLabel, hno, or_true, ↓reduceIte]; omega)

private lemma card_right_union_left {n m k : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (idx : Fin k → Fin n) (hinj : Function.Injective idx) :
    (((Finset.univ : Finset (Fin n)).image (evenRowRight hn hnm hne)) ∪
      ((Finset.univ : Finset (Fin k)).image fun u ↦ evenRowLeft hn hnm hne (idx u))).card =
      n + k := by
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin n)).image (evenRowRight hn hnm hne))
      ((Finset.univ : Finset (Fin k)).image fun u ↦ evenRowLeft hn hnm hne (idx u)) := by
    rw [Finset.disjoint_left]; intro s hs₁ hs₂; rw [Finset.mem_image] at hs₁ hs₂
    obtain ⟨t₁, _, rfl⟩ := hs₁; obtain ⟨u₂, _, heq⟩ := hs₂
    exact evenRowRight_ne_evenRowLeft hn hnm hne t₁ (idx u₂) heq.symm
  have hinjL : Function.Injective (fun u ↦ evenRowLeft hn hnm hne (idx u)) :=
    fun _ _ h ↦ hinj (evenRowLeft_injective hn hnm hne h)
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (evenRowRight_injective hn hnm hne),
    Finset.card_image_of_injective _ hinjL, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]

private lemma injOn_diagId_of_rowStep {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hme : Even m) {P : Fin n → Prop} (b : Bool)
    (hL : ∀ t : Fin n, P t → rowStepOfLabel n m (diagId (evenRowLeft hn hnm hne t, b)) =
      (false, t.1))
    {S : Set (PrismSquare n m)}
    (hS : ∀ s ∈ S, (∃ t : Fin n, evenRowRight hn hnm hne t = s) ∨
      (∃ t : Fin n, P t ∧ evenRowLeft hn hnm hne t = s)) :
    Set.InjOn (fun s ↦ diagId (s, b)) S := by
  intro s₁ hs₁ s₂ hs₂ hdiag; dsimp only at hdiag
  have hstep := congrArg (rowStepOfLabel n m) hdiag
  rcases hS s₁ hs₁ with ⟨t₁, rfl⟩ | ⟨t₁, hp₁, rfl⟩ <;>
    rcases hS s₂ hs₂ with ⟨t₂, rfl⟩ | ⟨t₂, hp₂, rfl⟩
  · rw [rowStepOfLabel_evenRowRight hn hnm hne hme t₁ b,
      rowStepOfLabel_evenRowRight hn hnm hne hme t₂ b] at hstep
    exact congrArg (evenRowRight hn hnm hne) (Fin.ext (Prod.mk.inj hstep).2)
  · rw [rowStepOfLabel_evenRowRight hn hnm hne hme t₁ b, hL t₂ hp₂] at hstep
    exact nomatch (Prod.mk.inj hstep).1
  · rw [hL t₁ hp₁, rowStepOfLabel_evenRowRight hn hnm hne hme t₂ b] at hstep
    exact nomatch (Prod.mk.inj hstep).1
  · rw [hL t₁ hp₁, hL t₂ hp₂] at hstep
    exact congrArg (evenRowLeft hn hnm hne) (Fin.ext (Prod.mk.inj hstep).2)

/-! ### Odd-Quotient Even-Even Placement (`placementEvenNOddK`) -/

/-- Independent bishop placement of size `2 * n - m % n` on an `n × n × m` square prism for
`1 ≤ n ≤ m` and even `n`: `n` bishops right of center along middle row `y = n / 2` of `leftSq`
(onto `rect 0`) together with `n - m % n` bishops left of center leaving the first `m % n` cells
empty (onto `rect 2`). Independent in `squarePrismBishopGraph n m` when `m` is even and `m / n`
is odd. -/
def placementEvenNOddK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n) :
    Finset (PrismSquare n m) :=
  ((Finset.univ : Finset (Fin n)).image (evenRowRight hn hnm hne)) ∪
    ((Finset.univ : Finset (Fin (n - m % n))).image fun u ↦
      evenRowLeft hn hnm hne ⟨m % n + u.1, by have := u.isLt; omega⟩)

/-- Membership characterization of `placementEvenNOddK` as the union of its right and shifted-left
row segments. -/
theorem mem_placementEvenNOddK_iff {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (s : PrismSquare n m) :
    s ∈ placementEvenNOddK hn hnm hne ↔
      (∃ t : Fin n, evenRowRight hn hnm hne t = s) ∨
        (∃ u : Fin (n - m % n),
          evenRowLeft hn hnm hne ⟨m % n + u.1, by have := u.isLt; omega⟩ = s) := by
  simp only [placementEvenNOddK, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]

/-- `placementEvenNOddK` contains exactly `2 * n - m % n` unit squares. -/
theorem card_placementEvenNOddK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n) :
    (placementEvenNOddK hn hnm hne).card = 2 * n - m % n := by
  unfold placementEvenNOddK; have hmod : m % n < n := Nat.mod_lt m hn
  rw [card_right_union_left hn hnm hne
    (fun u : Fin (n - m % n) ↦ ⟨m % n + u.1, by have := u.isLt; omega⟩)
    (fun u₁ u₂ h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))]
  omega

/-- On `placementEvenNOddK`, the canonical diagonal label projection `s ↦ diagId (s, b)` is
injective for each vertex parity `b : Bool` when `n` and `m` are even and `m / n` is odd. -/
theorem injOn_diagId_placementEvenNOddK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hme : Even m) (hko : Odd (m / n)) (b : Bool) :
    Set.InjOn (fun s ↦ diagId (s, b)) (placementEvenNOddK hn hnm hne : Set (PrismSquare n m)) :=
  injOn_diagId_of_rowStep hn hnm hne hme (P := fun t ↦ m % n ≤ t.1) b
    (fun t ht ↦ rowStepOfLabel_evenRowLeft_oddK hn hnm hne hko t ht b)
    (fun s hs ↦ by
      rw [Finset.mem_coe, mem_placementEvenNOddK_iff] at hs
      rcases hs with h | ⟨u, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨m % n + u.1, by have := u.isLt; omega⟩, by dsimp; omega, rfl⟩)

/-- `placementEvenNOddK` is an independent bishop set in `squarePrismBishopGraph n m` when
`1 ≤ n ≤ m`, `n` and `m` are even, and `m / n` is odd. -/
theorem isIndepSet_placementEvenNOddK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hme : Even m) (hko : Odd (m / n)) :
    (squarePrismBishopGraph n m).IsIndepSet
      (placementEvenNOddK hn hnm hne : Set (PrismSquare n m)) :=
  isIndepSet_of_diagId_injOn (by omega)
    (injOn_diagId_placementEvenNOddK hn hnm hne hme hko false)
    (injOn_diagId_placementEvenNOddK hn hnm hne hme hko true)

/-! ### Even-Quotient Even-Even Placement (`placementEvenNEvenK`) -/

/-- Independent bishop placement of size `n + m % n` on an `n × n × m` square prism for
`1 ≤ n ≤ m` and even `n`: `n` bishops right of center along middle row `y = n / 2` of `leftSq`
(onto `rect 0`) together with `m % n` bishops immediately left of center along `y = n / 2` (onto
`rect 2` when `n / 2 < m % n`). Independent in `squarePrismBishopGraph n m` when `m` and `m / n`
are even. -/
def placementEvenNEvenK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n) :
    Finset (PrismSquare n m) :=
  ((Finset.univ : Finset (Fin n)).image (evenRowRight hn hnm hne)) ∪
    ((Finset.univ : Finset (Fin (m % n))).image fun u ↦
      evenRowLeft hn hnm hne ⟨u.1, by have := u.isLt; have := Nat.mod_lt m hn; omega⟩)

/-- Membership characterization of `placementEvenNEvenK` as the union of its right and immediate
left row segments. -/
theorem mem_placementEvenNEvenK_iff {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (s : PrismSquare n m) :
    s ∈ placementEvenNEvenK hn hnm hne ↔
      (∃ t : Fin n, evenRowRight hn hnm hne t = s) ∨
        (∃ u : Fin (m % n),
          evenRowLeft hn hnm hne
            ⟨u.1, by have := u.isLt; have := Nat.mod_lt m hn; omega⟩ = s) := by
  simp only [placementEvenNEvenK, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]

/-- `placementEvenNEvenK` contains exactly `n + m % n` unit squares. -/
theorem card_placementEvenNEvenK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n) :
    (placementEvenNEvenK hn hnm hne).card = n + m % n := by
  unfold placementEvenNEvenK
  exact card_right_union_left hn hnm hne
    (fun u : Fin (m % n) ↦ ⟨u.1, by have := u.isLt; have := Nat.mod_lt m hn; omega⟩)
    (fun u₁ u₂ h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext hv)

/-- On `placementEvenNEvenK`, the canonical diagonal label projection `s ↦ diagId (s, b)` is
injective for each vertex parity `b : Bool` when `n` and `m` are even and `m / n` is even. -/
theorem injOn_diagId_placementEvenNEvenK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hme : Even m) (hke : Even (m / n)) (b : Bool) :
    Set.InjOn (fun s ↦ diagId (s, b)) (placementEvenNEvenK hn hnm hne : Set (PrismSquare n m)) :=
  injOn_diagId_of_rowStep hn hnm hne hme (P := fun t ↦ t.1 < m % n) b
    (fun t ht ↦ rowStepOfLabel_evenRowLeft_evenK hn hnm hne hke t ht b)
    (fun s hs ↦ by
      rw [Finset.mem_coe, mem_placementEvenNEvenK_iff] at hs
      rcases hs with h | ⟨u, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨u.1, by have := u.isLt; have := Nat.mod_lt m hn; omega⟩, u.isLt, rfl⟩)

/-- `placementEvenNEvenK` is an independent bishop set in `squarePrismBishopGraph n m` when
`1 ≤ n ≤ m`, `n` and `m` are even, and `m / n` is even. -/
theorem isIndepSet_placementEvenNEvenK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hme : Even m) (hke : Even (m / n)) :
    (squarePrismBishopGraph n m).IsIndepSet
      (placementEvenNEvenK hn hnm hne : Set (PrismSquare n m)) :=
  isIndepSet_of_diagId_injOn (by omega)
    (injOn_diagId_placementEvenNEvenK hn hnm hne hme hke false)
    (injOn_diagId_placementEvenNEvenK hn hnm hne hme hke true)

/-! ### Benchmark Instantiations ($6 \times 6 \times 8$ and $6 \times 6 \times 14$ Prisms) -/

/-- Non-vacuity benchmark on the $6 \times 6 \times 8$ square prism ($k = 1$ odd, $r = 2$):
`placementEvenNOddK` places `10` independent bishops. -/
theorem isIndepSet_placementEvenNOddK_six_eight :
    let S := placementEvenNOddK (n := 6) (m := 8) (by decide) (by decide) (by decide)
    S.card = 10 ∧ (squarePrismBishopGraph 6 8).IsIndepSet (S : Set (PrismSquare 6 8)) :=
  ⟨by rw [card_placementEvenNOddK],
    isIndepSet_placementEvenNOddK (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Non-vacuity benchmark on the $6 \times 6 \times 14$ square prism ($k = 2$ even, $r = 2$):
`placementEvenNEvenK` places `8` independent bishops. -/
theorem isIndepSet_placementEvenNEvenK_six_fourteen :
    let S := placementEvenNEvenK (n := 6) (m := 14) (by decide) (by decide) (by decide)
    S.card = 8 ∧ (squarePrismBishopGraph 6 14).IsIndepSet (S : Set (PrismSquare 6 14)) :=
  ⟨by rw [card_placementEvenNEvenK],
    isIndepSet_placementEvenNEvenK (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end Papers.arxiv_2006_16014
