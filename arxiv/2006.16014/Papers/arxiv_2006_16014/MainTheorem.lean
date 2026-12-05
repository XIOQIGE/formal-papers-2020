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
public import Papers.arxiv_2006_16014.ConstructionsEven
public import Papers.arxiv_2006_16014.ConstructionsMixed
public import Papers.arxiv_2006_16014.ConstructionsOddK
public import Papers.arxiv_2006_16014.ConstructionsOddEven

/-!
# Bishop Independence Number of the Square Prism and Band-Insertion Periodicity

This module completes the formalization of `arXiv:2006.16014v1` under standard Lean axioms by
assembling the upper bounds from `Diagonals` with the explicit independent bishop constructions of
`ConstructionsEven`, `ConstructionsMixed`, `ConstructionsOddK`, and `ConstructionsOddEven`.

We establish:
1. The $4 n \times 4 n$ cylindrical band-insertion graph embedding
   `squarePrismBishopGraph n m ↪g squarePrismBishopGraph n (m + 4 * n)` for all $1 \le n$ and
   $1 \le m$, and the resulting periodicity
   `(squarePrismBishopGraph n m).indepNum = (squarePrismBishopGraph n (m + 4 * n)).indepNum`
   under the paper's standing assumption $1 \le n \le m$.
2. The exact closed-form six-case formula for `(squarePrismBishopGraph n m).indepNum` (and in
   quotient-remainder coordinates `m = k * n + r` with `1 ≤ k` and `r < n`) across all parities of
   $n$, $k$, and $r$.
3. Concrete verified benchmarks for all six figure dimensions of the paper (`6×6×8`, `6×6×14`,
   `6×6×9`, `6×6×15`, `5×5×7`, `5×5×12`), the two mixed-parity errata-repaired sizes (`2×2×7` and
   `2×2×9`), and a compiling counterexample to the proof-text typo `"n - r"` (in place of `n + r`)
   for even `k` in the final bound of the paper.

## Main declarations

* `Papers.arxiv_2006_16014.expandFourMulSquare`,
  `Papers.arxiv_2006_16014.castDiagLabelAddFourMul`,
  `Papers.arxiv_2006_16014.embedding_squarePrismBishopGraph_add_four_mul`: injective adjacency-
  preserving embedding of `squarePrismBishopGraph n m` into `squarePrismBishopGraph n (m + 4 * n)`
  for `1 ≤ n` and `1 ≤ m`.
* `Papers.arxiv_2006_16014.indepNum_squarePrismBishopGraph_le_add_four_mul`,
  `Papers.arxiv_2006_16014.indepNum_squarePrismBishopGraph_add_four_mul`: monotonicity (`1 ≤ n`,
  `1 ≤ m`) and `4 * n`-periodicity (`1 ≤ n ≤ m`) of `(squarePrismBishopGraph n m).indepNum`.
* `Papers.arxiv_2006_16014.indepNum_squarePrismBishopGraph_eq`,
  `Papers.arxiv_2006_16014.indepNum_squarePrismBishopGraph_mul_add_eq`: exact six-case formula for
  the bishop independence number $\beta_0(B^3_{n, n, m})$ when `1 ≤ n ≤ m`.
* `Papers.arxiv_2006_16014.not_indepNum_le_sub_mod_six_fourteen`: genuine-carrier counterexample
  showing `(squarePrismBishopGraph 6 14).indepNum = 8 > 4 = 6 - 14 % 6`.

## Source correspondence

Formalizes Sections 1 and 4 of `arXiv:2006.16014v1` (`Ind_SqPrism_Pre_Sub.tex`):
*  (lines 76--83):
  `embedding_squarePrismBishopGraph_add_four_mul`,
  `indepNum_squarePrismBishopGraph_le_add_four_mul`,
  `indepNum_squarePrismBishopGraph_add_four_mul`.
*  (lines 218--243):
  `indepNum_squarePrismBishopGraph_eq`, `indepNum_squarePrismBishopGraph_mul_add_eq`,
  `not_indepNum_le_sub_mod_six_fourteen`.
* Figure example sizes  through
  (lines 254--294): concrete `indepNum_squarePrismBishopGraph_*` benchmarks.

## Formalization Notes

In addition to the two mixed-parity construction discrepancies verified in `ConstructionsMixed`
( and ), the proof of
 (`Ind_SqPrism_Pre_Sub.tex`, line 241) states that for `n` and
`m = k * n + r` even, `|\mathfrak{P}|` is `"2n - r for k odd and n - r for k even"`. Summing the
paper's own cycle-set counts for `k` even (`2 * ((n - r) / 2) + 4 * (r / 2)`) gives `n + r`, not
`n - r`. Theorem `not_indepNum_le_sub_mod_six_fourteen` witnesses `8 > 6 - 2 = 4` on the
`6 × 6 × 14` prism (`k = 2`, `r = 2`).
-/

public section

namespace Papers.arxiv_2006_16014

/-! ### Periodicity Under `4 * n` Lateral Band Insertion -/

/-- Natural embedding of unit squares on an `n × n × m` square prism into the extended
`n × n × (m + 4 * n)` square prism, preserving `leftSq`, `rightSq`, and lateral coordinates
`z < m` (`m + 4 * n` corresponds to inserting `4 * n` columns between `z = m` and `rightSq`). -/
@[expose] def expandFourMulSquare {n m : ℕ} (s : PrismSquare n m) :
    PrismSquare n (m + 4 * n) :=
  match s with
  | .leftSq x y => .leftSq x y
  | .rightSq x y => .rightSq x y
  | .rect f u z => .rect f u ⟨z.1, Nat.lt_of_lt_of_le z.2 (Nat.le_add_right m (4 * n))⟩

/-- Unfolding characterization of `expandFourMulSquare` on `leftSq`. -/
@[simp, grind =] lemma expandFourMulSquare_leftSq {n m : ℕ} (x y : Fin n) :
    expandFourMulSquare (m := m) (.leftSq x y) = .leftSq x y := rfl

/-- Unfolding characterization of `expandFourMulSquare` on `rightSq`. -/
@[simp, grind =] lemma expandFourMulSquare_rightSq {n m : ℕ} (x y : Fin n) :
    expandFourMulSquare (m := m) (.rightSq x y) = .rightSq x y := rfl

/-- Unfolding characterization of `expandFourMulSquare` on `rect`. -/
@[simp, grind =] lemma expandFourMulSquare_rect {n m : ℕ} (f : Fin 4) (u : Fin n) (z : Fin m) :
    expandFourMulSquare (.rect f u z) =
      .rect f u ⟨z.1, Nat.lt_of_lt_of_le z.2 (Nat.le_add_right m (4 * n))⟩ := rfl

/-- `expandFourMulSquare` is injective on `PrismSquare n m`. -/
theorem expandFourMulSquare_injective (n m : ℕ) :
    Function.Injective (expandFourMulSquare (n := n) (m := m)) := by
  intro s₁ s₂ h
  rcases s₁ with ⟨x₁, y₁⟩ | ⟨x₁, y₁⟩ | ⟨f₁, u₁, z₁⟩ <;>
    rcases s₂ with ⟨x₂, y₂⟩ | ⟨x₂, y₂⟩ | ⟨f₂, u₂, z₂⟩ <;>
    simp only [expandFourMulSquare_leftSq, expandFourMulSquare_rightSq,
      expandFourMulSquare_rect] at h
  · simpa using h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · simpa using h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · simp only [PrismSquare.rect.injEq, Fin.ext_iff] at h
    rcases h with ⟨hf, hu, hz⟩
    rw [Fin.ext hf, Fin.ext hu, Fin.ext hz]

private lemma div_add_four_mul {n m : ℕ} (hn : 1 ≤ n) : (m + 4 * n) / n = m / n + 4 := by
  rw [show 4 * n = n * 4 by rw [Nat.mul_comm], Nat.add_mul_div_left m 4 hn]

private lemma mod_add_four_mul {n m : ℕ} : (m + 4 * n) % n = m % n := by
  rw [show 4 * n = n * 4 by rw [Nat.mul_comm], Nat.add_mul_mod_self_left]

private lemma odd_div_add_four_mul {n m : ℕ} (hn : 1 ≤ n) :
    Odd ((m + 4 * n) / n) ↔ Odd (m / n) := by
  rw [div_add_four_mul hn, Nat.odd_iff, Nat.odd_iff]; omega

/-- Canonical equivalence identifying the diagonal label type `DiagLabel n m` with
`DiagLabel n (m + 4 * n)`. -/
@[expose] def castDiagLabelAddFourMul {n m : ℕ} (hn : 1 ≤ n) :
    DiagLabel n m ≃ DiagLabel n (m + 4 * n) where
  toFun
    | .openLeftPos => .openLeftPos
    | .openLeftNeg => .openLeftNeg
    | .openRightPos => .openRightPos
    | .openRightNeg => .openRightNeg
    | .openBase q => .openBase q
    | .openAux q => .openAux q
    | .closedFirst i j =>
        .closedFirst ⟨i.1, by
            have := i.isLt; simp only [odd_div_add_four_mul hn]; exact this⟩
          ⟨j.1, by have := j.isLt; simp only [mod_add_four_mul]; exact this⟩
    | .closedSecond i j =>
        .closedSecond ⟨i.1, by
            have := i.isLt; simp only [odd_div_add_four_mul hn]; exact this⟩
          ⟨j.1, by have := j.isLt; simp only [mod_add_four_mul]; exact this⟩
  invFun
    | .openLeftPos => .openLeftPos
    | .openLeftNeg => .openLeftNeg
    | .openRightPos => .openRightPos
    | .openRightNeg => .openRightNeg
    | .openBase q => .openBase q
    | .openAux q => .openAux q
    | .closedFirst i j =>
        .closedFirst ⟨i.1, by
            have := i.isLt; simp only [odd_div_add_four_mul hn] at this; exact this⟩
          ⟨j.1, by have := j.isLt; simp only [mod_add_four_mul] at this; exact this⟩
    | .closedSecond i j =>
        .closedSecond ⟨i.1, by
            have := i.isLt; simp only [odd_div_add_four_mul hn] at this; exact this⟩
          ⟨j.1, by have := j.isLt; simp only [mod_add_four_mul] at this; exact this⟩
  left_inv L := by cases L <;> rfl
  right_inv L := by cases L <;> rfl

private lemma castDiagLabelAddFourMul_closedFirst {n m : ℕ} (hn : 1 ≤ n)
    (i : Fin (if Odd (m / n) then 4 else 2)) (j : Fin (n - 1 - m % n))
    (i' : Fin (if Odd ((m + 4 * n) / n) then 4 else 2))
    (j' : Fin (n - 1 - (m + 4 * n) % n))
    (hi : i.1 = i'.1) (hj : j.1 = j'.1) :
    castDiagLabelAddFourMul (m := m) hn (.closedFirst i j) = .closedFirst i' j' := by
  dsimp only [castDiagLabelAddFourMul]
  exact congrArg₂ DiagLabel.closedFirst (Fin.ext hi) (Fin.ext hj)

private lemma castDiagLabelAddFourMul_closedSecond {n m : ℕ} (hn : 1 ≤ n)
    (i : Fin (if Odd (m / n) then 2 else 4)) (j : Fin (m % n - 1))
    (i' : Fin (if Odd ((m + 4 * n) / n) then 2 else 4))
    (j' : Fin ((m + 4 * n) % n - 1))
    (hi : i.1 = i'.1) (hj : j.1 = j'.1) :
    castDiagLabelAddFourMul (m := m) hn (.closedSecond i j) = .closedSecond i' j' := by
  dsimp only [castDiagLabelAddFourMul]
  exact congrArg₂ DiagLabel.closedSecond (Fin.ext hi) (Fin.ext hj)

private lemma diagLabelOfRay_true_add_four_mul {n m v : ℕ} (hn : 1 ≤ n) (hv : v < 4 * n) :
    diagLabelOfRay (m := m + 4 * n) hn v hv true =
      castDiagLabelAddFourMul hn (diagLabelOfRay (m := m) hn v hv true) := by
  by_cases hmod : v % n = 0
  · have hq : v / n < 4 := (Nat.div_lt_iff_lt_mul hn).2 hv
    let q : Fin 4 := ⟨v / n, hq⟩
    have hv_eq : v = q.1 * n := by
      have hdiv := Nat.div_add_mod v n
      rw [hmod, Nat.add_zero, Nat.mul_comm] at hdiv
      exact hdiv.symm
    rw [diagLabelOfRay_congr (m := m + 4 * n) (hn₂ := hn)
        (hv₂ := Nat.mul_lt_mul_of_pos_right q.isLt hn) hv_eq rfl,
      diagLabelOfRay_congr (m := m) (hn₂ := hn)
        (hv₂ := Nat.mul_lt_mul_of_pos_right q.isLt hn) hv_eq rfl,
      diagLabelOfRay_mul_true (m := m + 4 * n) hn q,
      diagLabelOfRay_mul_true (m := m) hn q]
    rfl
  · have hq : v / n < 4 := (Nat.div_lt_iff_lt_mul hn).2 hv
    have hj1 : 1 ≤ v % n := Nat.pos_of_ne_zero hmod
    have hj2 : v % n < n := Nat.mod_lt v hn
    have hv_eq : v = (v / n) * n + v % n := by rw [Nat.mul_comm]; exact (Nat.div_add_mod v n).symm
    rw [diagLabelOfRay_congr (m := m + 4 * n) (hn₂ := hn)
        (hv₂ := by have := Nat.mul_le_mul_right n (show v / n ≤ 3 by omega); omega) hv_eq rfl,
      diagLabelOfRay_congr (m := m) (hn₂ := hn)
        (hv₂ := by have := Nat.mul_le_mul_right n (show v / n ≤ 3 by omega); omega) hv_eq rfl,
      diagLabelOfRay_true_of_mod_ne_zero (m := m + 4 * n) hn hq hj1 hj2,
      diagLabelOfRay_true_of_mod_ne_zero (m := m) hn hq hj1 hj2]
    dsimp only
    by_cases haux : 0 < m % n ∧ v % n = n - m % n
    · have haux' : 0 < (m + 4 * n) % n ∧ v % n = n - (m + 4 * n) % n := by
        simpa [mod_add_four_mul] using haux
      rw [dite_eq_left_of_eq_true (eq_true haux), dite_eq_left_of_eq_true (eq_true haux')]
      rfl
    · have haux' : ¬ (0 < (m + 4 * n) % n ∧ v % n = n - (m + 4 * n) % n) := by
        simpa [mod_add_four_mul] using haux
      rw [dite_eq_right_of_eq_false (eq_false haux),
        dite_eq_right_of_eq_false (eq_false haux')]
      by_cases hfirst : v % n + m % n < n
      · have hfirst' : v % n + (m + 4 * n) % n < n := by
          simpa [mod_add_four_mul] using hfirst
        rw [dite_eq_left_of_eq_true (eq_true hfirst), dite_eq_left_of_eq_true (eq_true hfirst')]
        exact (castDiagLabelAddFourMul_closedFirst hn _ _ _ _
          (by dsimp only; simp only [odd_div_add_four_mul hn]) rfl).symm
      · have hfirst' : ¬ (v % n + (m + 4 * n) % n < n) := by
          simpa [mod_add_four_mul] using hfirst
        rw [dite_eq_right_of_eq_false (eq_false hfirst),
          dite_eq_right_of_eq_false (eq_false hfirst')]
        exact (castDiagLabelAddFourMul_closedSecond hn _ _ _ _
          (by dsimp only; simp only [odd_div_add_four_mul hn])
          (by dsimp only; simp only [mod_add_four_mul])).symm

private lemma diagLabelOfRay_add_four_mul {n m v : ℕ} (hn : 1 ≤ n) (hv : v < 4 * n) (dr : Bool) :
    diagLabelOfRay (m := m + 4 * n) hn v hv dr =
      castDiagLabelAddFourMul hn (diagLabelOfRay (m := m) hn v hv dr) := by
  cases dr with
  | true => exact diagLabelOfRay_true_add_four_mul hn hv
  | false =>
    by_cases hmod : v % n = 0
    · have hq : v / n < 4 := (Nat.div_lt_iff_lt_mul hn).2 hv
      let q : Fin 4 := ⟨v / n, hq⟩
      have hv_eq : v = q.1 * n := by
        have hdiv := Nat.div_add_mod v n
        rw [hmod, Nat.add_zero, Nat.mul_comm] at hdiv
        exact hdiv.symm
      rw [diagLabelOfRay_congr (m := m + 4 * n) (hn₂ := hn)
          (hv₂ := Nat.mul_lt_mul_of_pos_right q.isLt hn) hv_eq rfl,
        diagLabelOfRay_congr (m := m) (hn₂ := hn)
          (hv₂ := Nat.mul_lt_mul_of_pos_right q.isLt hn) hv_eq rfl,
        diagLabelOfRay_mul_false (m := m + 4 * n) hn q,
        diagLabelOfRay_mul_false (m := m) hn q]
      by_cases hr0 : m % n = 0
      · have hr0' : (m + 4 * n) % n = 0 := by simpa [mod_add_four_mul] using hr0
        rw [ite_eq_left_of_eq_true _ _ (eq_true hr0),
          ite_eq_left_of_eq_true _ _ (eq_true hr0')]
        rfl
      · have hr0' : (m + 4 * n) % n ≠ 0 := by simpa [mod_add_four_mul] using hr0
        rw [ite_eq_right_of_eq_false _ _ (eq_false hr0),
          ite_eq_right_of_eq_false _ _ (eq_false hr0')]
        dsimp only [castDiagLabelAddFourMul]
        congr 1
        apply Fin.ext; dsimp only
        have hk : (m + 4 * n) / n = m / n + 4 := div_add_four_mul hn
        have h1 : (((q.1 : ℤ) - 2 * ((m / n : ℕ) : ℤ) - 2) % 4).toNat % 4 =
            (((q.1 : ℤ) - 2 * ((m / n : ℕ) : ℤ) - 2) % 4).toNat :=
          Nat.mod_eq_of_lt
            ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega)))
        have h1z : ((((q.1 : ℤ) - 2 * ((m / n : ℕ) : ℤ) - 2) % 4).toNat : ℤ) =
            ((q.1 : ℤ) - 2 * ((m / n : ℕ) : ℤ) - 2) % 4 :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        have h2z : ((((q.1 : ℤ) - 2 * (((m + 4 * n) / n : ℕ) : ℤ) - 2) % 4).toNat : ℤ) =
            ((q.1 : ℤ) - 2 * (((m + 4 * n) / n : ℕ) : ℤ) - 2) % 4 :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
        rw [hk] at h2z; omega
    · have hq : v / n < 4 := (Nat.div_lt_iff_lt_mul hn).2 hv
      have hj1 : 1 ≤ v % n := Nat.pos_of_ne_zero hmod
      have hj2 : v % n < n := Nat.mod_lt v hn
      have hv_eq : v = (v / n) * n + v % n := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod v n).symm
      rw [diagLabelOfRay_congr (m := m + 4 * n) (hn₂ := hn)
          (hv₂ := by have := Nat.mul_le_mul_right n (show v / n ≤ 3 by omega); omega) hv_eq rfl,
        diagLabelOfRay_congr (m := m) (hn₂ := hn)
          (hv₂ := by have := Nat.mul_le_mul_right n (show v / n ≤ 3 by omega); omega) hv_eq rfl,
        diagLabelOfRay_false_of_mod_ne_zero (m := m + 4 * n) hn hq hj1 hj2,
        diagLabelOfRay_false_of_mod_ne_zero (m := m) hn hq hj1 hj2]
      exact diagLabelOfRay_true_add_four_mul hn _

/-- `expandFourMulSquare` commutes with canonical diagonal labels `diagId` via
`castDiagLabelAddFourMul`. -/
theorem diagId_expandFourMulSquare {n m : ℕ} (s : PrismSquare n m) (b : Bool) :
    diagId (expandFourMulSquare s, b) =
      castDiagLabelAddFourMul (one_le_of_prismSquare s) (diagId (s, b)) := by
  have hn : 1 ≤ n := one_le_of_prismSquare s
  cases s with
  | leftSq x y =>
    rw [expandFourMulSquare_leftSq, diagId_leftSq, diagId_leftSq]
    dsimp only
    split_ifs <;> first | rfl | exact diagLabelOfRay_add_four_mul hn _ _
  | rightSq x y =>
    rw [expandFourMulSquare_rightSq, diagId_rightSq, diagId_rightSq]
    dsimp only
    have hpar : decide (Odd (x.1 + y.1 + (m + 4 * n))) = decide (Odd (x.1 + y.1 + m)) := by
      simp only [decide_eq_decide, Nat.odd_iff]; omega
    rw [hpar]
    split_ifs
    · rfl
    · have hmod : (n - (x.1 - y.1) + (m + 4 * n)) % (4 * n) =
          (n - (x.1 - y.1) + m) % (4 * n) := by
        rw [show n - (x.1 - y.1) + (m + 4 * n) = (n - (x.1 - y.1) + m) + 4 * n by omega,
          Nat.add_mod_right]
      rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := Nat.mod_lt _ (by omega)) hmod rfl]
      exact diagLabelOfRay_add_four_mul hn _ _
    · have hmod : ((((n + (y.1 - x.1) : ℕ) : ℤ) - ((m + 4 * n : ℕ) : ℤ)) % (4 * (n : ℤ))).toNat =
          ((((n + (y.1 - x.1) : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat := by
        congr 1
        rw [show ((n + (y.1 - x.1) : ℕ) : ℤ) - ((m + 4 * n : ℕ) : ℤ) =
            (((n + (y.1 - x.1) : ℕ) : ℤ) - (m : ℤ)) + (4 * (n : ℤ)) * (-1) by
          push_cast; omega, Int.add_mul_emod_self_left]
      rw [diagLabelOfRay_congr (hn₂ := hn)
        (hv₂ := (Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega)))
        hmod rfl]
      exact diagLabelOfRay_add_four_mul hn _ _
    · rfl
    · have hmod : (3 * n + x.1 + y.1 + 1 + (m + 4 * n)) % (4 * n) =
          (3 * n + x.1 + y.1 + 1 + m) % (4 * n) := by
        rw [show 3 * n + x.1 + y.1 + 1 + (m + 4 * n) =
            (3 * n + x.1 + y.1 + 1 + m) + 4 * n by omega, Nat.add_mod_right]
      rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := Nat.mod_lt _ (by omega)) hmod rfl]
      exact diagLabelOfRay_add_four_mul hn _ _
    · have hmod :
          ((((x.1 + y.1 + 1 - n : ℕ) : ℤ) - ((m + 4 * n : ℕ) : ℤ)) % (4 * (n : ℤ))).toNat =
          ((((x.1 + y.1 + 1 - n : ℕ) : ℤ) - (m : ℤ)) % (4 * (n : ℤ))).toNat := by
        congr 1
        rw [show ((x.1 + y.1 + 1 - n : ℕ) : ℤ) - ((m + 4 * n : ℕ) : ℤ) =
            (((x.1 + y.1 + 1 - n : ℕ) : ℤ) - (m : ℤ)) + (4 * (n : ℤ)) * (-1) by
          push_cast; omega, Int.add_mul_emod_self_left]
      rw [diagLabelOfRay_congr (hn₂ := hn)
        (hv₂ := (Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega)))
        hmod rfl]
      exact diagLabelOfRay_add_four_mul hn _ _
  | rect f u z =>
    rw [expandFourMulSquare_rect, diagId_rect, diagId_rect]
    dsimp only
    split_ifs <;> exact diagLabelOfRay_add_four_mul hn _ _

/-- Inserting a `4 * n`-column lateral cylinder embeds `squarePrismBishopGraph n m` as an
induced subgraph of `squarePrismBishopGraph n (m + 4 * n)` whenever `1 ≤ n` and `1 ≤ m`. -/
def embedding_squarePrismBishopGraph_add_four_mul {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    squarePrismBishopGraph n m ↪g squarePrismBishopGraph n (m + 4 * n) where
  toFun := expandFourMulSquare
  inj' := expandFourMulSquare_injective n m
  map_rel_iff' {u v} := by
    have h1 : (expandFourMulSquare u = expandFourMulSquare v ↔ u = v) :=
      (expandFourMulSquare_injective n m).eq_iff
    have hdiag (b : Bool) :
        diagOf (expandFourMulSquare u) b = diagOf (expandFourMulSquare v) b ↔
          diagOf u b = diagOf v b := by
      have hm' : 1 ≤ m + 4 * n := Nat.le_trans hm (Nat.le_add_right m (4 * n))
      have heq1 := diagId_expandFourMulSquare u b
      have heq2 := diagId_expandFourMulSquare v b
      constructor
      · intro h
        apply diagOf_eq_iff_reachable.mpr
        apply reachable_of_diagId_eq hm
        apply (castDiagLabelAddFourMul hn).injective
        rw [← heq1, ← heq2]
        exact diagId_eq_of_reachable hm' (diagOf_eq_iff_reachable.mp h)
      · intro h
        apply diagOf_eq_iff_reachable.mpr
        apply reachable_of_diagId_eq hm'
        rw [heq1, heq2, diagId_eq_of_reachable hm (diagOf_eq_iff_reachable.mp h)]
    simp only [Function.Embedding.coeFn_mk, squarePrismBishopGraph_adj_iff_diagOf, ne_eq, h1,
      hdiag false, hdiag true]

/-- Monotonicity of the bishop independence number under `m ↦ m + 4 * n` for all `1 ≤ n` and
`1 ≤ m`. -/
theorem indepNum_squarePrismBishopGraph_le_add_four_mul {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (squarePrismBishopGraph n m).indepNum ≤
      (squarePrismBishopGraph n (m + 4 * n)).indepNum := by
  classical
  let f := embedding_squarePrismBishopGraph_add_four_mul hn hm
  obtain ⟨S, hS⟩ := (squarePrismBishopGraph n m).exists_isNIndepSet_indepNum
  have himg : (squarePrismBishopGraph n (m + 4 * n)).IsIndepSet (S.image f : Set _) := by
    intro x hx y hy hxy hadj
    rw [Finset.coe_image, Set.mem_image] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
    have huv : u ≠ v := fun h ↦ hxy (congrArg f h)
    exact hS.isIndepSet hu hv huv (f.map_adj_iff.mp hadj)
  calc
    (squarePrismBishopGraph n m).indepNum = S.card := hS.card_eq.symm
    _ = (S.image f).card := (Finset.card_image_of_injective S f.injective).symm
    _ ≤ (squarePrismBishopGraph n (m + 4 * n)).indepNum := himg.card_le_indepNum

/-! ### Exact Bishop Independence Formula and `4 * n` Periodicity -/

private lemma card_le_indepNum_of_isIndepSet {n m : ℕ} {S : Finset (PrismSquare n m)}
    (hS : (squarePrismBishopGraph n m).IsIndepSet (S : Set (PrismSquare n m))) :
    S.card ≤ (squarePrismBishopGraph n m).indepNum :=
  hS.card_le_indepNum

/-- Exact closed-form bishop independence number `(squarePrismBishopGraph n m).indepNum` of an
`n × n × m` square prism for `1 ≤ n ≤ m`, expressed in terms of `k = m / n` and `r = m % n`. -/
theorem indepNum_squarePrismBishopGraph_eq {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (squarePrismBishopGraph n m).indepNum =
      if Odd (m / n) then
        if Odd n ∧ m % n = 0 then 2 * n + 4
        else if Odd n ∨ Odd (m % n) then 2 * n + 3 - m % n
        else 2 * n - m % n
      else
        if Odd n ∧ m % n = 0 then n + 5
        else if Odd n ∨ Odd (m % n) then n + 3 + m % n
        else n + m % n := by
  have hm : 1 ≤ m := hn.trans hnm
  have hup := indepNum_squarePrismBishopGraph_le hn hm
  have hmod : m % n < n := Nat.mod_lt m hn
  have hdiv_add : n * (m / n) + m % n = m := Nat.div_add_mod m n
  by_cases hko : Odd (m / n)
  · simp only [hko, ↓reduceIte] at hup ⊢
    by_cases hno : Odd n
    · have hlo :
          (if m % n = 0 then 2 * n + 4 else 2 * n + 3 - m % n) ≤
            (squarePrismBishopGraph n m).indepNum := by
        rw [← card_placementOddNK hno hko hnm]
        exact card_le_indepNum_of_isIndepSet (isIndepSet_placementOddNK hno hko hnm)
      by_cases hr0 : m % n = 0
      · simp only [hno, hr0, and_self, ↓reduceIte] at hup hlo ⊢; omega
      · simp only [hno, hr0, and_false, ↓reduceIte, true_or] at hup hlo ⊢; omega
    · have hne : Even n := Nat.not_odd_iff_even.mp hno
      obtain ⟨c, hc⟩ := hne.mul_right (m / n)
      by_cases hro : Odd (m % n)
      · have hmo : Odd m := by
          obtain ⟨b, hb⟩ := hro
          exact ⟨c + b, by omega⟩
        have hlo : 2 * n + 3 - m % n ≤ (squarePrismBishopGraph n m).indepNum := by
          rw [← card_placementEvenNOddMK hn hnm hne hmo hko]
          exact card_le_indepNum_of_isIndepSet (isIndepSet_placementEvenNOddMK hn hnm hne hmo hko)
        have hr0 : m % n ≠ 0 := by rintro h; rw [h] at hro; exact Nat.not_odd_zero hro
        simp only [hno, false_and, ↓reduceIte, hro, or_true, hr0] at hup hlo ⊢; omega
      · have hre : Even (m % n) := Nat.not_odd_iff_even.mp hro
        have hme : Even m := by
          obtain ⟨b, hb⟩ := hre
          exact ⟨c + b, by omega⟩
        have hupee := indepNum_squarePrismBishopGraph_le_even_even hn hm hne hme
        have hlo : 2 * n - m % n ≤ (squarePrismBishopGraph n m).indepNum := by
          rw [← card_placementEvenNOddK hn hnm hne]
          exact card_le_indepNum_of_isIndepSet (isIndepSet_placementEvenNOddK hn hnm hne hme hko)
        simp only [hko, ↓reduceIte] at hupee
        simp only [hno, hro, or_self, false_and, ↓reduceIte]; omega
  · have hke : Even (m / n) := Nat.not_odd_iff_even.mp hko
    simp only [hko, ↓reduceIte] at hup ⊢
    by_cases hno : Odd n
    · have hlo :
          (if m % n = 0 then n + 5 else n + 3 + m % n) ≤
            (squarePrismBishopGraph n m).indepNum := by
        rw [← card_placementOddNEvenK hno hke hnm]
        exact card_le_indepNum_of_isIndepSet (isIndepSet_placementOddNEvenK hno hke hnm)
      by_cases hr0 : m % n = 0
      · simp only [hno, hr0, and_self, ↓reduceIte] at hup hlo ⊢; omega
      · simp only [hno, hr0, and_false, ↓reduceIte, true_or] at hup hlo ⊢; omega
    · have hne : Even n := Nat.not_odd_iff_even.mp hno
      obtain ⟨c, hc⟩ := hne.mul_right (m / n)
      by_cases hro : Odd (m % n)
      · have hmo : Odd m := by
          obtain ⟨b, hb⟩ := hro
          exact ⟨c + b, by omega⟩
        have hlo : n + 3 + m % n ≤ (squarePrismBishopGraph n m).indepNum := by
          rw [← card_placementEvenNKEvenMOdd hn hnm hne hmo hke]
          exact card_le_indepNum_of_isIndepSet
            (isIndepSet_placementEvenNKEvenMOdd hn hnm hne hmo hke)
        have hr0 : m % n ≠ 0 := by rintro h; rw [h] at hro; exact Nat.not_odd_zero hro
        simp only [hno, false_and, ↓reduceIte, hro, or_true, hr0] at hup hlo ⊢; omega
      · have hre : Even (m % n) := Nat.not_odd_iff_even.mp hro
        have hme : Even m := by
          obtain ⟨b, hb⟩ := hre
          exact ⟨c + b, by omega⟩
        have hupee := indepNum_squarePrismBishopGraph_le_even_even hn hm hne hme
        have hlo : n + m % n ≤ (squarePrismBishopGraph n m).indepNum := by
          rw [← card_placementEvenNEvenK hn hnm hne]
          exact card_le_indepNum_of_isIndepSet (isIndepSet_placementEvenNEvenK hn hnm hne hme hke)
        simp only [hko, ↓reduceIte] at hupee
        simp only [hno, hro, or_self, false_and, ↓reduceIte]; omega

/-- Quotient-remainder form (`m = k * n + r`, `1 ≤ k`, `r < n`) of the bishop independence number
$\beta_0(B^3_{n, n, k n + r})$. -/
theorem indepNum_squarePrismBishopGraph_mul_add_eq {n k r : ℕ} (hk : 1 ≤ k) (hr : r < n) :
    (squarePrismBishopGraph n (k * n + r)).indepNum =
      if Odd k then
        if Odd n ∧ r = 0 then 2 * n + 4
        else if Odd n ∨ Odd r then 2 * n + 3 - r
        else 2 * n - r
      else
        if Odd n ∧ r = 0 then n + 5
        else if Odd n ∨ Odd r then n + 3 + r
        else n + r := by
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have hnm : n ≤ k * n + r := by
    have : 1 * n ≤ k * n := Nat.mul_le_mul_right n hk
    omega
  have hdiv : (k * n + r) / n = k := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (k * n + r) % n = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simpa only [hdiv, hmod] using indepNum_squarePrismBishopGraph_eq hn hnm

/-- Periodicity of the bishop independence number under `m ↦ m + 4 * n` for `1 ≤ n ≤ m`. -/
theorem indepNum_squarePrismBishopGraph_add_four_mul {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (squarePrismBishopGraph n m).indepNum =
      (squarePrismBishopGraph n (m + 4 * n)).indepNum := by
  have hnm' : n ≤ m + 4 * n := hnm.trans (Nat.le_add_right m (4 * n))
  simp only [indepNum_squarePrismBishopGraph_eq hn hnm,
    indepNum_squarePrismBishopGraph_eq hn hnm',
    odd_div_add_four_mul hn, mod_add_four_mul]

/-! ### Verified Figure Benchmarks and Proof-Text Erratum Counterexample -/

/-- Exact bishop independence number for the `6 × 6 × 8` square prism (`k = 1`, `r = 2`): `10`. -/
theorem indepNum_squarePrismBishopGraph_six_eight :
    (squarePrismBishopGraph 6 8).indepNum = 10 := by
  rw [indepNum_squarePrismBishopGraph_eq (by decide) (by decide)]
  decide

/-- Exact bishop independence number for the `6 × 6 × 14` square prism (`k = 2`, `r = 2`): `8`. -/
theorem indepNum_squarePrismBishopGraph_six_fourteen :
    (squarePrismBishopGraph 6 14).indepNum = 8 := by
  rw [indepNum_squarePrismBishopGraph_eq (by decide) (by decide)]
  decide

/-- Exact bishop independence number for the `6 × 6 × 9` square prism (`k = 1`, `r = 3`): `12`. -/
theorem indepNum_squarePrismBishopGraph_six_nine :
    (squarePrismBishopGraph 6 9).indepNum = 12 := by
  rw [indepNum_squarePrismBishopGraph_eq (by decide) (by decide)]
  decide

/-- Exact bishop independence number for the `6 × 6 × 15` square prism (`k = 2`, `r = 3`): `12`. -/
theorem indepNum_squarePrismBishopGraph_six_fifteen :
    (squarePrismBishopGraph 6 15).indepNum = 12 := by
  rw [indepNum_squarePrismBishopGraph_eq (by decide) (by decide)]
  decide

/-- Exact bishop independence number for the `5 × 5 × 7` square prism (`k = 1`, `r = 2`): `11`. -/
theorem indepNum_squarePrismBishopGraph_five_seven :
    (squarePrismBishopGraph 5 7).indepNum = 11 := by
  rw [indepNum_squarePrismBishopGraph_eq (by decide) (by decide)]
  decide

/-- Exact bishop independence number for the `5 × 5 × 12` square prism (`k = 2`, `r = 2`): `10`. -/
theorem indepNum_squarePrismBishopGraph_five_twelve :
    (squarePrismBishopGraph 5 12).indepNum = 10 := by
  rw [indepNum_squarePrismBishopGraph_eq (by decide) (by decide)]
  decide

/-- Exact bishop independence number for the `2 × 2 × 7` square prism (`k = 3`, `r = 1`): `6`. -/
theorem indepNum_squarePrismBishopGraph_two_seven :
    (squarePrismBishopGraph 2 7).indepNum = 6 := by
  rw [indepNum_squarePrismBishopGraph_eq (by decide) (by decide)]
  decide

/-- Exact bishop independence number for the `2 × 2 × 9` square prism (`k = 4`, `r = 1`): `6`. -/
theorem indepNum_squarePrismBishopGraph_two_nine :
    (squarePrismBishopGraph 2 9).indepNum = 6 := by
  rw [indepNum_squarePrismBishopGraph_eq (by decide) (by decide)]
  decide

/-- Counterexample refuting the proof-text typo `"n - r for k even"` on the `6 × 6 × 14` square
prism (`k = 2`, `r = 2`): `(squarePrismBishopGraph 6 14).indepNum = 8`, whereas `6 - 14 % 6 = 4`
(the true cardinality `|\mathfrak{P}|` is `6 + 14 % 6 = 8`). -/
theorem not_indepNum_le_sub_mod_six_fourteen :
    ¬ (squarePrismBishopGraph 6 14).indepNum ≤ 6 - 14 % 6 := by
  rw [indepNum_squarePrismBishopGraph_six_fourteen]
  omega

end Papers.arxiv_2006_16014
