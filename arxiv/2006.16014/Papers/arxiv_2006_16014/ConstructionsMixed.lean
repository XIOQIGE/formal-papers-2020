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
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: math statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2006_16014.Defs
public import Papers.arxiv_2006_16014.RayDynamics
public import Papers.arxiv_2006_16014.DiagLabels
public import Papers.arxiv_2006_16014.Diagonals

/-!
# Mixed-Parity Independent Bishop Constructions on a Square Prism

Formalizes the two mixed-parity bishop constructions on an $n \times n \times m$ square prism
with $n$ even, $m$ odd, $1 \le n \le m$ ($r = m \bmod n$ odd, $1 \le r < n$) from Section 3 of
`arXiv:2006.16014v1` (`Ind_SqPrism_Pre_Sub.tex`, lines 159--186):
(lines 159--162) and  (lines 173--176).

## Main declarations

* `Papers.arxiv_2006_16014.literalPlacementEvenNOddMK`, `literalPlacementEvenNOddMKRight`,
  `literalPlacementEvenNKEvenMOdd`, `literalPlacementEvenNKEvenMOddRight`, and the $k = 3, 4$
  counterexamples `not_isIndepSet_literalPlacementEvenNOddMK_two_seven`,
  `not_isIndepSet_literalPlacementEvenNOddMKRight_two_seven`,
  `not_isIndepSet_literalPlacementEvenNOddMK_four_thirteen`,
  `not_isIndepSet_literalPlacementEvenNOddMKRight_four_thirteen`,
  `not_isIndepSet_literalPlacementEvenNKEvenMOdd_two_nine`,
  `not_isIndepSet_literalPlacementEvenNKEvenMOddRight_two_nine`,
  `not_isIndepSet_literalPlacementEvenNKEvenMOdd_four_seventeen`,
  `not_isIndepSet_literalPlacementEvenNKEvenMOddRight_four_seventeen`.
* `Papers.arxiv_2006_16014.placementEvenNOddMK`,
  `placementEvenNOddMK_eq_literal_of_mod_four_eq_one`, `card_placementEvenNOddMK`,
  `injOn_diagId_placementEvenNOddMK`, `isIndepSet_placementEvenNOddMK`: repaired odd-$k$ placement
  of size $2 n + 3 - r$ and independence.
* `Papers.arxiv_2006_16014.placementEvenNKEvenMOdd`,
  `placementEvenNKEvenMOdd_eq_literal_of_mod_four_eq_two`, `card_placementEvenNKEvenMOdd`,
  `injOn_diagId_placementEvenNKEvenMOdd`, `isIndepSet_placementEvenNKEvenMOdd`: repaired even-$k$
  placement of size $n + 3 + r$ and independence.

## Formalization Notes

Literally placing two bishops on each $n \times n$ face in the open-diagonal column closest to the
chosen $n \times m$ face is independent when $k = \lfloor m / n \rfloor \equiv 1 \pmod 4$
(odd $k$) or $k \equiv 2 \pmod 4$ (even $k$), but collides with a rectangular-face bishop when
$k \equiv 3 \pmod 4$ ($2 \times 2 \times 7$, $4 \times 4 \times 13$) or $k \equiv 0 \pmod 4$
($2 \times 2 \times 9$, $4 \times 4 \times 17$) under either column-end convention, because
increasing $m$ by $2 n$ rotates rays at the far square face by $180^\circ$. The sharp repair uses
the farther open-diagonal intersection column on `rightSq` when $k \equiv 3$ or $0 \pmod 4$.
-/

public section

namespace Papers.arxiv_2006_16014

/-! ### Arithmetic Helpers and Mixed-Parity Coordinates -/

private lemma odd_mod_of_even_odd {n m : ℕ} (hne : Even n) (hmo : Odd m) : Odd (m % n) := by
  have hdiv := Nat.div_add_mod m n; obtain ⟨a, ha⟩ := hne; obtain ⟨b, hb⟩ := hmo
  have hmul : n * (m / n) = 2 * (a * (m / n)) := by rw [ha, Nat.add_mul, Nat.two_mul]
  exact ⟨b - a * (m / n), by omega⟩

private lemma xp_lt {n m : ℕ} (hn : 1 ≤ n) : (n + m % n - 1) / 2 < n := by
  have := Nat.mod_lt m hn; omega

private lemma xm_lt {n m : ℕ} (_hn : 1 ≤ n) : (n - m % n - 1) / 2 < n := by omega

private lemma mixed_decomp {n m : ℕ} (hn : 1 ≤ n) (hne : Even n) (hmo : Odd m) :
    ∃ a c d : ℕ, 2 ≤ n ∧ 1 ≤ m % n ∧ m % n < n ∧ n = 2 * a ∧ m % n = 2 * c + 1 ∧
      m = 2 * d + 1 ∧ m = (m / n) * n + m % n ∧
      (n + m % n - 1) / 2 = a + c ∧ (n - m % n - 1) / 2 = a - c - 1 := by
  have hlt : m % n < n := Nat.mod_lt m hn
  have hm_eq : m = (m / n) * n + m % n := by rw [Nat.mul_comm]; exact (Nat.div_add_mod m n).symm
  obtain ⟨c, hc⟩ := odd_mod_of_even_odd hne hmo; obtain ⟨a, ha⟩ := hne; obtain ⟨d, hd⟩ := hmo
  exact ⟨a, c, d, by omega, by omega, hlt, by omega, hc, hd, hm_eq, by omega, by omega⟩

private lemma two_mul_add_mod_le_of_even {n m : ℕ} (hn : 1 ≤ n) (hke : Even (m / n))
    (hnm : n ≤ m) : 2 * n + m % n ≤ m := by
  have hpos : 1 ≤ m / n := (Nat.le_div_iff_mul_le hn).2 (by omega)
  obtain ⟨c, hc⟩ := hke; have hdiv := Nat.div_add_mod m n
  have hmul : 2 * n ≤ n * (m / n) := by
    rw [Nat.mul_comm 2 n]; exact Nat.mul_le_mul_left n (by omega)
  omega

private lemma mul_add_lt_four_aux {n q j : ℕ} (hq : q < 4) (hj : j < n) : q * n + j < 4 * n := by
  have := Nat.mul_le_mul_right n (show q ≤ 3 by omega); omega

private lemma nat_mul_add_mod_four_mul_aux {n : ℕ} (a : ℕ) {b : ℕ} (hb : b < n) :
    (a * n + b) % (4 * n) = (a % 4) * n + b := by
  have ha : a = a % 4 + 4 * (a / 4) := (Nat.mod_add_div a 4).symm
  have hexp : a * n + b = ((a % 4) * n + b) + (4 * n) * (a / 4) := by
    conv_lhs => rw [ha]
    rw [Nat.add_mul, Nat.mul_assoc 4 (a / 4) n, Nat.mul_comm (a / 4) n, ← Nat.mul_assoc]; omega
  rw [hexp, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (mul_add_lt_four_aux (Nat.mod_lt _ (by omega)) hb)]

private lemma int_mul_add_emod_four_mul_toNat_aux {n : ℕ} (a : ℤ) {b : ℕ} (hb : b < n) :
    ((a * (n : ℤ) + (b : ℤ)) % (4 * (n : ℤ))).toNat = (a % 4).toNat * n + b := by
  have ha0 : 0 ≤ a % 4 := Int.emod_nonneg a (by omega)
  set qa : ℕ := (a % 4).toNat
  have hqa_coe : (qa : ℤ) = a % 4 := Int.toNat_of_nonneg ha0
  have hqa_lt : qa < 4 := (Int.toNat_lt ha0).2 (Int.emod_lt_of_pos a (by omega))
  have ha : a = (qa : ℤ) + 4 * (a / 4) := by rw [hqa_coe]; exact (Int.emod_add_mul_ediv a 4).symm
  have hexp : a * (n : ℤ) + (b : ℤ) = ((qa * n + b : ℕ) : ℤ) + (4 * (n : ℤ)) * (a / 4) := by
    conv_lhs => rw [ha]
    rw [Int.add_mul, Int.mul_assoc 4 (a / 4) (n : ℤ), Int.mul_comm (a / 4) (n : ℤ)]
    push_cast; rw [← Int.mul_assoc]; omega
  rw [hexp, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast mul_add_lt_four_aux hqa_lt hb)]
  exact Int.toNat_natCast (qa * n + b)

private lemma diagId_rectByPerim {n m : ℕ} (hn : 1 ≤ n) (t : ℕ) (z : Fin m) (b : Bool) :
    diagId (rectByPerim hn t z, b) =
      if (decide (Odd (n + t + z.1)) == b) = true then
        diagLabelOfRay hn (((t : ℤ) - (z.1 : ℤ)) % (4 * (n : ℤ))).toNat
          ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))) true
      else diagLabelOfRay hn ((t + 1 + z.1) % (4 * n)) (Nat.mod_lt _ (by omega)) false := by
  rw [rectByPerim_def, diagId_rect]; dsimp only; set t' := t % (4 * n)
  have ht'_eq : t' / n * n + t' % n = t' := by rw [Nat.mul_comm]; exact Nat.div_add_mod t' n
  have hdiv : 4 * (n * (t / (4 * n))) + t' = t := by
    rw [← Nat.mul_assoc]; exact Nat.div_add_mod t (4 * n)
  have hodd : decide (Odd (n + t' + z.1)) = decide (Odd (n + t + z.1)) := by
    simp only [decide_eq_decide, Nat.odd_iff]; omega
  rw [ht'_eq, hodd]; split_ifs with h
  · apply diagLabelOfRay_congr _ rfl; congr 1
    have hZ : (t' : ℤ) + (4 * (n : ℤ)) * ((t / (4 * n) : ℕ) : ℤ) = (t : ℤ) := by
      have : t' + (4 * n) * (t / (4 * n)) = t := by rw [Nat.mul_assoc]; omega
      exact_mod_cast this
    rw [show (t : ℤ) - (z.1 : ℤ) =
        ((t' : ℤ) - (z.1 : ℤ)) + (4 * (n : ℤ)) * ((t / (4 * n) : ℕ) : ℤ) by omega,
      Int.add_mul_emod_self_left]
  · apply diagLabelOfRay_congr _ rfl
    rw [show t' + 1 + z.1 = t' + (1 + z.1) by omega, Nat.mod_add_mod]; congr 1; omega

private lemma diagLabelOfRay_true_aux {n m : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ m % n) (hrn : m % n < n)
    {q : ℕ} (hq : q < 4) :
    diagLabelOfRay (m := m) hn (q * n + (n - m % n))
        (mul_add_lt_four_aux hq (by omega)) true = .openAux ⟨q, hq⟩ := by
  rw [diagLabelOfRay_true_of_mod_ne_zero hn hq (by omega) (by omega)]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, rfl⟩)]

private lemma diagLabelOfRay_true_closedFirst {n m : ℕ} (hn : 1 ≤ n) {q j : ℕ} (hq : q < 4)
    (hj1 : 1 ≤ j) (hjlt : j + m % n < n) :
    diagLabelOfRay (m := m) hn (q * n + j) (mul_add_lt_four_aux hq (by omega)) true =
      .closedFirst ⟨if Odd (m / n) then q else q % 2, by split_ifs <;> omega⟩
        ⟨j - 1, by omega⟩ := by
  rw [diagLabelOfRay_true_of_mod_ne_zero hn hq hj1 (by omega)]; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true hjlt)]

private lemma diagLabelOfRay_true_closedSecond {n m : ℕ} (hn : 1 ≤ n) {q j : ℕ} (hq : q < 4)
    (hj1 : n - m % n < j) (hjn : j < n) :
    diagLabelOfRay (m := m) hn (q * n + j) (mul_add_lt_four_aux hq hjn) true =
      .closedSecond ⟨if Odd (m / n) then q % 2 else q, by split_ifs <;> omega⟩
        ⟨j - (n - m % n + 1), by omega⟩ := by
  rw [diagLabelOfRay_true_of_mod_ne_zero hn hq (by omega) hjn]; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    dite_eq_right_of_eq_false (eq_false (by omega))]

private lemma diagLabelOfRay_mod_mul_false_openBase {n m a : ℕ} (hn : 1 ≤ n) (hr : m % n ≠ 0)
    {v : ℕ} (hsum : v = a * n) :
    diagLabelOfRay (m := m) hn (v % (4 * n)) (Nat.mod_lt _ (by omega)) false =
      .openBase ⟨(((a % 4 : ℕ) : ℤ) - 2 * ((m / n : ℕ) : ℤ) - 2) % 4 |>.toNat,
        (Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))⟩ := by
  have hval : v % (4 * n) = (a % 4) * n := by
    rw [hsum]; simpa using nat_mul_add_mod_four_mul_aux a (b := 0) hn
  rw [diagLabelOfRay_congr (hn₂ := hn)
      (hv₂ := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) hn) hval rfl,
    diagLabelOfRay_mul_false hn ⟨a % 4, Nat.mod_lt _ (by decide)⟩]; simp [hr]

private lemma diagLabelOfRay_emod_mul_true_openBase {n m : ℕ} (hn : 1 ≤ n) (a : ℤ) {z : ℤ}
    (hexp : z = a * (n : ℤ)) :
    diagLabelOfRay (m := m) hn (z % (4 * (n : ℤ))).toNat
      ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))) true =
      .openBase ⟨(a % 4).toNat,
        (Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))⟩ := by
  have hval : (z % (4 * (n : ℤ))).toNat = (a % 4).toNat * n := by
    simpa [hexp] using int_mul_add_emod_four_mul_toNat_aux (n := n) a (b := 0) hn
  have hlt : (a % 4).toNat < 4 :=
    (Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))
  rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := Nat.mul_lt_mul_of_pos_right hlt hn) hval rfl,
    diagLabelOfRay_mul_true hn ⟨(a % 4).toNat, hlt⟩]

private lemma diagLabelOfRay_mod_false_aux {n m a : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ m % n)
    (hrn : m % n < n) {v : ℕ} (hsum : v = a * n + m % n) :
    diagLabelOfRay (m := m) hn (v % (4 * n)) (Nat.mod_lt _ (by omega)) false =
      .openAux ⟨(a + 1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  have hval : v % (4 * n) = (a % 4) * n + m % n := by
    rw [hsum]; exact nat_mul_add_mod_four_mul_aux a hrn
  rw [diagLabelOfRay_congr (hn₂ := hn)
      (hv₂ := mul_add_lt_four_aux (Nat.mod_lt _ (by decide)) hrn) hval rfl,
    diagLabelOfRay_false_of_mod_ne_zero hn (Nat.mod_lt _ (by decide)) hr1 hrn,
    diagLabelOfRay_true_aux hn hr1 hrn (Nat.mod_lt _ (by decide))]
  congr 1; apply Fin.ext; dsimp; omega

/-! ### Explicit `diagId` Evaluation on Square-Face Bishops -/

private lemma openBase_toNat_eq {n m b : ℕ} (hb : b < 4) {z : ℤ} (h : z % 4 = (b : ℤ)) :
    (DiagLabel.openBase ⟨(z % 4).toNat,
      (Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))⟩ :
        DiagLabel n m) = .openBase ⟨b, hb⟩ :=
  congrArg DiagLabel.openBase (Fin.ext (by dsimp; rw [h]; exact Int.toNat_natCast b))

private lemma diagId_leftSq_xp_xm {n m : ℕ} (hn : 1 ≤ n) (hne : Even n) (hmo : Odd m) (b : Bool) :
    diagId (PrismSquare.leftSq (m := m) ⟨(n + m % n - 1) / 2, xp_lt hn⟩
        ⟨(n - m % n - 1) / 2, xm_lt hn⟩, b) =
      if b = false then .openLeftNeg else .openAux 0 := by
  obtain ⟨a, c, _, hn2, hr1, hrn, ha, hc, _, _, hxp, hxm⟩ := mixed_decomp hn hne hmo
  have hodd : decide (Odd ((n + m % n - 1) / 2 + (n - m % n - 1) / 2)) = true := by
    simp only [decide_eq_true_eq, Nat.odd_iff]; omega
  rw [diagId_leftSq]; dsimp only; rw [hodd]
  cases b
  · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
    exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))
  · simp only [beq_self_eq_true, Bool.true_eq_false, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      dite_eq_left_of_eq_true (eq_true (by omega)),
      diagLabelOfRay_congr (hn₂ := hn)
        (hv₂ := mul_add_lt_four_aux (q := 0) (by decide) (by omega))
        (show n - ((n + m % n - 1) / 2 - (n - m % n - 1) / 2) = 0 * n + (n - m % n) by omega) rfl,
      diagLabelOfRay_true_aux hn hr1 hrn (by decide)]; rfl

private lemma diagId_leftSq_xp_xp {n m : ℕ} (hn : 1 ≤ n) (hne : Even n) (hmo : Odd m) (b : Bool) :
    diagId (PrismSquare.leftSq (m := m) ⟨(n + m % n - 1) / 2, xp_lt hn⟩
        ⟨(n + m % n - 1) / 2, xp_lt hn⟩, b) =
      if b = false then .openLeftPos else .openAux 1 := by
  obtain ⟨a, c, _, hn2, hr1, hrn, ha, hc, _, _, hxp, _⟩ := mixed_decomp hn hne hmo
  have hodd : decide (Odd ((n + m % n - 1) / 2 + (n + m % n - 1) / 2)) = false := by
    simp only [decide_eq_false_iff_not, Nat.odd_iff]; omega
  rw [diagId_leftSq]; dsimp only; rw [hodd]
  cases b
  · simp only [beq_self_eq_true, ↓reduceIte]
  · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)),
      diagLabelOfRay_congr (hn₂ := hn)
        (hv₂ := mul_add_lt_four_aux (q := 0) (by decide) (by omega))
        (show (n + m % n - 1) / 2 + (n + m % n - 1) / 2 + 1 - n = 0 * n + m % n by omega) rfl,
      diagLabelOfRay_false_of_mod_ne_zero hn (by decide) hr1 hrn,
      diagLabelOfRay_true_aux hn hr1 hrn (by decide)]; rfl

private lemma diagId_rightSq_xp_xm {n m : ℕ} (hn : 1 ≤ n) (hne : Even n) (hmo : Odd m)
    (b : Bool) :
    diagId (PrismSquare.rightSq (m := m) ⟨(n + m % n - 1) / 2, xp_lt hn⟩
        ⟨(n - m % n - 1) / 2, xm_lt hn⟩, b) =
      if b = false then .openBase ⟨((4 - (1 + m / n) % 4) % 4), Nat.mod_lt _ (by decide)⟩
      else .openRightNeg := by
  obtain ⟨a, c, d, hn2, hr1, hrn, ha, hc, hd, hm_eq, hxp, hxm⟩ := mixed_decomp hn hne hmo
  have hodd : decide (Odd ((n + m % n - 1) / 2 + (n - m % n - 1) / 2 + m)) = false := by
    simp only [decide_eq_false_iff_not, Nat.odd_iff]; omega
  rw [diagId_rightSq]; dsimp only; rw [hodd]
  cases b
  · simp only [beq_self_eq_true, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
      diagLabelOfRay_mod_mul_false_openBase (a := 1 + m / n) hn (by omega)
        (by rw [Nat.add_mul, Nat.one_mul]; omega)]
    exact openBase_toNat_eq (Nat.mod_lt _ (by decide)) (by omega)
  · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))

private lemma diagId_rightSq_xp_xp {n m : ℕ} (hn : 1 ≤ n) (hne : Even n) (hmo : Odd m)
    (b : Bool) :
    diagId (PrismSquare.rightSq (m := m) ⟨(n + m % n - 1) / 2, xp_lt hn⟩
        ⟨(n + m % n - 1) / 2, xp_lt hn⟩, b) =
      if b = false then .openBase ⟨((4 - (m / n) % 4) % 4), Nat.mod_lt _ (by decide)⟩
      else .openRightPos := by
  obtain ⟨a, c, d, hn2, hr1, hrn, ha, hc, hd, hm_eq, hxp, hxm⟩ := mixed_decomp hn hne hmo
  have hodd : decide (Odd ((n + m % n - 1) / 2 + (n + m % n - 1) / 2 + m)) = true := by
    simp only [decide_eq_true_eq, Nat.odd_iff]; omega
  rw [diagId_rightSq]; dsimp only; rw [hodd]
  cases b
  · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      diagLabelOfRay_emod_mul_true_openBase hn (-((m / n : ℕ) : ℤ))
        (by rw [show (n + m % n - 1) / 2 + (n + m % n - 1) / 2 + 1 - n = m % n by omega,
          Int.neg_mul]; omega)]
    exact openBase_toNat_eq (Nat.mod_lt _ (by decide)) (by omega)
  · simp only [beq_self_eq_true, Bool.true_eq_false, ↓reduceIte]

private lemma diagId_rightSq_xm_xm {n m : ℕ} (hn : 1 ≤ n) (hne : Even n) (hmo : Odd m)
    (b : Bool) :
    diagId (PrismSquare.rightSq (m := m) ⟨(n - m % n - 1) / 2, xm_lt hn⟩
        ⟨(n - m % n - 1) / 2, xm_lt hn⟩, b) =
      if b = false then .openBase ⟨((6 - (m / n) % 4) % 4), Nat.mod_lt _ (by decide)⟩
      else .openRightPos := by
  obtain ⟨a, c, d, hn2, hr1, hrn, ha, hc, hd, hm_eq, hxp, hxm⟩ := mixed_decomp hn hne hmo
  have hodd : decide (Odd ((n - m % n - 1) / 2 + (n - m % n - 1) / 2 + m)) = true := by
    simp only [decide_eq_true_eq, Nat.odd_iff]; omega
  rw [diagId_rightSq]; dsimp only; rw [hodd]
  cases b
  · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
      diagLabelOfRay_mod_mul_false_openBase (a := 4 + m / n) hn (by omega)
        (by rw [Nat.add_mul]; omega)]
    exact openBase_toNat_eq (Nat.mod_lt _ (by decide)) (by omega)
  · simp only [beq_self_eq_true, Bool.true_eq_false, ↓reduceIte]

private lemma diagId_rightSq_xm_xp {n m : ℕ} (hn : 1 ≤ n) (hne : Even n) (hmo : Odd m)
    (b : Bool) :
    diagId (PrismSquare.rightSq (m := m) ⟨(n - m % n - 1) / 2, xm_lt hn⟩
        ⟨(n + m % n - 1) / 2, xp_lt hn⟩, b) =
      if b = false then .openBase ⟨((5 - (m / n) % 4) % 4), Nat.mod_lt _ (by decide)⟩
      else .openRightNeg := by
  obtain ⟨a, c, d, hn2, hr1, hrn, ha, hc, hd, hm_eq, hxp, hxm⟩ := mixed_decomp hn hne hmo
  have hodd : decide (Odd ((n - m % n - 1) / 2 + (n + m % n - 1) / 2 + m)) = false := by
    simp only [decide_eq_false_iff_not, Nat.odd_iff]; omega
  rw [diagId_rightSq]; dsimp only; rw [hodd]
  cases b
  · simp only [beq_self_eq_true, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      diagLabelOfRay_emod_mul_true_openBase hn ((1 : ℤ) - ((m / n : ℕ) : ℤ))
        (by rw [show n + ((n + m % n - 1) / 2 - (n - m % n - 1) / 2) = n + m % n by omega,
          Int.sub_mul, Int.one_mul]; omega)]
    exact openBase_toNat_eq (Nat.mod_lt _ (by decide)) (by omega)
  · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))

private lemma diagId_leftSq_xp_interior {n m : ℕ} (hn : 1 ≤ n) (hne : Even n) (hmo : Odd m)
    {t : ℕ} (ht : t < m % n - 1) (b : Bool) :
    let hy : (n - m % n - 1) / 2 + 1 + t < n := by have := Nat.mod_lt m hn; omega
    diagId (PrismSquare.leftSq (m := m) ⟨(n + m % n - 1) / 2, xp_lt hn⟩
        ⟨(n - m % n - 1) / 2 + 1 + t, hy⟩, b) =
      if b = decide (Odd t) then .closedSecond ⟨0, by split_ifs <;> omega⟩ ⟨t, ht⟩
      else .closedSecond ⟨1, by split_ifs <;> omega⟩ ⟨m % n - 2 - t, by omega⟩ := by
  intro hy; obtain ⟨a, c, _, hn2, hr1, hrn, ha, hc, _, _, hxp, hxm⟩ := mixed_decomp hn hne hmo
  have hodd : decide (Odd ((n + m % n - 1) / 2 + ((n - m % n - 1) / 2 + 1 + t))) =
      decide (Odd t) := by
    rw [show (n + m % n - 1) / 2 + ((n - m % n - 1) / 2 + 1 + t) = n + t by omega]
    simp only [decide_eq_decide, Nat.odd_iff]; omega
  rw [diagId_leftSq]; dsimp only; rw [hodd]
  by_cases hb : b = decide (Odd t)
  · subst hb; simp only [beq_self_eq_true, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      dite_eq_left_of_eq_true (eq_true (by omega)),
      diagLabelOfRay_congr (hn₂ := hn)
        (hv₂ := mul_add_lt_four_aux (q := 0) (by decide) (by omega))
        (show n - ((n + m % n - 1) / 2 - ((n - m % n - 1) / 2 + 1 + t)) =
          0 * n + (n - m % n + 1 + t) by omega) rfl,
      diagLabelOfRay_true_closedSecond hn (by decide) (by omega) (by omega)]
    congr 1 <;> apply Fin.ext <;> dsimp <;> [split_ifs <;> rfl; omega]
  · simp only [beq_eq_false_iff_ne.mpr (Ne.symm hb), Bool.false_eq_true, ↓reduceIte,
      ite_eq_right_of_eq_false _ _ (eq_false hb)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)),
      diagLabelOfRay_congr (hn₂ := hn)
        (hv₂ := mul_add_lt_four_aux (q := 0) (by decide) (by omega))
        (show (n + m % n - 1) / 2 + ((n - m % n - 1) / 2 + 1 + t) + 1 - n =
          0 * n + (1 + t) by omega) rfl,
      diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) (by omega),
      diagLabelOfRay_true_closedSecond hn (by decide) (by omega) (by omega)]
    congr 1 <;> apply Fin.ext <;> dsimp <;> [split_ifs <;> rfl; omega]

private lemma diagId_leftSq_xm_interior {n m : ℕ} (hn : 1 ≤ n) (hne : Even n) (hmo : Odd m)
    (hke : Even (m / n)) {t : ℕ} (ht : t < m % n - 1) (b : Bool) :
    let hy : (n - m % n - 1) / 2 + 1 + t < n := by have := Nat.mod_lt m hn; omega
    have hno : ¬ Odd (m / n) := Nat.not_odd_iff_even.mpr hke
    diagId (PrismSquare.leftSq (m := m) ⟨(n - m % n - 1) / 2, xm_lt hn⟩
        ⟨(n - m % n - 1) / 2 + 1 + t, hy⟩, b) =
      if b = decide (Even t) then
        .closedSecond ⟨2, by rw [ite_eq_right_of_eq_false _ _ (eq_false hno)]; omega⟩
          ⟨m % n - 2 - t, by omega⟩
      else
        .closedSecond ⟨3, by rw [ite_eq_right_of_eq_false _ _ (eq_false hno)]; omega⟩
          ⟨t, ht⟩ := by
  intro hy hno; obtain ⟨a, c, _, hn2, hr1, hrn, ha, hc, _, _, hxp, hxm⟩ := mixed_decomp hn hne hmo
  have hodd : decide (Odd ((n - m % n - 1) / 2 + ((n - m % n - 1) / 2 + 1 + t))) =
      decide (Even t) := by
    rw [show (n - m % n - 1) / 2 + ((n - m % n - 1) / 2 + 1 + t) =
      2 * (a - c - 1) + 1 + t by omega]
    simp only [Nat.odd_iff, Nat.even_iff]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h] <;> omega
  rw [diagId_leftSq]; dsimp only; rw [hodd]
  by_cases hb : b = decide (Even t)
  · subst hb; simp only [beq_self_eq_true, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false (by omega)), diagLabelOfRay_congr (hn₂ := hn)
        (hv₂ := mul_add_lt_four_aux (q := 1) (by decide) (by omega))
        (show n + ((n - m % n - 1) / 2 + 1 + t - (n - m % n - 1) / 2) =
          1 * n + (1 + t) by omega) rfl,
      diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) (by omega),
      diagLabelOfRay_true_closedSecond hn (by decide) (by omega) (by omega)]
    congr 1 <;> apply Fin.ext <;> dsimp <;>
      [exact ite_eq_right_of_eq_false _ _ (eq_false hno); omega]
  · simp only [beq_eq_false_iff_ne.mpr (Ne.symm hb), Bool.false_eq_true, ↓reduceIte,
      ite_eq_right_of_eq_false _ _ (eq_false hb)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      dite_eq_left_of_eq_true (eq_true (by omega)), diagLabelOfRay_congr (hn₂ := hn)
        (hv₂ := mul_add_lt_four_aux (q := 3) (by decide) (by omega))
        (show 3 * n + (n - m % n - 1) / 2 + ((n - m % n - 1) / 2 + 1 + t) + 1 =
          3 * n + (n - m % n + 1 + t) by omega) rfl,
      diagLabelOfRay_true_closedSecond hn (by decide) (by omega) (by omega)]
    congr 1 <;> apply Fin.ext <;> dsimp <;>
      [exact ite_eq_right_of_eq_false _ _ (eq_false hno); omega]

/-! ### Literal Placements and Genuine-Carrier Counterexamples -/

private def mixedColBelt {n m : ℕ} (hn : 1 ≤ n) (cnt : ℕ) (z : Fin m) :
    Finset (PrismSquare n m) :=
  ((Finset.univ : Finset (Fin cnt)).image fun i ↦ rectByPerim hn (n / 2 + i.1) z) ∪
    ((Finset.univ : Finset (Fin cnt)).image fun i ↦ rectByPerim hn (4 * n + n / 2 - 1 - i.1) z)

private def mixedLeftInterior {n m : ℕ} (hn : 1 ≤ n) : Finset (PrismSquare n m) :=
  ((Finset.univ : Finset (Fin (m % n - 1))).image fun t ↦ .leftSq ⟨(n + m % n - 1) / 2, xp_lt hn⟩
      ⟨(n - m % n - 1) / 2 + 1 + t.1, by have := Nat.mod_lt m hn; have := t.2; omega⟩) ∪
    ((Finset.univ : Finset (Fin (m % n - 1))).image fun t ↦
      .leftSq ⟨(n - m % n - 1) / 2, xm_lt hn⟩
        ⟨(n - m % n - 1) / 2 + 1 + t.1, by have := Nat.mod_lt m hn; have := t.2; omega⟩)

/-- Literal bishop placement on an `n × n × m` square prism for even `n`, odd `m`, and odd
`m / n`, measuring the `(n + m % n + 1) / 2`-th column (`0`-indexed `(n + m % n - 1) / 2`) of
`rect 0` from the left end (`z = 0`), placing `(2 * n + 3 - m % n) / 2 - 2` bishops above and
below the row center, and placing two bishops in the open-diagonal intersection column closest to
`rect 0` on both `leftSq` and `rightSq`. -/
def literalPlacementEvenNOddMK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    Finset (PrismSquare n m) :=
  let xp : Fin n := ⟨(n + m % n - 1) / 2, xp_lt hn⟩
  let xm : Fin n := ⟨(n - m % n - 1) / 2, xm_lt hn⟩
  mixedColBelt hn ((2 * n + 3 - m % n) / 2 - 2) ⟨(n + m % n - 1) / 2, (xp_lt hn).trans_le hnm⟩ ∪
    ({.leftSq xp xm, .leftSq xp xp} ∪ {.rightSq xp xm, .rightSq xp xp})

/-- Right-end column variant of `literalPlacementEvenNOddMK`, measuring the
`(n + m % n + 1) / 2`-th column of `rect 0` from the right end (`z = m - 1`). -/
def literalPlacementEvenNOddMKRight {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    Finset (PrismSquare n m) :=
  let xp : Fin n := ⟨(n + m % n - 1) / 2, xp_lt hn⟩
  let xm : Fin n := ⟨(n - m % n - 1) / 2, xm_lt hn⟩
  mixedColBelt hn ((2 * n + 3 - m % n) / 2 - 2)
      ⟨m - 1 - (n + m % n - 1) / 2, by have := xp_lt (m := m) hn; omega⟩ ∪
    ({.leftSq xp xm, .leftSq xp xp} ∪ {.rightSq xp xm, .rightSq xp xp})

/-- Literal bishop placement on an `n × n × m` square prism for even `n`, odd `m`, and even
`m / n`, measuring the `(2 * n + m % n + 1) / 2`-th column (`0`-indexed
`(2 * n + m % n - 1) / 2`) of `rect 0` from the left end (`z = 0`), placing
`(n + 3 + m % n) / 2 - m % n - 1` bishops above and below the row center, placing two bishops in
the open-diagonal intersection column closest to `rect 0` on both `leftSq` and `rightSq`, and
placing `2 * (m % n - 1)` interior bishops between those rows across both open-diagonal
intersection columns of `leftSq`. -/
def literalPlacementEvenNKEvenMOdd {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hke : Even (m / n)) : Finset (PrismSquare n m) :=
  let xp : Fin n := ⟨(n + m % n - 1) / 2, xp_lt hn⟩
  let xm : Fin n := ⟨(n - m % n - 1) / 2, xm_lt hn⟩
  mixedColBelt hn ((n + 3 + m % n) / 2 - m % n - 1)
      ⟨(2 * n + m % n - 1) / 2, by have := two_mul_add_mod_le_of_even hn hke hnm; omega⟩ ∪
    ({.leftSq xp xm, .leftSq xp xp} ∪ {.rightSq xp xm, .rightSq xp xp}) ∪ mixedLeftInterior hn

/-- Right-end column variant of `literalPlacementEvenNKEvenMOdd`, measuring the
`(2 * n + m % n + 1) / 2`-th column of `rect 0` from the right end (`z = m - 1`). -/
def literalPlacementEvenNKEvenMOddRight {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hke : Even (m / n)) : Finset (PrismSquare n m) :=
  let xp : Fin n := ⟨(n + m % n - 1) / 2, xp_lt hn⟩
  let xm : Fin n := ⟨(n - m % n - 1) / 2, xm_lt hn⟩
  mixedColBelt hn ((n + 3 + m % n) / 2 - m % n - 1)
      ⟨m - 1 - (2 * n + m % n - 1) / 2, by have := two_mul_add_mod_le_of_even hn hke hnm; omega⟩ ∪
    ({.leftSq xp xm, .leftSq xp xp} ∪ {.rightSq xp xm, .rightSq xp xp}) ∪ mixedLeftInterior hn

private lemma not_isIndepSet_of_collision {n m : ℕ} (hm : 1 ≤ m) {S : Finset (PrismSquare n m)}
    (u v : PrismSquare n m) (b : Bool) (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v)
    (hid : diagId (u, b) = diagId (v, b)) :
    ¬ (squarePrismBishopGraph n m).IsIndepSet (S : Set (PrismSquare n m)) := by
  intro hS; obtain ⟨hf, ht⟩ := (isIndepSet_iff_diagId_injOn hm).mp hS
  cases b <;> [exact hne (hf hu hv hid); exact hne (ht hu hv hid)]

/-- On `2 × 2 × 7` (`k = 3`), `literalPlacementEvenNOddMK` collides (`.rect 0 1 1` and
`.rightSq 1 0` share `.openBase 0`). -/
theorem not_isIndepSet_literalPlacementEvenNOddMK_two_seven :
    ¬ (squarePrismBishopGraph 2 7).IsIndepSet
      (literalPlacementEvenNOddMK (n := 2) (m := 7) (by decide) (by decide) :
        Set (PrismSquare 2 7)) :=
  not_isIndepSet_of_collision (by decide) (.rect 0 1 1) (.rightSq 1 0) false
    (by decide) (by decide) (by decide) (by decide)

/-- On `2 × 2 × 7` (`k = 3`), `literalPlacementEvenNOddMKRight` collides (`.rect 0 1 5` and
`.leftSq 1 0` share `.openAux 0`). -/
theorem not_isIndepSet_literalPlacementEvenNOddMKRight_two_seven :
    ¬ (squarePrismBishopGraph 2 7).IsIndepSet
      (literalPlacementEvenNOddMKRight (n := 2) (m := 7) (by decide) (by decide) :
        Set (PrismSquare 2 7)) :=
  not_isIndepSet_of_collision (by decide) (.rect 0 1 5) (.leftSq 1 0) true
    (by decide) (by decide) (by decide) (by decide)

/-- On `4 × 4 × 13` (`k = 3`, interior intersection grid `{1, 2} × {1, 2}`),
`literalPlacementEvenNOddMK` collides (`.rect 0 2 2` and `.rightSq 2 1` share `.openBase 0`). -/
theorem not_isIndepSet_literalPlacementEvenNOddMK_four_thirteen :
    ¬ (squarePrismBishopGraph 4 13).IsIndepSet
      (literalPlacementEvenNOddMK (n := 4) (m := 13) (by decide) (by decide) :
        Set (PrismSquare 4 13)) :=
  not_isIndepSet_of_collision (by decide) (.rect 0 2 2) (.rightSq 2 1) false
    (by decide) (by decide) (by decide) (by decide)

/-- On `4 × 4 × 13` (`k = 3`), `literalPlacementEvenNOddMKRight` collides (`.rect 0 2 10` and
`.leftSq 2 1` share `.openAux 0`). -/
theorem not_isIndepSet_literalPlacementEvenNOddMKRight_four_thirteen :
    ¬ (squarePrismBishopGraph 4 13).IsIndepSet
      (literalPlacementEvenNOddMKRight (n := 4) (m := 13) (by decide) (by decide) :
        Set (PrismSquare 4 13)) :=
  not_isIndepSet_of_collision (by decide) (.rect 0 2 10) (.leftSq 2 1) true
    (by decide) (by decide) (by decide) (by decide)

/-- On `2 × 2 × 9` (`k = 4`), `literalPlacementEvenNKEvenMOdd` collides (`.rect 0 1 2` and
`.rightSq 1 1` share `.openBase 0`). -/
theorem not_isIndepSet_literalPlacementEvenNKEvenMOdd_two_nine :
    ¬ (squarePrismBishopGraph 2 9).IsIndepSet
      (literalPlacementEvenNKEvenMOdd (n := 2) (m := 9) (by decide) (by decide) (by decide) :
        Set (PrismSquare 2 9)) :=
  not_isIndepSet_of_collision (by decide) (.rect 0 1 2) (.rightSq 1 1) false
    (by decide) (by decide) (by decide) (by decide)

/-- On `2 × 2 × 9` (`k = 4`), `literalPlacementEvenNKEvenMOddRight` collides (`.rect 0 1 6` and
`.leftSq 1 1` share `.openAux 1`). -/
theorem not_isIndepSet_literalPlacementEvenNKEvenMOddRight_two_nine :
    ¬ (squarePrismBishopGraph 2 9).IsIndepSet
      (literalPlacementEvenNKEvenMOddRight (n := 2) (m := 9) (by decide) (by decide) (by decide) :
        Set (PrismSquare 2 9)) :=
  not_isIndepSet_of_collision (by decide) (.rect 0 1 6) (.leftSq 1 1) true
    (by decide) (by decide) (by decide) (by decide)

/-- On `4 × 4 × 17` (`k = 4`, interior intersection grid `{1, 2} × {1, 2}`),
`literalPlacementEvenNKEvenMOdd` collides (`.rect 0 3 4` and `.rightSq 2 2` share `.openBase 0`).
-/
theorem not_isIndepSet_literalPlacementEvenNKEvenMOdd_four_seventeen :
    ¬ (squarePrismBishopGraph 4 17).IsIndepSet
      (literalPlacementEvenNKEvenMOdd (n := 4) (m := 17) (by decide) (by decide) (by decide) :
        Set (PrismSquare 4 17)) :=
  not_isIndepSet_of_collision (by decide) (.rect 0 3 4) (.rightSq 2 2) false
    (by decide) (by decide) (by decide) (by decide)

/-- On `4 × 4 × 17` (`k = 4`), `literalPlacementEvenNKEvenMOddRight` collides (`.rect 0 3 12` and
`.leftSq 2 2` share `.openAux 1`). -/
theorem not_isIndepSet_literalPlacementEvenNKEvenMOddRight_four_seventeen :
    ¬ (squarePrismBishopGraph 4 17).IsIndepSet
      (literalPlacementEvenNKEvenMOddRight (n := 4) (m := 17) (by decide) (by decide)
        (by decide) : Set (PrismSquare 4 17)) :=
  not_isIndepSet_of_collision (by decide) (.rect 0 3 12) (.leftSq 2 2) true
    (by decide) (by decide) (by decide) (by decide)

/-! ### Repaired Odd-`k` Mixed-Parity Construction (`Even n`, `Odd m`, `Odd (m / n)`) -/

private def mixedSqPair {n m : ℕ} (hn : 1 ≤ n) (r : ℕ) : Finset (PrismSquare n m) :=
  let xp : Fin n := ⟨(n + m % n - 1) / 2, xp_lt hn⟩
  let xm : Fin n := ⟨(n - m % n - 1) / 2, xm_lt hn⟩
  {.leftSq xp xm, .leftSq xp xp} ∪ (if (m / n) % 4 = r then
    {.rightSq xp xm, .rightSq xp xp} else {.rightSq xm xm, .rightSq xm xp})

/-- Repaired independent bishop placement on an `n × n × m` square prism for even `n`, odd `m`,
and odd `m / n`. Agrees with `literalPlacementEvenNOddMK` when `(m / n) % 4 = 1`, and selects the
farther open-diagonal intersection column `x = (n - m % n - 1) / 2` on `rightSq` when
`(m / n) % 4 ≠ 1` (`(m / n) % 4 = 3`). -/
def placementEvenNOddMK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) : Finset (PrismSquare n m) :=
  mixedColBelt hn ((2 * n + 3 - m % n) / 2 - 2) ⟨(n + m % n - 1) / 2, (xp_lt hn).trans_le hnm⟩ ∪
    mixedSqPair hn 1

/-- When `(m / n) % 4 = 1`, `placementEvenNOddMK` coincides with `literalPlacementEvenNOddMK`. -/
theorem placementEvenNOddMK_eq_literal_of_mod_four_eq_one {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hmod : (m / n) % 4 = 1) :
    placementEvenNOddMK hn hnm = literalPlacementEvenNOddMK hn hnm := by
  simp only [placementEvenNOddMK, literalPlacementEvenNOddMK, mixedSqPair, hmod, ↓reduceIte]

private abbrev EvenNOddMKIdx (n m : ℕ) : Type :=
  Fin ((2 * n + 3 - m % n) / 2 - 2) ⊕ Fin ((2 * n + 3 - m % n) / 2 - 2) ⊕ Fin 4

private def mixedSqCorner {n m : ℕ} (hn : 1 ≤ n) (r : ℕ) : Fin 4 → PrismSquare n m
  | ⟨0, _⟩ => .leftSq ⟨(n + m % n - 1) / 2, xp_lt hn⟩ ⟨(n - m % n - 1) / 2, xm_lt hn⟩
  | ⟨1, _⟩ => .leftSq ⟨(n + m % n - 1) / 2, xp_lt hn⟩ ⟨(n + m % n - 1) / 2, xp_lt hn⟩
  | ⟨2, _⟩ => if (m / n) % 4 = r then
      .rightSq ⟨(n + m % n - 1) / 2, xp_lt hn⟩ ⟨(n - m % n - 1) / 2, xm_lt hn⟩
    else .rightSq ⟨(n - m % n - 1) / 2, xm_lt hn⟩ ⟨(n - m % n - 1) / 2, xm_lt hn⟩
  | ⟨3, _⟩ => if (m / n) % 4 = r then
      .rightSq ⟨(n + m % n - 1) / 2, xp_lt hn⟩ ⟨(n + m % n - 1) / 2, xp_lt hn⟩
    else .rightSq ⟨(n - m % n - 1) / 2, xm_lt hn⟩ ⟨(n + m % n - 1) / 2, xp_lt hn⟩

private lemma diagId_mixedSqCorner {n m r : ℕ} (hn : 1 ≤ n) (hne : Even n) (hmo : Odd m)
    (hr : r = 1 ∨ r = 2) (hpar : (m / n) % 2 = r % 2) (q : Fin 4) (b : Bool) :
    diagId (mixedSqCorner (m := m) hn r q, b) =
      match q with
      | ⟨0, _⟩ => if b = false then .openLeftNeg else .openAux 0
      | ⟨1, _⟩ => if b = false then .openLeftPos else .openAux 1
      | ⟨2, _⟩ => if (m / n) % 4 = r then
          if b = false then .openBase ⟨3 - r, by omega⟩ else .openRightNeg
        else if b = false then .openBase ⟨4 - r, by omega⟩ else .openRightPos
      | ⟨3, _⟩ => if (m / n) % 4 = r then
          if b = false then .openBase ⟨4 - r, by omega⟩ else .openRightPos
        else if b = false then .openBase ⟨3 - r, by omega⟩ else .openRightNeg := by
  rcases q with ⟨_ | _ | _ | _ | q, hq⟩
  · exact diagId_leftSq_xp_xm hn hne hmo b
  · exact diagId_leftSq_xp_xp hn hne hmo b
  · by_cases heq : (m / n) % 4 = r <;> simp only [mixedSqCorner, heq, ↓reduceIte] <;>
      [rw [diagId_rightSq_xp_xm hn hne hmo b]; rw [diagId_rightSq_xm_xm hn hne hmo b]] <;>
      (cases b <;> [exact congrArg DiagLabel.openBase (Fin.ext (by dsimp; omega)); rfl])
  · by_cases heq : (m / n) % 4 = r <;> simp only [mixedSqCorner, heq, ↓reduceIte] <;>
      [rw [diagId_rightSq_xp_xp hn hne hmo b]; rw [diagId_rightSq_xm_xp hn hne hmo b]] <;>
      (cases b <;> [exact congrArg DiagLabel.openBase (Fin.ext (by dsimp; omega)); rfl])
  · omega

private def evenNOddMKMap {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    EvenNOddMKIdx n m → PrismSquare n m
  | .inl i => rectByPerim hn (n / 2 + i.1) ⟨(n + m % n - 1) / 2, (xp_lt hn).trans_le hnm⟩
  | .inr (.inl i) =>
      rectByPerim hn (4 * n + n / 2 - 1 - i.1) ⟨(n + m % n - 1) / 2, (xp_lt hn).trans_le hnm⟩
  | .inr (.inr q) => mixedSqCorner hn 1 q

private lemma mem_mixedSqPair_iff {n m r : ℕ} (hn : 1 ≤ n) (s : PrismSquare n m) :
    s ∈ mixedSqPair hn r ↔ ∃ q : Fin 4, mixedSqCorner hn r q = s := by
  simp only [mixedSqPair, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl | rfl) | hR)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, by
      split_ifs at hR with h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hR <;>
        rcases hR with rfl | rfl <;>
        [exact ⟨2, by simp [mixedSqCorner, h]⟩; exact ⟨3, by simp [mixedSqCorner, h]⟩;
         exact ⟨2, by simp [mixedSqCorner, h]⟩; exact ⟨3, by simp [mixedSqCorner, h]⟩]]
  · rintro ⟨⟨_ | _ | _ | _ | q, hq⟩, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · right; dsimp only [mixedSqCorner]; split_ifs <;> simp
    · right; dsimp only [mixedSqCorner]; split_ifs <;> simp
    · omega

private lemma placementEvenNOddMK_eq_image {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    placementEvenNOddMK hn hnm = Finset.univ.image (evenNOddMKMap hn hnm) := by
  ext s; simp only [placementEvenNOddMK, mixedColBelt, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, mem_mixedSqPair_iff]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨q, rfl⟩)
    exacts [⟨.inl i, rfl⟩, ⟨.inr (.inl i), rfl⟩, ⟨.inr (.inr q), rfl⟩]
  · rintro ⟨i | i | q, rfl⟩
    exacts [Or.inl (Or.inl ⟨i, rfl⟩), Or.inl (Or.inr ⟨i, rfl⟩), Or.inr ⟨q, rfl⟩]

private lemma decide_odd_not_of_mod2 {x y : ℕ} (h : x % 2 ≠ y % 2) :
    decide (Odd x) = !decide (Odd y) := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    [omega; simp [Nat.odd_iff, hx, hy]; simp [Nat.odd_iff, hx, hy]; omega]

private lemma beq_true_ite {α : Type*} {d b : Bool} {x y : α} (h : b = d) :
    (if (d == b) = true then x else y) = x := by subst h; simp

private lemma beq_false_ite {α : Type*} {d b : Bool} {x y : α} (h : b ≠ d) :
    (if (d == b) = true then x else y) = y := by cases d <;> cases b <;> simp_all

private lemma not_beq_true_ite {α : Type*} {d b : Bool} {x y : α} (h : b ≠ d) :
    (if ((!d) == b) = true then x else y) = x := by cases d <;> cases b <;> simp_all

private lemma not_beq_false_ite {α : Type*} {d b : Bool} {x y : α} (h : b = d) :
    (if ((!d) == b) = true then x else y) = y := by subst h; cases b <;> simp

private lemma oddMK_sec {n m i : ℕ} (hne : Even n) (hmo : Odd m) (hi : i < (m % n - 1) / 2) :
    (m % n - 1) / 2 + i < m % n - 1 ∧ (m % n - 1) / 2 - 1 - i < m % n - 1 := by
  obtain ⟨k, hk⟩ := odd_mod_of_even_odd hne hmo; omega

private lemma oddMK_fst {n m : ℕ} (hn : 1 ≤ n) (hne : Even n) (hmo : Odd m)
    (i : Fin ((2 * n + 3 - m % n) / 2 - 2)) (h1 : ¬ i.1 < (m % n - 1) / 2)
    (h2 : ¬ i.1 = (m % n - 1) / 2) :
    i.1 - (m % n - 1) / 2 - 1 < n - 1 - m % n ∧
      (2 * n + 3 - m % n) / 2 - 2 - 1 - i.1 < n - 1 - m % n := by
  obtain ⟨a, c, _, _, _, _, ha, hc, _, _, _, _⟩ := mixed_decomp hn hne hmo; have := i.2; omega

private lemma ray_true_openAux {n m : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ m % n) (hrn : m % n < n)
    (q : ℕ) (hq : q < 4) {v : ℤ} (hmod : (v % (4 * (n : ℤ))).toNat = q * n + (n - m % n)) :
    diagLabelOfRay (m := m) hn (v % (4 * (n : ℤ))).toNat
        ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))) true =
      .openAux ⟨q, hq⟩ := by
  rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four_aux hq (by omega)) hmod rfl,
    diagLabelOfRay_true_aux hn hr1 hrn hq]

private lemma ray_true_closedFirst {n m : ℕ} (hn : 1 ≤ n) (q j : ℕ) (hq : q < 4) (hj1 : 1 ≤ j)
    (hjlt : j + m % n < n) {v : ℤ} (hmod : (v % (4 * (n : ℤ))).toNat = q * n + j)
    {q' j' : ℕ} {hq'b : q' < if Odd (m / n) then 4 else 2} {hj'b : j' < n - 1 - m % n}
    (hq' : q' = if Odd (m / n) then q else q % 2) (hj' : j' = j - 1) :
    diagLabelOfRay (m := m) hn (v % (4 * (n : ℤ))).toNat
        ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))) true =
      .closedFirst ⟨q', hq'b⟩ ⟨j', hj'b⟩ := by
  rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four_aux hq (by omega)) hmod rfl,
    diagLabelOfRay_true_closedFirst hn hq hj1 hjlt]
  congr 1 <;> apply Fin.ext <;> [exact hq'.symm; exact hj'.symm]

private lemma ray_true_closedSecond {n m : ℕ} (hn : 1 ≤ n) (q j : ℕ) (hq : q < 4)
    (hj1 : n - m % n < j) (hjn : j < n) {v : ℤ}
    (hmod : (v % (4 * (n : ℤ))).toNat = q * n + j) {q' j' : ℕ}
    {hq'b : q' < if Odd (m / n) then 2 else 4} {hj'b : j' < m % n - 1}
    (hq' : q' = if Odd (m / n) then q % 2 else q) (hj' : j' = j - (n - m % n + 1)) :
    diagLabelOfRay (m := m) hn (v % (4 * (n : ℤ))).toNat
        ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).2 (Int.emod_lt_of_pos _ (by omega))) true =
      .closedSecond ⟨q', hq'b⟩ ⟨j', hj'b⟩ := by
  rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four_aux hq hjn) hmod rfl,
    diagLabelOfRay_true_closedSecond hn hq hj1 hjn]
  congr 1 <;> apply Fin.ext <;> [exact hq'.symm; exact hj'.symm]

private lemma ray_false_closedFirst {n m : ℕ} (hn : 1 ≤ n) (q j v : ℕ) (hq : q < 4) (hj1 : 1 ≤ j)
    (hjn : j < n) (hsum : v % (4 * n) = q * n + j) (hjn' : (n - j) + m % n < n)
    {q' j' : ℕ} {hq'b : q' < if Odd (m / n) then 4 else 2} {hj'b : j' < n - 1 - m % n}
    (hq' : q' = if Odd (m / n) then (q + 1) % 4 else ((q + 1) % 4) % 2) (hj' : j' = n - j - 1) :
    diagLabelOfRay (m := m) hn (v % (4 * n)) (Nat.mod_lt _ (by omega)) false =
      .closedFirst ⟨q', hq'b⟩ ⟨j', hj'b⟩ := by
  rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four_aux hq hjn) hsum rfl,
    diagLabelOfRay_false_of_mod_ne_zero hn hq hj1 hjn,
    diagLabelOfRay_true_closedFirst hn (Nat.mod_lt _ (by decide)) (by omega) hjn']
  congr 1 <;> apply Fin.ext <;> [exact hq'.symm; exact hj'.symm]

private lemma ray_false_closedSecond {n m : ℕ} (hn : 1 ≤ n) (q j v : ℕ) (hq : q < 4) (hj1 : 1 ≤ j)
    (hjn : j < n) (hsum : v % (4 * n) = q * n + j) (hj1' : n - m % n < n - j)
    {q' j' : ℕ} {hq'b : q' < if Odd (m / n) then 2 else 4} {hj'b : j' < m % n - 1}
    (hq' : q' = if Odd (m / n) then ((q + 1) % 4) % 2 else (q + 1) % 4)
    (hj' : j' = n - j - (n - m % n + 1)) :
    diagLabelOfRay (m := m) hn (v % (4 * n)) (Nat.mod_lt _ (by omega)) false =
      .closedSecond ⟨q', hq'b⟩ ⟨j', hj'b⟩ := by
  rw [diagLabelOfRay_congr (hn₂ := hn) (hv₂ := mul_add_lt_four_aux hq hjn) hsum rfl,
    diagLabelOfRay_false_of_mod_ne_zero hn hq hj1 hjn,
    diagLabelOfRay_true_closedSecond hn (Nat.mod_lt _ (by decide)) hj1' (by omega)]
  congr 1 <;> apply Fin.ext <;> [exact hq'.symm; exact hj'.symm]

private lemma diagId_oddMK_above {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hmo : Odd m) (hko : Odd (m / n)) (i : Fin ((2 * n + 3 - m % n) / 2 - 2)) (b : Bool) :
    let c₀ := (m % n - 1) / 2; let M := (2 * n + 3 - m % n) / 2 - 2
    diagId (evenNOddMKMap hn hnm (.inl i), b) =
      if hic : i.1 < c₀ then
        if b = decide (Odd (i.1 + c₀)) then
          .closedSecond ⟨1, by simp [hko]⟩ ⟨c₀ + i.1, (oddMK_sec hne hmo hic).1⟩
        else .closedSecond ⟨0, by simp [hko]⟩ ⟨c₀ - 1 - i.1, (oddMK_sec hne hmo hic).2⟩
      else if hieq : i.1 = c₀ then if b = false then .openBase 0 else .openAux 2
      else if b = decide (Odd (i.1 + c₀)) then
        .closedFirst ⟨0, by simp [hko]⟩ ⟨i.1 - c₀ - 1, (oddMK_fst hn hne hmo i hic hieq).1⟩
      else .closedFirst ⟨2, by simp [hko]⟩
        ⟨M - 1 - i.1, (oddMK_fst hn hne hmo i hic hieq).2⟩ := by
  obtain ⟨a, c, _, hn2, hr1, hrn, ha, hc, _, _, hxp, _⟩ := mixed_decomp hn hne hmo
  let c₀ := (m % n - 1) / 2; have hc_eq : c₀ = c := by dsimp [c₀]; omega
  have hi_lt : i.1 < 2 * a - c - 1 := by have := i.2; omega
  dsimp only [evenNOddMKMap]; rw [diagId_rectByPerim]; dsimp only
  have hodd : decide (Odd (n + (n / 2 + i.1) + (n + m % n - 1) / 2)) =
      decide (Odd (i.1 + c₀)) := by simp only [decide_eq_decide, Nat.odd_iff]; omega
  rw [hodd]
  by_cases hb : b = decide (Odd (i.1 + c₀))
  · rw [beq_true_ite hb]
    by_cases hic : i.1 < c₀
    · rw [dite_eq_left_of_eq_true (eq_true hic), ite_eq_left_of_eq_true _ _ (eq_true hb)]
      apply ray_true_closedSecond hn 3 (n - (c - i.1)) (by decide) (by omega) (by omega)
        (by rw [show ((n / 2 + i.1 : ℕ) : ℤ) - (((n + m % n - 1) / 2 : ℕ) : ℤ) =
          (-1 : ℤ) * (n : ℤ) + ((n - (c - i.1) : ℕ) : ℤ) by omega]
            exact int_mul_add_emod_four_mul_toNat_aux (-1) (by omega))
        (by simp [hko]) (by omega)
    · rw [dite_eq_right_of_eq_false (eq_false hic)]
      by_cases hieq : i.1 = c₀
      · rw [dite_eq_left_of_eq_true (eq_true hieq),
          ite_eq_left_of_eq_true _ _ (eq_true (by rw [hb, hieq]; simp [Nat.odd_iff]; omega))]
        exact diagLabelOfRay_emod_mul_true_openBase hn 0 (by omega)
      · rw [dite_eq_right_of_eq_false (eq_false hieq), ite_eq_left_of_eq_true _ _ (eq_true hb)]
        apply ray_true_closedFirst hn 0 (i.1 - c) (by decide) (by omega) (by omega)
          (by rw [show ((n / 2 + i.1 : ℕ) : ℤ) - (((n + m % n - 1) / 2 : ℕ) : ℤ) =
            (0 : ℤ) * (n : ℤ) + ((i.1 - c : ℕ) : ℤ) by omega]
              exact int_mul_add_emod_four_mul_toNat_aux 0 (by omega))
          (by simp [hko]) (by omega)
  · rw [beq_false_ite hb]
    have hval : (n / 2 + i.1 + 1 + (n + m % n - 1) / 2) % (4 * n) = 1 * n + (i.1 + c + 1) := by
      rw [show n / 2 + i.1 + 1 + (n + m % n - 1) / 2 = 1 * n + (i.1 + c + 1) by omega]
      exact nat_mul_add_mod_four_mul_aux 1 (by omega)
    by_cases hic : i.1 < c₀
    · rw [dite_eq_left_of_eq_true (eq_true hic), ite_eq_right_of_eq_false _ _ (eq_false hb)]
      apply ray_false_closedSecond hn 1 (i.1 + c + 1) _ (by decide) (by omega) (by omega) hval
        (by omega) <;> [simp [hko]; omega]
    · rw [dite_eq_right_of_eq_false (eq_false hic)]
      by_cases hieq : i.1 = c₀
      · rw [dite_eq_left_of_eq_true (eq_true hieq),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦
            hb (by subst h; simp [hieq, Nat.odd_iff]; omega))]
        exact diagLabelOfRay_mod_false_aux (a := 1) hn hr1 hrn (by omega)
      · rw [dite_eq_right_of_eq_false (eq_false hieq), ite_eq_right_of_eq_false _ _ (eq_false hb)]
        apply ray_false_closedFirst hn 1 (i.1 + c + 1) _ (by decide) (by omega) (by omega) hval
          (by omega) <;> [simp [hko]; omega]

private lemma diagId_oddMK_below {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hmo : Odd m) (hko : Odd (m / n)) (i : Fin ((2 * n + 3 - m % n) / 2 - 2)) (b : Bool) :
    let c₀ := (m % n - 1) / 2; let M := (2 * n + 3 - m % n) / 2 - 2
    diagId (evenNOddMKMap hn hnm (.inr (.inl i)), b) =
      if hic : i.1 < c₀ then
        if b = decide (Odd (i.1 + c₀)) then
          .closedSecond ⟨0, by simp [hko]⟩ ⟨c₀ + i.1, (oddMK_sec hne hmo hic).1⟩
        else .closedSecond ⟨1, by simp [hko]⟩ ⟨c₀ - 1 - i.1, (oddMK_sec hne hmo hic).2⟩
      else if hieq : i.1 = c₀ then if b = false then .openBase 1 else .openAux 3
      else if b = decide (Odd (i.1 + c₀)) then
        .closedFirst ⟨1, by simp [hko]⟩ ⟨i.1 - c₀ - 1, (oddMK_fst hn hne hmo i hic hieq).1⟩
      else .closedFirst ⟨3, by simp [hko]⟩
        ⟨M - 1 - i.1, (oddMK_fst hn hne hmo i hic hieq).2⟩ := by
  obtain ⟨a, c, _, hn2, hr1, hrn, ha, hc, _, _, hxp, _⟩ := mixed_decomp hn hne hmo
  let c₀ := (m % n - 1) / 2; have hc_eq : c₀ = c := by dsimp [c₀]; omega
  have hi_lt : i.1 < 2 * a - c - 1 := by have := i.2; omega
  dsimp only [evenNOddMKMap]; rw [diagId_rectByPerim]; dsimp only
  have hodd : decide (Odd (n + (4 * n + n / 2 - 1 - i.1) + (n + m % n - 1) / 2)) =
      !decide (Odd (i.1 + c₀)) := decide_odd_not_of_mod2 (by omega)
  rw [hodd]
  by_cases hb : b = decide (Odd (i.1 + c₀))
  · rw [not_beq_false_ite hb]
    by_cases hic : i.1 < c₀
    · rw [dite_eq_left_of_eq_true (eq_true hic), ite_eq_left_of_eq_true _ _ (eq_true hb)]
      apply ray_false_closedSecond hn 1 (c - i.1) _ (by decide) (by omega) (by omega)
        (by rw [show 4 * n + n / 2 - 1 - i.1 + 1 + (n + m % n - 1) / 2 =
              5 * n + (c - i.1) by omega]; exact nat_mul_add_mod_four_mul_aux 5 (by omega))
        (by omega) (by simp [hko]) (by omega)
    · rw [dite_eq_right_of_eq_false (eq_false hic)]
      by_cases hieq : i.1 = c₀
      · rw [dite_eq_left_of_eq_true (eq_true hieq),
          ite_eq_left_of_eq_true _ _ (eq_true (by rw [hb, hieq]; simp [Nat.odd_iff]; omega)),
          diagLabelOfRay_mod_mul_false_openBase (a := 5) hn (by omega) (by omega)]
        obtain ⟨s, hs⟩ := hko
        exact openBase_toNat_eq (b := 1) (by decide) (by rw [hs]; push_cast; omega)
      · rw [dite_eq_right_of_eq_false (eq_false hieq), ite_eq_left_of_eq_true _ _ (eq_true hb)]
        apply ray_false_closedFirst hn 0 (n - (i.1 - c)) _ (by decide) (by omega) (by omega)
          (by rw [show 4 * n + n / 2 - 1 - i.1 + 1 + (n + m % n - 1) / 2 =
                4 * n + (n - (i.1 - c)) by omega]
              exact nat_mul_add_mod_four_mul_aux 4 (by omega))
          (by omega) (by simp [hko]) (by omega)
  · rw [not_beq_true_ite hb]
    have hval : ((((4 * n + n / 2 - 1 - i.1 : ℕ) : ℤ) - (((n + m % n - 1) / 2 : ℕ) : ℤ)) %
        (4 * (n : ℤ))).toNat = 3 * n + (n - (i.1 + c + 1)) := by
      rw [show ((4 * n + n / 2 - 1 - i.1 : ℕ) : ℤ) - (((n + m % n - 1) / 2 : ℕ) : ℤ) =
          (3 : ℤ) * (n : ℤ) + ((n - (i.1 + c + 1) : ℕ) : ℤ) by omega]
      exact int_mul_add_emod_four_mul_toNat_aux 3 (by omega)
    by_cases hic : i.1 < c₀
    · rw [dite_eq_left_of_eq_true (eq_true hic), ite_eq_right_of_eq_false _ _ (eq_false hb)]
      apply ray_true_closedSecond hn 3 (n - (i.1 + c + 1)) (by decide) (by omega) (by omega)
        hval <;> [simp [hko]; omega]
    · rw [dite_eq_right_of_eq_false (eq_false hic)]
      by_cases hieq : i.1 = c₀
      · rw [dite_eq_left_of_eq_true (eq_true hieq),
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦
            hb (by subst h; simp [hieq, Nat.odd_iff]; omega))]
        exact ray_true_openAux hn hr1 hrn 3 (by decide) (hval.trans (by omega))
      · rw [dite_eq_right_of_eq_false (eq_false hieq), ite_eq_right_of_eq_false _ _ (eq_false hb)]
        apply ray_true_closedFirst hn 3 (n - (i.1 + c + 1)) (by decide) (by omega) (by omega)
          hval <;> [simp [hko]; omega]

private def oddMKCode {n m : ℕ} : EvenNOddMKIdx n m → ℕ × ℕ
  | .inl i => (0, i.1) | .inr (.inl i) => (1, i.1) | .inr (.inr q) => (2, q.1)

private lemma oddMKCode_injective {n m : ℕ} :
    Function.Injective (oddMKCode (n := n) (m := m)) := by
  rintro (i₁ | i₁ | q₁) (i₂ | i₂ | q₂) h <;>
    simp only [oddMKCode, Prod.mk.injEq] at h <;> first | omega | rw [Fin.ext h.2]

private def oddMKDecode (n m : ℕ) : DiagLabel n m → ℕ × ℕ :=
  let c := (m % n - 1) / 2; let M := (2 * n + 3 - m % n) / 2 - 2
  let h1 := decide ((m / n) % 4 = 1)
  fun
  | .openLeftNeg => (2, 0) | .openLeftPos => (2, 1)
  | .openRightNeg => (2, if h1 then 2 else 3) | .openRightPos => (2, if h1 then 3 else 2)
  | .openBase q => if q.1 = 0 then (0, c) else if q.1 = 1 then (1, c)
      else if q.1 = 2 then (2, if h1 then 2 else 3) else (2, if h1 then 3 else 2)
  | .openAux q => if q.1 = 0 then (2, 0) else if q.1 = 1 then (2, 1)
      else if q.1 = 2 then (0, c) else (1, c)
  | .closedFirst q u => if q.1 = 0 then (0, u.1 + c + 1) else if q.1 = 2 then (0, M - 1 - u.1)
      else if q.1 = 1 then (1, u.1 + c + 1) else (1, M - 1 - u.1)
  | .closedSecond q u => if c ≤ u.1 then (if q.1 = 1 then 0 else 1, u.1 - c)
      else (if q.1 = 0 then 0 else 1, c - 1 - u.1)

private lemma oddMKDecode_eq {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n) (hmo : Odd m)
    (hko : Odd (m / n)) (b : Bool) (x : EvenNOddMKIdx n m) :
    oddMKDecode n m (diagId (evenNOddMKMap hn hnm x, b)) = oddMKCode x := by
  obtain ⟨a, c, _, _, _, _, ha, hc, _, _, _, _⟩ := mixed_decomp hn hne hmo
  rcases x with i | i | q
  · rw [diagId_oddMK_above hn hnm hne hmo hko i b]; have := i.2
    split_ifs <;> dsimp [oddMKDecode, oddMKCode] <;> try split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  · rw [diagId_oddMK_below hn hnm hne hmo hko i b]; have := i.2
    split_ifs <;> dsimp [oddMKDecode, oddMKCode] <;> try split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  · dsimp only [evenNOddMKMap, oddMKCode]
    rw [diagId_mixedSqCorner hn hne hmo (Or.inl rfl) (Nat.odd_iff.mp hko) q b]
    rcases q with ⟨_ | _ | _ | _ | q, hq⟩ <;> [skip; skip; skip; skip; omega] <;>
      by_cases h1 : (m / n) % 4 = 1 <;> cases b <;> simp [oddMKDecode, h1]

private lemma injective_diagId_evenNOddMKMap {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hmo : Odd m) (hko : Odd (m / n)) (b : Bool) :
    Function.Injective (fun x ↦ diagId (evenNOddMKMap hn hnm x, b)) :=
  fun x y hxy ↦ oddMKCode_injective <| (oddMKDecode_eq hn hnm hne hmo hko b x).symm.trans <|
    (congrArg (oddMKDecode n m) hxy).trans (oddMKDecode_eq hn hnm hne hmo hko b y)

/-- Exact cardinality of `placementEvenNOddMK`: for even `n`, odd `m`, `1 ≤ n ≤ m`, and odd
`m / n`, the repaired placement contains `2 * n + 3 - m % n` bishops. -/
theorem card_placementEvenNOddMK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hmo : Odd m) (hko : Odd (m / n)) :
    (placementEvenNOddMK hn hnm).card = 2 * n + 3 - m % n := by
  obtain ⟨a, c, _, _, _, _, ha, hc, _, _, _, _⟩ := mixed_decomp hn hne hmo
  have hfinj : Function.Injective (evenNOddMKMap hn hnm) := fun x y h ↦
    injective_diagId_evenNOddMKMap hn hnm hne hmo hko false
      (congrArg (fun s ↦ diagId (s, false)) h)
  rw [placementEvenNOddMK_eq_image, Finset.card_image_of_injective _ hfinj, Finset.card_univ]
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- On `placementEvenNOddMK`, the canonical diagonal label projection `s ↦ diagId (s, b)` is
injective for both vertex parities `b : Bool`. -/
theorem injOn_diagId_placementEvenNOddMK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hmo : Odd m) (hko : Odd (m / n)) (b : Bool) :
    Set.InjOn (fun s ↦ diagId (s, b)) (placementEvenNOddMK hn hnm : Set (PrismSquare n m)) := by
  intro s₁ hs₁ s₂ hs₂ h
  rw [Finset.mem_coe, placementEvenNOddMK_eq_image, Finset.mem_image] at hs₁ hs₂
  obtain ⟨x, _, rfl⟩ := hs₁; obtain ⟨y, _, rfl⟩ := hs₂
  exact congrArg (evenNOddMKMap hn hnm) (injective_diagId_evenNOddMKMap hn hnm hne hmo hko b h)

/-- The repaired placement `placementEvenNOddMK` is an independent set of bishops in
`squarePrismBishopGraph n m`. -/
theorem isIndepSet_placementEvenNOddMK {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hmo : Odd m) (hko : Odd (m / n)) :
    (squarePrismBishopGraph n m).IsIndepSet
      (placementEvenNOddMK hn hnm : Set (PrismSquare n m)) :=
  isIndepSet_of_diagId_injOn (hn.trans hnm)
    (injOn_diagId_placementEvenNOddMK hn hnm hne hmo hko false)
    (injOn_diagId_placementEvenNOddMK hn hnm hne hmo hko true)

/-! ### Repaired Even-`k` Mixed-Parity Construction (`Even n`, `Odd m`, `Even (m / n)`) -/

/-- Repaired independent bishop placement on an `n × n × m` square prism for even `n`, odd `m`,
and even `m / n`. Agrees with `literalPlacementEvenNKEvenMOdd` when `(m / n) % 4 = 2`, and selects
the farther open-diagonal intersection column `x = (n - m % n - 1) / 2` on `rightSq` when
`(m / n) % 4 ≠ 2` (`(m / n) % 4 = 0`). -/
def placementEvenNKEvenMOdd {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hke : Even (m / n)) :
    Finset (PrismSquare n m) :=
  mixedColBelt hn ((n + 3 + m % n) / 2 - m % n - 1)
      ⟨(2 * n + m % n - 1) / 2, by have := two_mul_add_mod_le_of_even hn hke hnm; omega⟩ ∪
    mixedSqPair hn 2 ∪ mixedLeftInterior hn

/-- When `(m / n) % 4 = 2`, `placementEvenNKEvenMOdd` coincides with
`literalPlacementEvenNKEvenMOdd`. -/
theorem placementEvenNKEvenMOdd_eq_literal_of_mod_four_eq_two {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hke : Even (m / n)) (hmod : (m / n) % 4 = 2) :
    placementEvenNKEvenMOdd hn hnm hke = literalPlacementEvenNKEvenMOdd hn hnm hke := by
  simp only [placementEvenNKEvenMOdd, literalPlacementEvenNKEvenMOdd, mixedSqPair, hmod,
    ↓reduceIte]

private abbrev EvenNKEvenMOddIdx (n m : ℕ) : Type :=
  Fin ((n + 3 + m % n) / 2 - m % n - 1) ⊕ Fin ((n + 3 + m % n) / 2 - m % n - 1) ⊕ Fin 4 ⊕
    Fin (m % n - 1) ⊕ Fin (m % n - 1)

private def evenNKEvenMOddMap {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hke : Even (m / n)) :
    EvenNKEvenMOddIdx n m → PrismSquare n m
  | .inl i => rectByPerim hn (n / 2 + i.1)
      ⟨(2 * n + m % n - 1) / 2, by have := two_mul_add_mod_le_of_even hn hke hnm; omega⟩
  | .inr (.inl i) => rectByPerim hn (4 * n + n / 2 - 1 - i.1)
      ⟨(2 * n + m % n - 1) / 2, by have := two_mul_add_mod_le_of_even hn hke hnm; omega⟩
  | .inr (.inr (.inl q)) => mixedSqCorner hn 2 q
  | .inr (.inr (.inr (.inl t))) => .leftSq ⟨(n + m % n - 1) / 2, xp_lt hn⟩
      ⟨(n - m % n - 1) / 2 + 1 + t.1, by have := Nat.mod_lt m hn; have := t.2; omega⟩
  | .inr (.inr (.inr (.inr t))) => .leftSq ⟨(n - m % n - 1) / 2, xm_lt hn⟩
      ⟨(n - m % n - 1) / 2 + 1 + t.1, by have := Nat.mod_lt m hn; have := t.2; omega⟩

private lemma placementEvenNKEvenMOdd_eq_image {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hke : Even (m / n)) :
    placementEvenNKEvenMOdd hn hnm hke = Finset.univ.image (evenNKEvenMOddMap hn hnm hke) := by
  ext s; simp only [placementEvenNKEvenMOdd, mixedColBelt, mixedLeftInterior, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, true_and, mem_mixedSqPair_iff]
  constructor
  · rintro (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨q, rfl⟩) | (⟨t, rfl⟩ | ⟨t, rfl⟩))
    exacts [⟨.inl i, rfl⟩, ⟨.inr (.inl i), rfl⟩, ⟨.inr (.inr (.inl q)), rfl⟩,
      ⟨.inr (.inr (.inr (.inl t))), rfl⟩, ⟨.inr (.inr (.inr (.inr t))), rfl⟩]
  · rintro ⟨i | i | q | t | t, rfl⟩
    exacts [Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)), Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)),
      Or.inl (Or.inr ⟨q, rfl⟩), Or.inr (Or.inl ⟨t, rfl⟩), Or.inr (Or.inr ⟨t, rfl⟩)]

private lemma evenK_fst {n m : ℕ} (hn : 1 ≤ n) (hne : Even n) (hmo : Odd m)
    (i : Fin ((n + 3 + m % n) / 2 - m % n - 1))
    (hil : ¬ i.1 + 1 = (n + 3 + m % n) / 2 - m % n - 1) :
    (n + 3 + m % n) / 2 - m % n - 1 - 1 + i.1 < n - 1 - m % n ∧
      (n + 3 + m % n) / 2 - m % n - 1 - 2 - i.1 < n - 1 - m % n := by
  obtain ⟨a, c, _, _, _, _, ha, hc, _, _, _, _⟩ := mixed_decomp hn hne hmo; have := i.2; omega

private lemma diagId_evenK_above {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hmo : Odd m) (hke : Even (m / n)) (i : Fin ((n + 3 + m % n) / 2 - m % n - 1)) (b : Bool) :
    let M' := (n + 3 + m % n) / 2 - m % n - 1; let p := n / 2 + i.1 + (m % n - 1) / 2
    have hno : ¬ Odd (m / n) := Nat.not_odd_iff_even.mpr hke
    diagId (evenNKEvenMOddMap hn hnm hke (.inl i), b) =
      if hil : i.1 + 1 = M' then if b = false then .openBase 0 else .openAux 3
      else if b = decide (Odd p) then
        .closedFirst ⟨1, by simp [hno]⟩ ⟨M' - 1 + i.1, (evenK_fst hn hne hmo i hil).1⟩
      else .closedFirst ⟨0, by simp [hno]⟩ ⟨M' - 2 - i.1, (evenK_fst hn hne hmo i hil).2⟩ := by
  obtain ⟨a, c, _, hn2, hr1, hrn, ha, hc, _, _, _, _⟩ := mixed_decomp hn hne hmo
  let M' := (n + 3 + m % n) / 2 - m % n - 1; let p := n / 2 + i.1 + (m % n - 1) / 2
  have hM'_eq : M' = a - c := by dsimp [M']; omega
  have hp_eq : p = a + i.1 + c := by dsimp [p]; omega
  have hi_lt : i.1 < a - c := by have := i.2; omega
  have hno : ¬ Odd (m / n) := Nat.not_odd_iff_even.mpr hke
  dsimp only [evenNKEvenMOddMap]; rw [diagId_rectByPerim]; dsimp only
  have hodd : decide (Odd (n + (n / 2 + i.1) + (2 * n + m % n - 1) / 2)) = decide (Odd p) := by
    simp only [decide_eq_decide, Nat.odd_iff]; omega
  rw [hodd]
  by_cases hil : i.1 + 1 = M'
  · rw [dite_eq_left_of_eq_true (eq_true hil)]
    have hp_odd : decide (Odd p) = true := by simp only [decide_eq_true_eq, Nat.odd_iff]; omega
    rw [hp_odd]; cases b
    · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
      rw [diagLabelOfRay_mod_mul_false_openBase (a := 2) hn (by omega) (by omega)]
      obtain ⟨s, hs⟩ := hke
      exact openBase_toNat_eq (b := 0) (by decide) (by rw [hs]; push_cast; omega)
    · simp only [beq_self_eq_true, Bool.true_eq_false, ↓reduceIte]
      refine ray_true_openAux hn hr1 hrn 3 (by decide) ?_
      rw [show ((n / 2 + i.1 : ℕ) : ℤ) - (((2 * n + m % n - 1) / 2 : ℕ) : ℤ) =
          (-1 : ℤ) * (n : ℤ) + ((n - m % n : ℕ) : ℤ) by omega]
      exact int_mul_add_emod_four_mul_toNat_aux (-1) (by omega)
  · rw [dite_eq_right_of_eq_false (eq_false hil)]
    by_cases hb : b = decide (Odd p)
    · rw [beq_true_ite hb, ite_eq_left_of_eq_true _ _ (eq_true hb)]
      apply ray_true_closedFirst hn 3 (a - c + i.1) (by decide) (by omega) (by omega)
        (by rw [show ((n / 2 + i.1 : ℕ) : ℤ) - (((2 * n + m % n - 1) / 2 : ℕ) : ℤ) =
              (-1 : ℤ) * (n : ℤ) + ((a - c + i.1 : ℕ) : ℤ) by omega]
            exact int_mul_add_emod_four_mul_toNat_aux (-1) (by omega)) (by simp [hno]) (by omega)
    · rw [beq_false_ite hb, ite_eq_right_of_eq_false _ _ (eq_false hb)]
      apply ray_false_closedFirst hn 1 (a + c + 1 + i.1) _ (by decide) (by omega) (by omega)
        (by rw [show n / 2 + i.1 + 1 + (2 * n + m % n - 1) / 2 =
              1 * n + (a + c + 1 + i.1) by omega]
            exact nat_mul_add_mod_four_mul_aux 1 (by omega)) (by omega) (by simp [hno]) (by omega)

private lemma diagId_evenK_below {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hmo : Odd m) (hke : Even (m / n)) (i : Fin ((n + 3 + m % n) / 2 - m % n - 1)) (b : Bool) :
    let M' := (n + 3 + m % n) / 2 - m % n - 1; let p := n / 2 + i.1 + (m % n - 1) / 2
    have hno : ¬ Odd (m / n) := Nat.not_odd_iff_even.mpr hke
    diagId (evenNKEvenMOddMap hn hnm hke (.inr (.inl i)), b) =
      if hil : i.1 + 1 = M' then if b = false then .openBase 3 else .openAux 2
      else if b = decide (Odd p) then
        .closedFirst ⟨0, by simp [hno]⟩ ⟨M' - 1 + i.1, (evenK_fst hn hne hmo i hil).1⟩
      else .closedFirst ⟨1, by simp [hno]⟩ ⟨M' - 2 - i.1, (evenK_fst hn hne hmo i hil).2⟩ := by
  obtain ⟨a, c, _, hn2, hr1, hrn, ha, hc, _, _, _, _⟩ := mixed_decomp hn hne hmo
  let M' := (n + 3 + m % n) / 2 - m % n - 1; let p := n / 2 + i.1 + (m % n - 1) / 2
  have hM'_eq : M' = a - c := by dsimp [M']; omega
  have hp_eq : p = a + i.1 + c := by dsimp [p]; omega
  have hi_lt : i.1 < a - c := by have := i.2; omega
  have hno : ¬ Odd (m / n) := Nat.not_odd_iff_even.mpr hke
  dsimp only [evenNKEvenMOddMap]; rw [diagId_rectByPerim]; dsimp only
  have hodd : decide (Odd (n + (4 * n + n / 2 - 1 - i.1) + (2 * n + m % n - 1) / 2)) =
      !decide (Odd p) := decide_odd_not_of_mod2 (by omega)
  rw [hodd]
  by_cases hil : i.1 + 1 = M'
  · rw [dite_eq_left_of_eq_true (eq_true hil)]
    have hp_odd : decide (Odd p) = true := by simp only [decide_eq_true_eq, Nat.odd_iff]; omega
    rw [hp_odd]; cases b
    · simp only [Bool.not_true, beq_self_eq_true, ↓reduceIte]
      exact diagLabelOfRay_emod_mul_true_openBase hn 3 (by omega)
    · simp only [Bool.not_true, Bool.false_beq, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte]
      exact diagLabelOfRay_mod_false_aux (a := 5) hn hr1 hrn (by omega)
  · rw [dite_eq_right_of_eq_false (eq_false hil)]
    by_cases hb : b = decide (Odd p)
    · rw [not_beq_false_ite hb, ite_eq_left_of_eq_true _ _ (eq_true hb)]
      apply ray_false_closedFirst hn 1 (a + c - i.1) _ (by decide) (by omega) (by omega)
        (by rw [show 4 * n + n / 2 - 1 - i.1 + 1 + (2 * n + m % n - 1) / 2 =
              5 * n + (a + c - i.1) by omega]; exact nat_mul_add_mod_four_mul_aux 5 (by omega))
        (by omega) (by simp [hno]) (by omega)
    · rw [not_beq_true_ite hb, ite_eq_right_of_eq_false _ _ (eq_false hb)]
      apply ray_true_closedFirst hn 3 (a - c - 1 - i.1) (by decide) (by omega) (by omega)
        (by rw [show ((4 * n + n / 2 - 1 - i.1 : ℕ) : ℤ) - (((2 * n + m % n - 1) / 2 : ℕ) : ℤ) =
              (3 : ℤ) * (n : ℤ) + ((a - c - 1 - i.1 : ℕ) : ℤ) by omega]
            exact int_mul_add_emod_four_mul_toNat_aux 3 (by omega)) (by simp [hno]) (by omega)

private def evenKCode {n m : ℕ} : EvenNKEvenMOddIdx n m → ℕ × ℕ
  | .inl i => (0, i.1) | .inr (.inl i) => (1, i.1) | .inr (.inr (.inl q)) => (2, q.1)
  | .inr (.inr (.inr (.inl t))) => (3, t.1) | .inr (.inr (.inr (.inr t))) => (4, t.1)

private lemma evenKCode_injective {n m : ℕ} :
    Function.Injective (evenKCode (n := n) (m := m)) := by
  rintro (i₁ | i₁ | q₁ | t₁ | t₁) (i₂ | i₂ | q₂ | t₂ | t₂) h <;>
    simp only [evenKCode, Prod.mk.injEq] at h <;> first | omega | rw [Fin.ext h.2]

private def evenKDecode (n m : ℕ) : DiagLabel n m → ℕ × ℕ :=
  let M' := (n + 3 + m % n) / 2 - m % n - 1; let h2 := decide ((m / n) % 4 = 2)
  fun
  | .openLeftNeg => (2, 0) | .openLeftPos => (2, 1)
  | .openRightNeg => (2, if h2 then 2 else 3) | .openRightPos => (2, if h2 then 3 else 2)
  | .openBase q => if q.1 = 0 then (0, M' - 1) else if q.1 = 3 then (1, M' - 1)
      else if q.1 = 1 then (2, if h2 then 2 else 3) else (2, if h2 then 3 else 2)
  | .openAux q => if q.1 = 0 then (2, 0) else if q.1 = 1 then (2, 1)
      else if q.1 = 3 then (0, M' - 1) else (1, M' - 1)
  | .closedFirst q u => if M' - 1 ≤ u.1 then (if q.1 = 1 then 0 else 1, u.1 - (M' - 1))
      else (if q.1 = 0 then 0 else 1, M' - 2 - u.1)
  | .closedSecond q u => if q.1 = 0 then (3, u.1) else if q.1 = 1 then (3, m % n - 2 - u.1)
      else if q.1 = 2 then (4, m % n - 2 - u.1) else (4, u.1)

private lemma evenKDecode_eq {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n) (hmo : Odd m)
    (hke : Even (m / n)) (b : Bool) (x : EvenNKEvenMOddIdx n m) :
    evenKDecode n m (diagId (evenNKEvenMOddMap hn hnm hke x, b)) = evenKCode x := by
  obtain ⟨a, c, _, _, _, _, ha, hc, _, _, _, _⟩ := mixed_decomp hn hne hmo
  rcases x with i | i | q | t | t
  · rw [diagId_evenK_above hn hnm hne hmo hke i b]; have := i.2
    split_ifs <;> dsimp [evenKDecode, evenKCode] <;> try split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  · rw [diagId_evenK_below hn hnm hne hmo hke i b]; have := i.2
    split_ifs <;> dsimp [evenKDecode, evenKCode] <;> try split_ifs
    all_goals exact Prod.ext (by omega) (by omega)
  · dsimp only [evenNKEvenMOddMap, evenKCode]
    rw [diagId_mixedSqCorner hn hne hmo (Or.inr rfl) (Nat.even_iff.mp hke) q b]
    rcases q with ⟨_ | _ | _ | _ | q, hq⟩ <;> [skip; skip; skip; skip; omega] <;>
      by_cases h2 : (m / n) % 4 = 2 <;> cases b <;> simp [evenKDecode, h2]
  · dsimp only [evenNKEvenMOddMap, evenKCode]; rw [diagId_leftSq_xp_interior hn hne hmo t.2 b]
    have := t.2; split_ifs <;> dsimp [evenKDecode] <;> exact Prod.ext (by omega) (by omega)
  · dsimp only [evenNKEvenMOddMap, evenKCode]; rw [diagId_leftSq_xm_interior hn hne hmo hke t.2 b]
    have := t.2; split_ifs <;> dsimp [evenKDecode] <;> exact Prod.ext (by omega) (by omega)

private lemma injective_diagId_evenNKEvenMOddMap {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hne : Even n) (hmo : Odd m) (hke : Even (m / n)) (b : Bool) :
    Function.Injective (fun x ↦ diagId (evenNKEvenMOddMap hn hnm hke x, b)) :=
  fun x y hxy ↦ evenKCode_injective <| (evenKDecode_eq hn hnm hne hmo hke b x).symm.trans <|
    (congrArg (evenKDecode n m) hxy).trans (evenKDecode_eq hn hnm hne hmo hke b y)

/-- Exact cardinality of `placementEvenNKEvenMOdd`: for even `n`, odd `m`, `1 ≤ n ≤ m`, and even
`m / n`, the repaired placement contains `n + 3 + m % n` bishops. -/
theorem card_placementEvenNKEvenMOdd {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hmo : Odd m) (hke : Even (m / n)) :
    (placementEvenNKEvenMOdd hn hnm hke).card = n + 3 + m % n := by
  obtain ⟨a, c, _, _, _, _, ha, hc, _, _, _, _⟩ := mixed_decomp hn hne hmo
  have hfinj : Function.Injective (evenNKEvenMOddMap hn hnm hke) := fun x y h ↦
    injective_diagId_evenNKEvenMOddMap hn hnm hne hmo hke false
      (congrArg (fun s ↦ diagId (s, false)) h)
  rw [placementEvenNKEvenMOdd_eq_image, Finset.card_image_of_injective _ hfinj, Finset.card_univ]
  simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- On `placementEvenNKEvenMOdd`, the canonical diagonal label projection `s ↦ diagId (s, b)` is
injective for both vertex parities `b : Bool`. -/
theorem injOn_diagId_placementEvenNKEvenMOdd {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hmo : Odd m) (hke : Even (m / n)) (b : Bool) :
    Set.InjOn (fun s ↦ diagId (s, b))
      (placementEvenNKEvenMOdd hn hnm hke : Set (PrismSquare n m)) := by
  intro s₁ hs₁ s₂ hs₂ h
  rw [Finset.mem_coe, placementEvenNKEvenMOdd_eq_image, Finset.mem_image] at hs₁ hs₂
  obtain ⟨x, _, rfl⟩ := hs₁; obtain ⟨y, _, rfl⟩ := hs₂
  exact congrArg (evenNKEvenMOddMap hn hnm hke)
    (injective_diagId_evenNKEvenMOddMap hn hnm hne hmo hke b h)

/-- The repaired placement `placementEvenNKEvenMOdd` is an independent set of bishops in
`squarePrismBishopGraph n m`. -/
theorem isIndepSet_placementEvenNKEvenMOdd {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hne : Even n)
    (hmo : Odd m) (hke : Even (m / n)) :
    (squarePrismBishopGraph n m).IsIndepSet
      (placementEvenNKEvenMOdd hn hnm hke : Set (PrismSquare n m)) :=
  isIndepSet_of_diagId_injOn (hn.trans hnm)
    (injOn_diagId_placementEvenNKEvenMOdd hn hnm hne hmo hke false)
    (injOn_diagId_placementEvenNKEvenMOdd hn hnm hne hmo hke true)

end Papers.arxiv_2006_16014
