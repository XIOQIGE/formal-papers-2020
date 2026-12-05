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
public import Papers.arxiv_2006_16014.Diagonals
public import Papers.arxiv_2006_16014.OddBelt

/-!
# Odd-Dimension, Odd-Quotient Independent Bishop Placement

This module constructs the independent bishop placement `placementOddNK` on the surface of an
$n \times n \times m$ square prism for $n$ odd, $k = m / n$ odd, and $n \le m$, placing $2 n + 4$
bishops when $m \bmod n = 0$ and $2 n + 3 - (m \bmod n)$ bishops when $0 < m \bmod n < n$. We
establish the exact cardinality, injectivity of `s ↦ diagId (s, b)` for both parities `b : Bool`,
and independence in `squarePrismBishopGraph n m` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_16014.placementOddNK`: explicit bishop placement `Finset (PrismSquare n m)`
  for `Odd n`, `Odd (m / n)`, and `n ≤ m`.
* `Papers.arxiv_2006_16014.card_placementOddNK`: exact cardinality `2 * n + 4` when `m % n = 0`
  and `2 * n + 3 - m % n` when `0 < m % n`.
* `Papers.arxiv_2006_16014.injOn_diagId_placementOddNK`: injectivity of `s ↦ diagId (s, b)` on
  `placementOddNK` for each `b : Bool`.
* `Papers.arxiv_2006_16014.isIndepSet_placementOddNK`: independence of `placementOddNK` in
  `squarePrismBishopGraph n m`.

## Source correspondence

Formalizes  in Section 3 of `arXiv:2006.16014v1`
(`Ind_SqPrism_Pre_Sub.tex`, lines 187--190): `placementOddNK`, `card_placementOddNK`,
`injOn_diagId_placementOddNK`, `isIndepSet_placementOddNK`.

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

private lemma m_eq_div_mul_add_mod (n m : ℕ) : m = (m / n) * n + m % n := by
  rw [Nat.mul_comm]; exact (Nat.div_add_mod m n).symm

private lemma emod4_toNat_lt (z : ℤ) : (z % 4).toNat < 4 :=
  (Int.toNat_lt (Int.emod_nonneg z (by omega))).2 (Int.emod_lt_of_pos z (by omega))

private lemma emod4_toNat_ne_of_diff {a b : ℤ} (h : (b - a) % 4 = 2) :
    (a % 4).toNat ≠ (b % 4).toNat := by
  have h1 : ((a % 4).toNat : ℤ) = a % 4 := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have h2 : ((b % 4).toNat : ℤ) = b % 4 := Int.toNat_of_nonneg (Int.emod_nonneg b (by omega))
  omega

/-! ### `diagId` Evaluations for `Odd n` and `Odd (m / n)` -/

private lemma diagId_rightV_n {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m)
    (hr0 : m % n = 0) (b : Bool) :
    diagId (rightV (m := m) hno (n : ℤ), b) =
      (if b then .openAux ⟨(1 + m / n) % 4, Nat.mod_lt _ (by omega)⟩
       else .openBase ⟨((2 - ((m / n : ℕ) : ℤ)) % 4).toNat, emod4_toNat_lt _⟩) ∧
    diagId (rightV (m := m) hno (-(n : ℤ)), b) =
      (if b then .openAux ⟨(3 + m / n) % 4, Nat.mod_lt _ (by omega)⟩
       else .openBase ⟨((4 - ((m / n : ℕ) : ℤ)) % 4).toNat, emod4_toNat_lt _⟩) := by
  have hc := odd_center_eq hno; have hn : 1 ≤ n := one_le_of_odd hno
  set c := (n - 1) / 2; set k := m / n
  have hm : m = k * n := by have := m_eq_div_mul_add_mod n m; dsimp [k]; omega
  have hmo : Odd m := by rw [hm]; exact hko.mul hno
  obtain ⟨tm, htm⟩ := hmo
  refine ⟨?_, ?_⟩
  · have hR : rightV (m := m) hno (n : ℤ) = .rect 1 ⟨c, by omega⟩ ⟨m - (n - c), by omega⟩ :=
      rightV_of_gt_pos hno (by omega) (by omega)
    rw [hR, diagId_rect]; dsimp only
    have h1 : (1 : Fin 4).1 = 1 := rfl; rw [h1]
    have hpar : decide (Odd (n + (1 * n + c) + (m - (n - c)))) = false := by
      simp only [decide_eq_false_iff_not, Nat.odd_iff]; omega
    rw [hpar]
    cases b
    · simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      apply diagLabelOfRay_int_mul_true hn (2 - (k : ℤ))
      congr 2; rw [hm]; push_cast; rw [Int.sub_mul]; omega
    · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply diagLabelOfRay_nat_mul_false_r0 hn hr0 (1 + k)
      congr 1; rw [hm, Nat.add_mul, Nat.one_mul]; omega
  · have hR : rightV (m := m) hno (-(n : ℤ)) = .rect 3 ⟨c, by omega⟩ ⟨m - (n - c), by omega⟩ :=
      rightV_of_gt_neg hno (by omega) (by omega)
    rw [hR, diagId_rect]; dsimp only
    have h3 : (3 : Fin 4).1 = 3 := rfl; rw [h3]
    have hpar : decide (Odd (n + (3 * n + c) + (m - (n - c)))) = false := by
      simp only [decide_eq_false_iff_not, Nat.odd_iff]; omega
    rw [hpar]
    cases b
    · simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      apply diagLabelOfRay_int_mul_true hn (4 - (k : ℤ))
      congr 2; rw [hm]; push_cast; rw [Int.sub_mul]; omega
    · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply diagLabelOfRay_nat_mul_false_r0 hn hr0 (3 + k)
      congr 1; rw [hm, Nat.add_mul]; omega

private lemma diagId_rightV_r {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m)
    (hr : 0 < m % n) (b : Bool) :
    diagId (rightV (m := m) hno ((m % n : ℕ) : ℤ), b) =
      (if b then .openBase ⟨((1 - ((m / n : ℕ) : ℤ)) % 4).toNat, emod4_toNat_lt _⟩
       else .openBase ⟨((-((m / n : ℕ) : ℤ)) % 4).toNat, emod4_toNat_lt _⟩) ∧
    diagId (rightV (m := m) hno (-((m % n : ℕ) : ℤ)), b) =
      (if b then .openBase ⟨((3 - ((m / n : ℕ) : ℤ)) % 4).toNat, emod4_toNat_lt _⟩
       else .openBase ⟨((2 - ((m / n : ℕ) : ℤ)) % 4).toNat, emod4_toNat_lt _⟩) := by
  have hc := odd_center_eq hno; have hn : 1 ≤ n := one_le_of_odd hno
  set c := (n - 1) / 2; set k := m / n; set r := m % n
  have hrlt : r < n := Nat.mod_lt m hn
  have hm : m = k * n + r := m_eq_div_mul_add_mod n m
  have hkno : Odd (k * n) := hko.mul hno; obtain ⟨tkn, htkn⟩ := hkno
  refine ⟨?_, ?_⟩
  · by_cases hrc : r ≤ c
    · have hR : rightV (m := m) hno (r : ℤ) = .rightSq ⟨c, by omega⟩ ⟨c + r, by omega⟩ :=
        rightV_of_le_pos hno hrc
      rw [hR, diagId_rightSq]; dsimp only
      have hpar : decide (Odd (c + (c + r) + m)) = true := by
        simp only [decide_eq_true_eq, Nat.odd_iff]; omega
      rw [hpar]
      cases b
      · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        apply diagLabelOfRay_int_mul_true hn (-(k : ℤ))
        congr 2; rw [hm]; push_cast; rw [Int.neg_mul]; omega
      · simp only [beq_self_eq_true, ↓reduceIte]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        apply diagLabelOfRay_int_mul_true hn (1 - (k : ℤ))
        congr 2; rw [hm]; push_cast; rw [Int.sub_mul, Int.one_mul]; omega
    · have hR : rightV (m := m) hno (r : ℤ) = .rect 1 ⟨c, by omega⟩ ⟨m - (r - c), by omega⟩ :=
        rightV_of_gt_pos hno (by omega) (by omega)
      rw [hR, diagId_rect]; dsimp only
      have h1 : (1 : Fin 4).1 = 1 := rfl; rw [h1]
      have hpar : decide (Odd (n + (1 * n + c) + (m - (r - c)))) = true := by
        simp only [decide_eq_true_eq, Nat.odd_iff]; omega
      rw [hpar]
      cases b
      · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
        exact diagLabelOfRay_nat_mul_false_rpos hn hr (2 + k) (-(k : ℤ)) _ _
          (by congr 1; rw [hm, Nat.add_mul]; omega) (by dsimp [k]; omega)
      · simp only [beq_self_eq_true, ↓reduceIte]
        apply diagLabelOfRay_int_mul_true hn (1 - (k : ℤ))
        congr 2; rw [hm]; push_cast; rw [Int.sub_mul, Int.one_mul]; omega
  · by_cases hrc : r ≤ c
    · have hR : rightV (m := m) hno (-(r : ℤ)) = .rightSq ⟨c, by omega⟩ ⟨c - r, by omega⟩ :=
        rightV_of_le_neg hno hrc
      rw [hR, diagId_rightSq]; dsimp only
      have hpar : decide (Odd (c + (c - r) + m)) = true := by
        simp only [decide_eq_true_eq, Nat.odd_iff]; omega
      rw [hpar]
      cases b
      · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        exact diagLabelOfRay_nat_mul_false_rpos hn hr (4 + k) (2 - (k : ℤ)) _ _
          (by congr 1; rw [hm, Nat.add_mul]; omega) (by dsimp [k]; omega)
      · simp only [beq_self_eq_true, ↓reduceIte]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        exact diagLabelOfRay_nat_mul_false_rpos hn hr (1 + k) (3 - (k : ℤ)) _ _
          (by congr 1; rw [hm, Nat.add_mul, Nat.one_mul]; omega) (by dsimp [k]; omega)
    · have hR : rightV (m := m) hno (-(r : ℤ)) = .rect 3 ⟨c, by omega⟩ ⟨m - (r - c), by omega⟩ :=
        rightV_of_gt_neg hno (by omega) (by omega)
      rw [hR, diagId_rect]; dsimp only
      have h3 : (3 : Fin 4).1 = 3 := rfl; rw [h3]
      have hpar : decide (Odd (n + (3 * n + c) + (m - (r - c)))) = true := by
        simp only [decide_eq_true_eq, Nat.odd_iff]; omega
      rw [hpar]
      cases b
      · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte]
        exact diagLabelOfRay_nat_mul_false_rpos hn hr (4 + k) (2 - (k : ℤ)) _ _
          (by congr 1; rw [hm, Nat.add_mul]; omega) (by dsimp [k]; omega)
      · simp only [beq_self_eq_true, ↓reduceIte]
        apply diagLabelOfRay_int_mul_true hn (3 - (k : ℤ))
        congr 2; rw [hm]; push_cast; rw [Int.sub_mul]; omega

private lemma diagId_leftH_ext_pos {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m)
    {u : ℕ} (hu : u < n - 1 - m % n) (b : Bool) :
    let d := if m % n = 0 then n else m % n
    ∃ i : Fin (if Odd (m / n) then 4 else 2),
      diagId (leftH (m := m) hno ((d + 1 + u : ℕ) : ℤ), b) =
        .closedFirst i ⟨n - 1 - m % n - 1 - u, by omega⟩ ∧
      (if m % n = 0 then 2 ≤ i.1 else i.1 < 2) := by
  have hn : 1 ≤ n := one_le_of_odd hno; have hrlt : m % n < n := Nat.mod_lt m hn
  dsimp only
  by_cases hr0 : m % n = 0
  · simp only [hr0, ↓reduceIte]
    set s := n + 1 + u
    rw [diagId_leftH_pos hno hn hnm (by omega) (by omega) b]
    by_cases hb : b = decide (Odd s)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      refine ⟨⟨3, by simp [hko]⟩, ?_, by dsimp; omega⟩
      rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 3) (by decide) (by omega))
            (show (((n : ℤ) - (s : ℤ)) % (4 * (n : ℤ))).toNat = 3 * n + (n - 1 - u) by
              rw [show (n : ℤ) - (s : ℤ) =
                    ((3 * n + (n - 1 - u) : ℕ) : ℤ) + (4 * (n : ℤ)) * (-1) by dsimp [s]; omega,
                Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega),
                Int.toNat_natCast]) rfl,
        diagLabelOfRay_closedFirst hn (by decide) (by omega) (by omega)]
      congr 1 <;> (apply Fin.ext; dsimp; first | (split_ifs; omega) | omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      refine ⟨⟨2, by simp [hko]⟩, ?_, by dsimp; omega⟩
      rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 1) (by decide) (by omega))
            (show s % (4 * n) = 1 * n + (1 + u) by
              rw [Nat.mod_eq_of_lt (by omega)]; dsimp [s]; omega)
            rfl,
        diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) (by omega),
        diagLabelOfRay_closedFirst hn (by decide) (by omega) (by omega)]
      congr 1 <;> (apply Fin.ext; dsimp; first | (split_ifs; omega) | omega)
  · simp only [hr0, ↓reduceIte]
    set s := m % n + 1 + u
    rw [diagId_leftH_pos hno hn hnm (by omega) (by omega) b]
    by_cases hb : b = decide (Odd s)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      refine ⟨⟨0, by simp [hko]⟩, ?_, by dsimp; omega⟩
      rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 0) (by decide) (by omega))
            (show (((n : ℤ) - (s : ℤ)) % (4 * (n : ℤ))).toNat = 0 * n + (n - s) by
              rw [show (n : ℤ) - (s : ℤ) = ((n - s : ℕ) : ℤ) by dsimp [s]; omega,
                Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, Nat.zero_mul,
                Nat.zero_add]) rfl,
        diagLabelOfRay_closedFirst hn (by decide) (by omega) (by dsimp [s]; omega)]
      congr 1 <;> (apply Fin.ext; dsimp [s]; first | (split_ifs; omega) | omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      refine ⟨⟨1, by simp [hko]⟩, ?_, by dsimp; omega⟩
      rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 0) (by decide) (by omega))
            (show s % (4 * n) = 0 * n + s by rw [Nat.mod_eq_of_lt (by omega)]; omega) rfl,
        diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) (by omega),
        diagLabelOfRay_closedFirst hn (by decide) (by omega) (by dsimp [s]; omega)]
      congr 1 <;> (apply Fin.ext; dsimp [s]; first | (split_ifs; omega) | omega)

private lemma diagId_leftH_ext_neg {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m)
    {u : ℕ} (hu : u < n - 1 - m % n) (b : Bool) :
    let d := if m % n = 0 then n else m % n
    ∃ i : Fin (if Odd (m / n) then 4 else 2),
      diagId (leftH (m := m) hno (-((d + 1 + u : ℕ) : ℤ)), b) =
        .closedFirst i ⟨n - 1 - m % n - 1 - u, by omega⟩ ∧
      (if m % n = 0 then i.1 < 2 else 2 ≤ i.1) := by
  have hn : 1 ≤ n := one_le_of_odd hno; have hrlt : m % n < n := Nat.mod_lt m hn
  dsimp only
  by_cases hr0 : m % n = 0
  · simp only [hr0, ↓reduceIte]
    set a := n + 1 + u
    rw [diagId_leftH_neg hno hn hnm (by omega) (by omega) b]
    by_cases hb : b = decide (Odd a)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      refine ⟨⟨1, by simp [hko]⟩, ?_, by dsimp; omega⟩
      rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 1) (by decide) (by omega))
            (show ((3 * (n : ℤ) - (a : ℤ)) % (4 * (n : ℤ))).toNat = 1 * n + (n - 1 - u) by
              rw [show 3 * (n : ℤ) - (a : ℤ) = ((1 * n + (n - 1 - u) : ℕ) : ℤ) by
                  dsimp [a]; omega,
                Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]) rfl,
        diagLabelOfRay_closedFirst hn (by decide) (by omega) (by omega)]
      congr 1 <;> (apply Fin.ext; dsimp; first | (split_ifs; omega) | omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      refine ⟨⟨0, by simp [hko]⟩, ?_, by dsimp; omega⟩
      rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 3) (by decide) (by omega))
            (show (2 * n + a) % (4 * n) = 3 * n + (1 + u) by
              rw [Nat.mod_eq_of_lt (by omega)]; dsimp [a]; omega) rfl,
        diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) (by omega),
        diagLabelOfRay_closedFirst hn (by decide) (by omega) (by omega)]
      congr 1 <;> (apply Fin.ext; dsimp; first | (split_ifs; omega) | omega)
  · simp only [hr0, ↓reduceIte]
    set a := m % n + 1 + u
    rw [diagId_leftH_neg hno hn hnm (by omega) (by omega) b]
    by_cases hb : b = decide (Odd a)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      refine ⟨⟨2, by simp [hko]⟩, ?_, by dsimp; omega⟩
      rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 2) (by decide) (by omega))
            (show ((3 * (n : ℤ) - (a : ℤ)) % (4 * (n : ℤ))).toNat = 2 * n + (n - a) by
              rw [show 3 * (n : ℤ) - (a : ℤ) = ((2 * n + (n - a) : ℕ) : ℤ) by dsimp [a]; omega,
                Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]) rfl,
        diagLabelOfRay_closedFirst hn (by decide) (by omega) (by dsimp [a]; omega)]
      congr 1 <;> (apply Fin.ext; dsimp [a]; first | (split_ifs; omega) | omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
      refine ⟨⟨3, by simp [hko]⟩, ?_, by dsimp; omega⟩
      rw [diagLabelOfRay_congr (hn₂ := hn)
            (hv₂ := lt_four_mul_of_lt (q := 2) (by decide) (by omega))
            (show (2 * n + a) % (4 * n) = 2 * n + a by rw [Nat.mod_eq_of_lt (by omega)]) rfl,
        diagLabelOfRay_false_of_mod_ne_zero hn (by decide) (by omega) (by omega),
        diagLabelOfRay_closedFirst hn (by decide) (by omega) (by dsimp [a]; omega)]
      congr 1 <;> (apply Fin.ext; dsimp [a]; first | (split_ifs; omega) | omega)

private lemma pivOddNK_lt {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m)
    {i : ℕ} (hi : i < if m % n = 0 then 0 else m % n - 1) :
    (m - (if m % n = 0 then 0 else m % n - 1)) / 2 + i < m := by
  have hn := one_le_of_odd hno; have hrlt := Nat.mod_lt m hn
  obtain ⟨k', hk'⟩ := hko; have hm := m_eq_div_mul_add_mod n m
  split_ifs at hi ⊢ <;> omega

private lemma diagId_piv_oddNK {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m)
    {i : ℕ} (hi : i < if m % n = 0 then 0 else m % n - 1) (b : Bool) :
    ∃ q : Fin (if Odd (m / n) then 2 else 4),
      diagId (.rect 0 ⟨(n - 1) / 2, by have := odd_center_eq hno; omega⟩
        ⟨(m - (if m % n = 0 then 0 else m % n - 1)) / 2 + i, pivOddNK_lt hno hko hnm hi⟩, b) =
        .closedSecond q ⟨m % n - 2 - i, by split_ifs at hi <;> omega⟩ := by
  have hc := odd_center_eq hno; have hn := one_le_of_odd hno
  have hrlt : m % n < n := Nat.mod_lt m hn
  have hr0 : m % n ≠ 0 := by intro h; simp [h] at hi
  have hi' : i < m % n - 1 := by simpa [hr0] using hi
  obtain ⟨k', hk'⟩ := hko
  have hm : m = (2 * k' + 1) * n + m % n := by rw [← hk']; exact m_eq_div_mul_add_mod n m
  set z := (m - (if m % n = 0 then 0 else m % n - 1)) / 2 + i
  have hz_eq : z = k' * n + (n - 1) / 2 + 1 + i := by
    dsimp [z]; rw [ite_eq_right_of_eq_false _ _ (eq_false hr0)]
    have hmul : (2 * k' + 1) * n = 2 * (k' * n) + n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have : m - (m % n - 1) = 2 * (k' * n + (n - 1) / 2 + 1) := by omega
    omega
  rw [diagId_rect]; dsimp only
  have h0 : (0 : Fin 4).1 = 0 := rfl; rw [h0]
  by_cases hcond : (decide (Odd (n + (0 * n + (n - 1) / 2) + z)) == b) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    have hv : (((0 * n + (n - 1) / 2 : ℕ) : ℤ) - (z : ℤ)) =
        (-(k' : ℤ) - 1) * (n : ℤ) + ((n - 1 - i : ℕ) : ℤ) := by
      rw [hz_eq]; push_cast; rw [Int.sub_mul, Int.neg_mul, Int.one_mul]; omega
    have hval : ((((0 * n + (n - 1) / 2 : ℕ) : ℤ) - (z : ℤ)) % (4 * (n : ℤ))).toNat =
        ((-(k' : ℤ) - 1) % 4).toNat * n + (n - 1 - i) := by
      rw [hv]; exact int_mul_add_emod4 _ (by omega)
    rw [diagLabelOfRay_congr (hn₂ := hn)
          (hv₂ := lt_four_mul_of_lt (emod4_toNat_lt _) (by omega)) hval rfl,
      diagLabelOfRay_closedSecond hn (emod4_toNat_lt _) (by omega) (by omega)]
    exact ⟨_, congrArg (DiagLabel.closedSecond _) (Fin.ext (by dsimp; omega))⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    have hval : (0 * n + (n - 1) / 2 + 1 + z) % (4 * n) = ((k' + 1) % 4) * n + (1 + i) := by
      rw [show 0 * n + (n - 1) / 2 + 1 + z = (k' + 1) * n + (1 + i) by
        rw [hz_eq, Nat.add_mul, Nat.one_mul]; omega]
      exact nat_mul_add_mod4 _ (by omega)
    rw [diagLabelOfRay_congr (hn₂ := hn)
          (hv₂ := lt_four_mul_of_lt (Nat.mod_lt _ (by omega)) (by omega)) hval rfl,
      diagLabelOfRay_false_of_mod_ne_zero hn (Nat.mod_lt _ (by omega)) (by omega) (by omega),
      diagLabelOfRay_closedSecond hn (Nat.mod_lt _ (by omega)) (by omega) (by omega)]
    exact ⟨_, congrArg (DiagLabel.closedSecond _) (Fin.ext (by dsimp; omega))⟩

/-! ### Placement Definition, Enumeration, and Independence -/

/-- Independent bishop placement on an `n × n × m` square prism for odd `n`, odd `m / n`, and
`n ≤ m`. Places bishops symmetrically around the center of the pivotal row of `rect 0`, along the
horizontal equatorial belt centered at the middle cell of `leftSq`, and at three positions along
the vertical meridian belt centered at the middle cell of `rightSq`. -/
def placementOddNK {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m) :
    Finset (PrismSquare n m) :=
  let c := (n - 1) / 2
  have hc : 2 * c + 1 = n := odd_center_eq hno
  let r := m % n
  let d := if r = 0 then n else r
  let B := if r = 0 then 0 else r - 1
  let ext := n - 1 - r
  let piv : Finset (PrismSquare n m) :=
    (Finset.univ : Finset (Fin B)).image fun i ↦
      .rect 0 ⟨c, by omega⟩ ⟨(m - B) / 2 + i.1, pivOddNK_lt hno hko hnm i.isLt⟩
  let leftBelt : Finset (PrismSquare n m) :=
    insert (leftH hno 0)
      (((Finset.univ : Finset (Fin (1 + ext))).image fun j ↦ leftH hno (d + j.1 : ℕ)) ∪
        ((Finset.univ : Finset (Fin (1 + ext))).image fun j ↦ leftH hno (-((d + j.1 : ℕ) : ℤ))))
  let rightBelt : Finset (PrismSquare n m) :=
    {rightV hno 0, rightV hno (d : ℤ), rightV hno (-(d : ℤ))}
  piv ∪ leftBelt ∪ rightBelt

private abbrev OddNKIdx (n m : ℕ) : Type :=
  Fin (if m % n = 0 then 0 else m % n - 1) ⊕
    Unit ⊕ Unit ⊕ Fin 4 ⊕ Fin (n - 1 - m % n) ⊕ Fin (n - 1 - m % n)

private def oddNKMap {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m) :
    OddNKIdx n m → PrismSquare n m
  | .inl i =>
      .rect 0 ⟨(n - 1) / 2, by have := odd_center_eq hno; omega⟩
        ⟨(m - (if m % n = 0 then 0 else m % n - 1)) / 2 + i.1, pivOddNK_lt hno hko hnm i.isLt⟩
  | .inr (.inl ()) => leftH hno 0
  | .inr (.inr (.inl ())) => rightV hno 0
  | .inr (.inr (.inr (.inl q))) =>
      let d := if m % n = 0 then n else m % n
      match q with
      | ⟨0, _⟩ => leftH hno (d : ℤ)
      | ⟨1, _⟩ => leftH hno (-(d : ℤ))
      | ⟨2, _⟩ => rightV hno (d : ℤ)
      | ⟨3, _⟩ => rightV hno (-(d : ℤ))
  | .inr (.inr (.inr (.inr (.inl u)))) =>
      let d := if m % n = 0 then n else m % n
      leftH hno ((d + 1 + u.1 : ℕ) : ℤ)
  | .inr (.inr (.inr (.inr (.inr u)))) =>
      let d := if m % n = 0 then n else m % n
      leftH hno (-((d + 1 + u.1 : ℕ) : ℤ))

private lemma placementOddNK_eq_image {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m) :
    placementOddNK hno hko hnm = Finset.univ.image (oddNKMap hno hko hnm) := by
  ext s
  simp only [placementOddNK, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    rcases h with (h_pl | h_r)
    · rcases h_pl with (⟨i, rfl⟩ | h_l)
      · exact ⟨.inl i, rfl⟩
      · rcases h_l with (rfl | ⟨⟨j, hj⟩, rfl⟩ | ⟨⟨j, hj⟩, rfl⟩)
        · exact ⟨.inr (.inl ()), rfl⟩
        · rcases j with _ | u
          · exact ⟨.inr (.inr (.inr (.inl 0))), by simp [oddNKMap]⟩
          · exact ⟨.inr (.inr (.inr (.inr (.inl ⟨u, by omega⟩)))), by
              simp only [oddNKMap]; congr 2; omega⟩
        · rcases j with _ | u
          · exact ⟨.inr (.inr (.inr (.inl 1))), by simp [oddNKMap]⟩
          · exact ⟨.inr (.inr (.inr (.inr (.inr ⟨u, by omega⟩)))), by
              simp only [oddNKMap]; congr 3; omega⟩
    · rcases h_r with (rfl | rfl | rfl)
      · exact ⟨.inr (.inr (.inl ())), rfl⟩
      · exact ⟨.inr (.inr (.inr (.inl 2))), rfl⟩
      · exact ⟨.inr (.inr (.inr (.inl 3))), rfl⟩
  · rintro ⟨x, rfl⟩
    rcases x with i | ⟨⟩ | ⟨⟩ | ⟨q, hq⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
    · left; left; exact ⟨i, rfl⟩
    · left; right; left; rfl
    · right; left; rfl
    · rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
      · left; right; right; left; exact ⟨⟨0, by omega⟩, by simp [oddNKMap]⟩
      · left; right; right; right; exact ⟨⟨0, by omega⟩, by simp [oddNKMap]⟩
      · right; right; left; rfl
      · right; right; right; rfl
    · left; right; right; left; exact ⟨⟨u + 1, by omega⟩, by
        simp only [oddNKMap]; congr 2; omega⟩
    · left; right; right; right; exact ⟨⟨u + 1, by omega⟩, by
        simp only [oddNKMap]; congr 3; omega⟩

private def oddNKTag {n m : ℕ} (L : DiagLabel n m) : ℕ :=
  match L with
  | .closedSecond _ _ => 0
  | .openLeftPos | .openLeftNeg => 1
  | .openRightPos | .openRightNeg => 2
  | .openBase _ | .openAux _ => 3
  | .closedFirst i _ =>
      if m % n = 0 then (if 2 ≤ i.1 then 4 else 5) else (if i.1 < 2 then 4 else 5)

private def oddNKIdxTag {n m : ℕ} : OddNKIdx n m → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr (.inl _)))) => 4
  | .inr (.inr (.inr (.inr (.inr _)))) => 5

private lemma oddNKTag_eq {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m) (b : Bool)
    (x : OddNKIdx n m) :
    oddNKTag (diagId (oddNKMap hno hko hnm x, b)) = oddNKIdxTag x := by
  rcases x with i | ⟨⟩ | ⟨⟩ | ⟨q, hq⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
  · obtain ⟨q, hq⟩ := diagId_piv_oddNK hno hko hnm i.isLt b
    dsimp only [oddNKMap, oddNKIdxTag]; rw [hq]; rfl
  · dsimp only [oddNKMap, oddNKIdxTag]; rw [diagId_leftH_zero hno b]; split_ifs <;> rfl
  · dsimp only [oddNKMap, oddNKIdxTag]; rw [diagId_rightV_zero hno b]; split_ifs <;> rfl
  · by_cases hr0 : m % n = 0
    · have hL := diagId_leftH_n hno hnm hr0 b; have hR := diagId_rightV_n hno hko hnm hr0 b
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
      · dsimp only [oddNKMap, oddNKIdxTag]; simp only [hr0, ↓reduceIte]; rw [hL.1]
        split_ifs <;> rfl
      · dsimp only [oddNKMap, oddNKIdxTag]; simp only [hr0, ↓reduceIte]; rw [hL.2]
        split_ifs <;> rfl
      · dsimp only [oddNKMap, oddNKIdxTag]; simp only [hr0, ↓reduceIte]; rw [hR.1]
        split_ifs <;> rfl
      · dsimp only [oddNKMap, oddNKIdxTag]; simp only [hr0, ↓reduceIte]; rw [hR.2]
        split_ifs <;> rfl
    · have hr : 0 < m % n := by omega
      have hL := diagId_leftH_r hno hnm hr b; have hR := diagId_rightV_r hno hko hnm hr b
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
      · dsimp only [oddNKMap, oddNKIdxTag]; simp only [hr0, ↓reduceIte]; rw [hL.1]
        split_ifs <;> rfl
      · dsimp only [oddNKMap, oddNKIdxTag]; simp only [hr0, ↓reduceIte]; rw [hL.2]
        split_ifs <;> rfl
      · dsimp only [oddNKMap, oddNKIdxTag]; simp only [hr0, ↓reduceIte]; rw [hR.1]
        split_ifs <;> rfl
      · dsimp only [oddNKMap, oddNKIdxTag]; simp only [hr0, ↓reduceIte]; rw [hR.2]
        split_ifs <;> rfl
  · obtain ⟨i, hi, hcond⟩ := diagId_leftH_ext_pos hno hko hnm hu b
    dsimp only [oddNKMap, oddNKIdxTag]; rw [hi]; dsimp only [oddNKTag]
    by_cases hr0 : m % n = 0 <;> simp only [hr0, ↓reduceIte] at hcond ⊢ <;> simp [hcond]
  · obtain ⟨i, hi, hcond⟩ := diagId_leftH_ext_neg hno hko hnm hu b
    dsimp only [oddNKMap, oddNKIdxTag]; rw [hi]; dsimp only [oddNKTag]
    by_cases hr0 : m % n = 0
    · simp only [hr0, ↓reduceIte] at hcond ⊢; simp [show ¬(2 ≤ i.1) by omega]
    · simp only [hr0, ↓reduceIte] at hcond ⊢; simp [show ¬(i.1 < 2) by omega]

private lemma fin4_inj_of_pairwise_ne {α : Type*} {f : Fin 4 → α}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h03 : f 0 ≠ f 3)
    (h12 : f 1 ≠ f 2) (h13 : f 1 ≠ f 3) (h23 : f 2 ≠ f 3)
    {q₁ q₂ : Fin 4} (h : f q₁ = f q₂) : q₁ = q₂ := by
  rcases q₁ with ⟨x, hx⟩; rcases q₂ with ⟨y, hy⟩
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact False.elim (h01 h) | exact False.elim (h01 h.symm)
    | exact False.elim (h02 h) | exact False.elim (h02 h.symm)
    | exact False.elim (h03 h) | exact False.elim (h03 h.symm)
    | exact False.elim (h12 h) | exact False.elim (h12 h.symm)
    | exact False.elim (h13 h) | exact False.elim (h13 h.symm)
    | exact False.elim (h23 h) | exact False.elim (h23 h.symm)

private lemma oddNKOpen_inj {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m) (b : Bool)
    {q₁ q₂ : Fin 4}
    (h : diagId (oddNKMap hno hko hnm (.inr (.inr (.inr (.inl q₁)))), b) =
      diagId (oddNKMap hno hko hnm (.inr (.inr (.inr (.inl q₂)))), b)) :
    q₁ = q₂ := by
  set f : Fin 4 → DiagLabel n m :=
    fun q ↦ diagId (oddNKMap hno hko hnm (.inr (.inr (.inr (.inl q)))), b)
  by_cases hr0 : m % n = 0
  · obtain ⟨hL1, hL2⟩ := diagId_leftH_n hno hnm hr0 b
    obtain ⟨hR1, hR2⟩ := diagId_rightV_n hno hko hnm hr0 b
    have hf0 : f 0 = if b then .openBase 0 else .openAux 1 := by
      dsimp only [f, oddNKMap]; simp only [hr0, ↓reduceIte]; exact hL1
    have hf1 : f 1 = if b then .openBase 2 else .openAux 3 := by
      dsimp only [f, oddNKMap]; simp only [hr0, ↓reduceIte]; exact hL2
    have hf2 : f 2 = if b then .openAux ⟨(1 + m / n) % 4, Nat.mod_lt _ (by omega)⟩
        else .openBase ⟨((2 - ((m / n : ℕ) : ℤ)) % 4).toNat, emod4_toNat_lt _⟩ := by
      dsimp only [f, oddNKMap]; simp only [hr0, ↓reduceIte]; exact hR1
    have hf3 : f 3 = if b then .openAux ⟨(3 + m / n) % 4, Nat.mod_lt _ (by omega)⟩
        else .openBase ⟨((4 - ((m / n : ℕ) : ℤ)) % 4).toNat, emod4_toNat_lt _⟩ := by
      dsimp only [f, oddNKMap]; simp only [hr0, ↓reduceIte]; exact hR2
    refine fin4_inj_of_pairwise_ne (f := f) ?_ ?_ ?_ ?_ ?_ ?_ h
    · rw [hf0, hf1]; cases b <;> simp
    · rw [hf0, hf2]; cases b <;> simp
    · rw [hf0, hf3]; cases b <;> simp
    · rw [hf1, hf2]; cases b <;> simp
    · rw [hf1, hf3]; cases b <;> simp
    · rw [hf2, hf3]
      cases b
      · intro heq
        exact emod4_toNat_ne_of_diff (by omega) (congrArg Fin.val (DiagLabel.openBase.inj heq))
      · intro heq
        have := congrArg Fin.val (DiagLabel.openAux.inj heq); dsimp at this; omega
  · have hr : 0 < m % n := by omega
    obtain ⟨hL1, hL2⟩ := diagId_leftH_r hno hnm hr b
    obtain ⟨hR1, hR2⟩ := diagId_rightV_r hno hko hnm hr b
    have hf0 : f 0 = if b = decide (Odd (m % n)) then .openAux 0 else .openAux 1 := by
      dsimp only [f, oddNKMap]; simp only [hr0, ↓reduceIte]; exact hL1
    have hf1 : f 1 = if b = decide (Odd (m % n)) then .openAux 2 else .openAux 3 := by
      dsimp only [f, oddNKMap]; simp only [hr0, ↓reduceIte]; exact hL2
    have hf2 : f 2 = if b then .openBase ⟨((1 - ((m / n : ℕ) : ℤ)) % 4).toNat, emod4_toNat_lt _⟩
        else .openBase ⟨((-((m / n : ℕ) : ℤ)) % 4).toNat, emod4_toNat_lt _⟩ := by
      dsimp only [f, oddNKMap]; simp only [hr0, ↓reduceIte]; exact hR1
    have hf3 : f 3 = if b then .openBase ⟨((3 - ((m / n : ℕ) : ℤ)) % 4).toNat, emod4_toNat_lt _⟩
        else .openBase ⟨((2 - ((m / n : ℕ) : ℤ)) % 4).toNat, emod4_toNat_lt _⟩ := by
      dsimp only [f, oddNKMap]; simp only [hr0, ↓reduceIte]; exact hR2
    refine fin4_inj_of_pairwise_ne (f := f) ?_ ?_ ?_ ?_ ?_ ?_ h
    · rw [hf0, hf1]; split_ifs <;> simp
    · rw [hf0, hf2]; split_ifs <;> simp
    · rw [hf0, hf3]; split_ifs <;> simp
    · rw [hf1, hf2]; split_ifs <;> simp
    · rw [hf1, hf3]; split_ifs <;> simp
    · rw [hf2, hf3]
      cases b <;> intro heq <;>
        exact emod4_toNat_ne_of_diff (by omega) (congrArg Fin.val (DiagLabel.openBase.inj heq))

private lemma injective_diagId_oddNKMap {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m)
    (b : Bool) : Function.Injective (fun x ↦ diagId (oddNKMap hno hko hnm x, b)) := by
  intro x y hxy
  dsimp only at hxy
  have htag : oddNKIdxTag x = oddNKIdxTag y := by
    rw [← oddNKTag_eq hno hko hnm b x, ← oddNKTag_eq hno hko hnm b y, hxy]
  rcases x with ix | ⟨⟩ | ⟨⟩ | qx | ⟨ux, hux⟩ | ⟨ux, hux⟩ <;>
    rcases y with iy | ⟨⟩ | ⟨⟩ | qy | ⟨uy, huy⟩ | ⟨uy, huy⟩ <;>
    dsimp only [oddNKIdxTag] at htag <;> try omega
  · obtain ⟨q1, h1⟩ := diagId_piv_oddNK hno hko hnm ix.isLt b
    obtain ⟨q2, h2⟩ := diagId_piv_oddNK hno hko hnm iy.isLt b
    dsimp only [oddNKMap] at hxy; rw [h1, h2] at hxy
    have hval := congrArg Fin.val (DiagLabel.closedSecond.inj hxy).2; dsimp at hval
    have h1lt := ix.isLt; have h2lt := iy.isLt
    exact congrArg Sum.inl (Fin.ext (by split_ifs at h1lt h2lt <;> omega))
  · rfl
  · rfl
  · rw [oddNKOpen_inj hno hko hnm b hxy]
  · obtain ⟨i1, h1, _⟩ := diagId_leftH_ext_pos hno hko hnm hux b
    obtain ⟨i2, h2, _⟩ := diagId_leftH_ext_pos hno hko hnm huy b
    dsimp only [oddNKMap] at hxy; rw [h1, h2] at hxy
    have hval := congrArg Fin.val (DiagLabel.closedFirst.inj hxy).2; dsimp at hval
    congr 5; apply Fin.ext; dsimp; omega
  · obtain ⟨i1, h1, _⟩ := diagId_leftH_ext_neg hno hko hnm hux b
    obtain ⟨i2, h2, _⟩ := diagId_leftH_ext_neg hno hko hnm huy b
    dsimp only [oddNKMap] at hxy; rw [h1, h2] at hxy
    have hval := congrArg Fin.val (DiagLabel.closedFirst.inj hxy).2; dsimp at hval
    congr 5; apply Fin.ext; dsimp; omega

/-- Exact cardinality of `placementOddNK`: `2 * n + 4` when `m % n = 0` and `2 * n + 3 - m % n`
when `0 < m % n`. -/
theorem card_placementOddNK {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m) :
    (placementOddNK hno hko hnm).card =
      if m % n = 0 then 2 * n + 4 else 2 * n + 3 - m % n := by
  have hn : 1 ≤ n := one_le_of_odd hno; have hrlt := Nat.mod_lt m hn
  have hfinj : Function.Injective (oddNKMap hno hko hnm) := fun x y h ↦
    injective_diagId_oddNKMap hno hko hnm false (congrArg (fun s ↦ diagId (s, false)) h)
  rw [placementOddNK_eq_image, Finset.card_image_of_injective _ hfinj, Finset.card_univ]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]
  split_ifs <;> omega

/-- On `placementOddNK`, the canonical diagonal label projection `s ↦ diagId (s, b)` is injective
for each vertex parity `b : Bool`. -/
theorem injOn_diagId_placementOddNK {n m : ℕ} (hno : Odd n) (hko : Odd (m / n))
    (hnm : n ≤ m) (b : Bool) :
    Set.InjOn (fun s ↦ diagId (s, b)) (placementOddNK hno hko hnm : Set (PrismSquare n m)) := by
  intro s₁ hs₁ s₂ hs₂ h
  rw [Finset.mem_coe, placementOddNK_eq_image, Finset.mem_image] at hs₁ hs₂
  obtain ⟨x, _, rfl⟩ := hs₁; obtain ⟨y, _, rfl⟩ := hs₂
  exact congrArg (oddNKMap hno hko hnm) (injective_diagId_oddNKMap hno hko hnm b h)

/-- `placementOddNK hno hko hnm` is an independent set of bishops in
`squarePrismBishopGraph n m`. -/
theorem isIndepSet_placementOddNK {n m : ℕ} (hno : Odd n) (hko : Odd (m / n)) (hnm : n ≤ m) :
    (squarePrismBishopGraph n m).IsIndepSet
      (placementOddNK hno hko hnm : Set (PrismSquare n m)) :=
  isIndepSet_of_diagId_injOn (le_trans (one_le_of_odd hno) hnm)
    (injOn_diagId_placementOddNK hno hko hnm false)
    (injOn_diagId_placementOddNK hno hko hnm true)

end Papers.arxiv_2006_16014
