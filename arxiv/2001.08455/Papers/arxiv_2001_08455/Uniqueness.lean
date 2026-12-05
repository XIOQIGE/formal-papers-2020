module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas C. Martinez, Steven J. Miller,
   Clayton Mizgerd, Chenyang Sun, "Generalizing Zeckendorf's Theorem to Homogeneous Linear
   Recurrences, I", arXiv:2001.08455v2, https://arxiv.org/abs/2001.08455. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_08455.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Loss of Uniqueness for Zero Linear Recurrence Sequences

This module formalizes the loss-of-uniqueness theory for $s$-deep Zero Linear Recurrence Sequences
from Thomas C. Martinez, Steven J. Miller, Clayton Mizgerd, and Chenyang Sun, *Generalizing
Zeckendorf's Theorem to Homogeneous Linear Recurrences, I* (`arXiv:2001.08455v2`,
`main.tex`, Sections 1.2 and 2.2), together with a genuine-carrier
$s = 0$ counterexample demonstrating the necessity of positive depth $1 \le s$, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2001_08455.order_ge_add_two_of_second_pos`,
  `Papers.arxiv_2001_08455.IsZLRS.self_le`, `Papers.arxiv_2001_08455.IsZLRS.two_le_two`,
  `Papers.arxiv_2001_08455.IsZLRS.two_lt_three`, `Papers.arxiv_2001_08455.IsZLRS.four_le_four`,
  `Papers.arxiv_2001_08455.IsZLRS.s_add_two_eq`,
  `Papers.arxiv_2001_08455.IsZLRS.three_le_min_succ_diff`,
  `Papers.arxiv_2001_08455.IsZLRS.one_lt_min_succ_diff`:
  order bounds, initial-term inequalities, and strict positivity of
  $\min\{G_{s+3}, G_{s+4} - G_{s+3}\} - 1$ under $s < c_{s+1}$, $0 < c_{s+2}$, and $1 < c_L$.
* `Papers.arxiv_2001_08455.loss_of_uniqueness_case_one_eq`,
  `Papers.arxiv_2001_08455.loss_of_uniqueness_lemma`:
  exact integer identity in the minimal-order case $L = s + 2$ ($1 \le s$) and the general strict
  inequality $G_{s+L+2} - \sum_{k=1}^{L-s-1} c_{s+k} G_{L+3-k} - G_{s+3} < 0$ for all $s \ge 0$.
* `Papers.arxiv_2001_08455.lossBaseSum`, `Papers.arxiv_2001_08455.lt_lossBaseSum`,
  `Papers.arxiv_2001_08455.lossBaseSum_add_mem_Ioo`,
  `Papers.arxiv_2001_08455.loss_of_uniqueness_zlrs`:
  placement of $N = c_{s+1} G_{L+2} + \cdots + c_{L-1} G_{s+4} + G_{s+3} + x$ inside
  $(G_{L+s+2}, G_{L+s+3})$ and existence of two legal decompositions of length $L + s + 2$ with
  distinct 1-indexed coefficient functions whenever $1 \le s$, $s < c_{s+1}$, $0 < c_{s+2}$, and
  $1 < c_L$.
* `Papers.arxiv_2001_08455.binaryZeroDeepRec`,
  `Papers.arxiv_2001_08455.instIsZLRR_binaryZeroDeepRec`,
  `Papers.arxiv_2001_08455.zlrsSeq_binaryZeroDeepRec`,
  `Papers.arxiv_2001_08455.binaryZeroDeepRec_coeffAtIndex_unique`,
  `Papers.arxiv_2001_08455.not_loss_of_uniqueness_binaryZeroDeepRec`:
  the $0$-deep ZLRR $G_{n+1} = G_n + 2 G_{n-1}$ satisfying $c_1 = 1 > 0$, $c_2 = 2 > 1$, and
  $G_n = 2^{n-1}$, for which every legal decomposition has unique 1-indexed coefficients.

## Source correspondence

* `main.tex` (`arXiv:2001.08455v2`):
  * Theorem 1.8 and Section 2.2 (`main.tex:672-674`, `main.tex:867-903`) —
    `Papers.arxiv_2001_08455.IsZLRS.three_le_min_succ_diff`,
    `Papers.arxiv_2001_08455.IsZLRS.one_lt_min_succ_diff`,
    `Papers.arxiv_2001_08455.lossBaseSum`, `Papers.arxiv_2001_08455.lossBaseSum_add_mem_Ioo`,
    `Papers.arxiv_2001_08455.loss_of_uniqueness_zlrs`.
  * Lemma 2.3 (`main.tex:874-883`) —
    `Papers.arxiv_2001_08455.IsZLRS.two_lt_three`,
    `Papers.arxiv_2001_08455.IsZLRS.four_le_four`,
    `Papers.arxiv_2001_08455.loss_of_uniqueness_case_one_eq`,
    `Papers.arxiv_2001_08455.loss_of_uniqueness_lemma`.

## Implementation notes

In Theorem 1.8 (`main.tex`,
`arXiv:2001.08455v2`, Sections 1.2 and 2.2), the hypothesis $s \ge 1$ is omitted. At $s = 0$
(permitted by Definition 1.4 via $s \ge 0$), the $0$-deep ZLRR
$G_{n+1} = G_n + 2 G_{n-1}$ (`Papers.arxiv_2001_08455.binaryZeroDeepRec`) satisfies
$c_{s+1} = 1 > 0 = s$, $c_{s+2} = 2 > 0$, and $c_L = 2 > 1$, yet generates $G_n = 2^{n-1}$
whose legal decompositions have unique 1-indexed coefficients
(`Papers.arxiv_2001_08455.binaryZeroDeepRec_coeffAtIndex_unique`,
`Papers.arxiv_2001_08455.not_loss_of_uniqueness_binaryZeroDeepRec`). Adding $1 \le s$ yields
`Papers.arxiv_2001_08455.loss_of_uniqueness_zlrs`.
-/

public section

namespace Papers.arxiv_2001_08455

open PaperLib.LinearRecurrence

/-! ### Order and Initial-Term Bounds -/

/-- Positivity of `paperCoeff E (s + 2)` forces `s + 2 ≤ E.order`. -/
theorem order_ge_add_two_of_second_pos {s : ℕ} {E : LinearRecurrence ℕ}
    (hs2 : 0 < paperCoeff E (s + 2)) : s + 2 ≤ E.order := by
  by_contra hlt; have := paperCoeff_eq_zero_of_gt (E := E) (k := s + 2) (by omega); omega

/-- Linear lower bound `n ≤ G n` (`1 ≤ n`) for any strictly increasing `s`-deep ZLRS. -/
theorem IsZLRS.self_le {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    [IsZLRR s E] (hs1 : s < paperCoeff E (s + 1))
    (hdeg : 1 ≤ s ∨ 2 ≤ E.order ∨ 2 ≤ paperCoeff E 1) : ∀ n, 1 ≤ n → n ≤ G n := by
  intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp [hG.init_small 1 le_rfl (by omega)]
  | succ k ih =>
    have := hG.lt_succ hs1 hdeg (k + 1) (by omega); have := ih (by omega); omega

/-- Whenever `s < paperCoeff E (s + 1)` and `0 < paperCoeff E (s + 2)`, `2 ≤ G 2`. -/
theorem IsZLRS.two_le_two {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    [IsZLRR s E] (hs1 : s < paperCoeff E (s + 1)) (hs2 : 0 < paperCoeff E (s + 2)) :
    2 ≤ G 2 := by
  have := order_ge_add_two_of_second_pos hs2
  exact hG.self_le hs1 (Or.inr (Or.inl (by omega))) 2 (by omega)

/-- Whenever `s < paperCoeff E (s + 1)` and `0 < paperCoeff E (s + 2)`, `2 < G 3`. -/
theorem IsZLRS.two_lt_three {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    [IsZLRR s E] (hs1 : s < paperCoeff E (s + 1)) (hs2 : 0 < paperCoeff E (s + 2)) :
    2 < G 3 := by
  have := order_ge_add_two_of_second_pos hs2
  have := hG.self_le hs1 (Or.inr (Or.inl (by omega))) 3 (by omega); omega

/-- Whenever `s < paperCoeff E (s + 1)` and `0 < paperCoeff E (s + 2)`, `4 ≤ G 4`. -/
theorem IsZLRS.four_le_four {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    [IsZLRR s E] (hs1 : s < paperCoeff E (s + 1)) (hs2 : 0 < paperCoeff E (s + 2)) :
    4 ≤ G 4 := by
  have := order_ge_add_two_of_second_pos hs2
  exact hG.self_le hs1 (Or.inr (Or.inl (by omega))) 4 (by omega)

/-- Formula `G (s + 2) = paperCoeff E (s + 1) + 1` under `s < c_{s+1}` and `s + 2 ≤ E.order`. -/
theorem IsZLRS.s_add_two_eq {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} (hG : IsZLRS s E G)
    (hs1 : s < paperCoeff E (s + 1)) (hs2L : s + 2 ≤ E.order) :
    G (s + 2) = paperCoeff E (s + 1) + 1 := by
  rw [hG.init_mid (s + 2) le_rfl hs2L]
  simp only [show ¬ (paperCoeff E (s + 1) ≤ s) by omega, ↓reduceIte, Nat.Ico_succ_singleton,
    Finset.sum_singleton, show s + 2 - (s + 1) = 1 by omega, hG.init_small 1 le_rfl (by omega),
    mul_one]

private theorem eq_sum_Icc_of_order_lt {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hG : IsZLRS s E G) {n : ℕ} (hnL : E.order < n) :
    G n = ∑ i ∈ Finset.Icc (s + 1) E.order, paperCoeff E i * G (n - i) := by
  rw [hG.eq_rec_of_order_lt hnL]; symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ s + 1)) fun i hi hni ↦ ?_
  rw [Finset.mem_Icc] at hi hni; rw [IsZLRR.zero_prefix (s := s) i hi.1 (by omega), zero_mul]

private theorem Ico_two_eq_pair (a : ℕ) : Finset.Ico a (a + 2) = {a, a + 1} := by
  ext i; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega

private theorem Icc_one_eq_pair (a : ℕ) : Finset.Icc a (a + 1) = {a, a + 1} := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

private theorem Icc_two_eq_triple (a : ℕ) : Finset.Icc a (a + 2) = {a, a + 1, a + 2} := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

private theorem sum_pair_succ (f : ℕ → ℕ) (a : ℕ) :
    ∑ i ∈ ({a, a + 1} : Finset ℕ), f i = f a + f (a + 1) := Finset.sum_pair (by omega)

private theorem sum_triple_succ (f : ℕ → ℕ) (a : ℕ) :
    ∑ i ∈ ({a, a + 1, a + 2} : Finset ℕ), f i = f a + f (a + 1) + f (a + 2) := by
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega), Nat.add_assoc]

/-- Under `s < paperCoeff E (s + 1)`, `0 < paperCoeff E (s + 2)`, and `1 < paperCoeff E E.order`,
both `G (s + 3)` and `G (s + 4) - G (s + 3)` are at least `3`. -/
theorem IsZLRS.three_le_min_succ_diff {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hG : IsZLRS s E G) (hs1 : s < paperCoeff E (s + 1))
    (hs2 : 0 < paperCoeff E (s + 2)) (hcL : 1 < paperCoeff E E.order) :
    3 ≤ min (G (s + 3)) (G (s + 4) - G (s + 3)) := by
  have hs2L := order_ge_add_two_of_second_pos hs2
  have h1 := hG.init_small 1 le_rfl (by omega)
  have h2 := hG.two_le_two hs1 hs2
  have h23 := hG.lt_succ hs1 (Or.inr (Or.inl (by omega))) 2 (by omega)
  rcases (by omega : E.order = s + 2 ∨ s + 3 ≤ E.order) with hL2 | hL3_ge
  · have hc2 : 2 ≤ paperCoeff E (s + 2) := by rw [← hL2]; omega
    have hg3 : G (s + 3) = paperCoeff E (s + 1) * G 2 + paperCoeff E (s + 2) := by
      rw [eq_sum_Icc_of_order_lt hG (by omega), hL2, Icc_one_eq_pair, sum_pair_succ]
      simp [show s + 3 - (s + 1) = 2 by omega, show s + 3 - (s + 2) = 1 by omega, h1]
    have hg4 : G (s + 4) = paperCoeff E (s + 1) * G 3 + paperCoeff E (s + 2) * G 2 := by
      rw [eq_sum_Icc_of_order_lt hG (by omega), hL2, Icc_one_eq_pair, sum_pair_succ]
      simp [show s + 4 - (s + 1) = 3 by omega, show s + 4 - (s + 2) = 2 by omega]
    have : paperCoeff E (s + 1) * G 2 + 1 ≤ paperCoeff E (s + 1) * G 3 := by nlinarith
    have : paperCoeff E (s + 2) + 2 ≤ paperCoeff E (s + 2) * G 2 := by nlinarith
    exact le_min (by nlinarith) (by omega)
  · have hg3 : G (s + 3) = paperCoeff E (s + 1) * G 2 + paperCoeff E (s + 2) + 1 := by
      rw [hG.init_mid (s + 3) (by omega) hL3_ge]
      simp only [show ¬ (paperCoeff E (s + 1) ≤ s) by omega, ↓reduceIte,
        show s + 3 = (s + 1) + 2 by omega, Ico_two_eq_pair, sum_pair_succ]
      simp [show s + 1 + 2 - (s + 1) = 2 by omega, show s + 1 + 2 - (s + 1 + 1) = 1 by omega,
        Nat.add_assoc, h1]
    have : paperCoeff E (s + 2) + 1 ≤ paperCoeff E (s + 2) * G 2 := by nlinarith
    rcases (by omega : E.order = s + 3 ∨ s + 4 ≤ E.order) with hL3 | hL4
    · have : 2 ≤ paperCoeff E (s + 3) := by rw [← hL3]; omega
      have hg4 : G (s + 4) =
          paperCoeff E (s + 1) * G 3 + paperCoeff E (s + 2) * G 2 + paperCoeff E (s + 3) := by
        rw [eq_sum_Icc_of_order_lt hG (by omega), hL3,
          show s + 3 = (s + 1) + 2 by omega, Icc_two_eq_triple, sum_triple_succ]
        simp [show s + 4 - (s + 1) = 3 by omega, show s + 4 - (s + 1 + 1) = 2 by omega,
          show s + 4 - (s + 1 + 2) = 1 by omega, Nat.add_assoc, h1]
      have : paperCoeff E (s + 1) * G 2 + 1 ≤ paperCoeff E (s + 1) * G 3 := by nlinarith
      exact le_min (by nlinarith) (by omega)
    · have hg4_ge : paperCoeff E (s + 1) * G 3 + paperCoeff E (s + 2) * G 2 + 1 ≤ G (s + 4) := by
        rw [hG.init_mid (s + 4) (by omega) hL4]
        simp only [show ¬ (paperCoeff E (s + 1) ≤ s) by omega, ↓reduceIte]
        have hsub : ({s + 1, s + 2} : Finset ℕ) ⊆ Finset.Ico (s + 1) (s + 4) := fun i hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ paperCoeff E i * G (s + 4 - i)) hsub
        rw [Finset.sum_pair (by omega), show s + 4 - (s + 1) = 3 by omega,
          show s + 4 - (s + 2) = 2 by omega] at hle; omega
      have : paperCoeff E (s + 1) * G 2 + 2 ≤ paperCoeff E (s + 1) * G 3 := by
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · simp only [Nat.zero_add] at hg3 hs1 hs2 ⊢; nlinarith
        · nlinarith
      exact le_min (by nlinarith) (by omega)

/-- Strict lower bound `1 < min (G (s + 3)) (G (s + 4) - G (s + 3))` under `s < c_{s+1}`,
`0 < c_{s+2}`, and `1 < c_L`. -/
theorem IsZLRS.one_lt_min_succ_diff {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hG : IsZLRS s E G) (hs1 : s < paperCoeff E (s + 1))
    (hs2 : 0 < paperCoeff E (s + 2)) (hcL : 1 < paperCoeff E E.order) :
    1 < min (G (s + 3)) (G (s + 4) - G (s + 3)) :=
  lt_of_lt_of_le (by omega) (hG.three_le_min_succ_diff hs1 hs2 hcL)

/-! ### Fundamental Inequality for Loss of Uniqueness -/

private theorem case_one_general_eq {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hG : IsZLRS s E G) (hs1 : s < paperCoeff E (s + 1)) (hL : E.order = s + 2) :
    (G (2 * s + 4) : ℤ) - (paperCoeff E (s + 1) : ℤ) * (G (s + 4) : ℤ) - (G (s + 3) : ℤ) =
      ((G 2 : ℤ) - (G 3 : ℤ)) * (paperCoeff E (s + 1) : ℤ) ^ 2 +
        (2 - (G 2 : ℤ)) * (paperCoeff E (s + 1) : ℤ) * (paperCoeff E (s + 2) : ℤ) -
        (G 2 : ℤ) * (paperCoeff E (s + 1) : ℤ) := by
  have h1 := hG.init_small 1 le_rfl (by omega)
  have hg2 := hG.s_add_two_eq hs1 (by omega)
  have hg3 : G (s + 3) = paperCoeff E (s + 1) * G 2 + paperCoeff E (s + 2) := by
    rw [eq_sum_Icc_of_order_lt hG (by omega), hL, Icc_one_eq_pair, sum_pair_succ]
    simp [show s + 3 - (s + 1) = 2 by omega, show s + 3 - (s + 2) = 1 by omega, h1]
  have hg4 : G (s + 4) = paperCoeff E (s + 1) * G 3 + paperCoeff E (s + 2) * G 2 := by
    rw [eq_sum_Icc_of_order_lt hG (by omega), hL, Icc_one_eq_pair, sum_pair_succ]
    simp [show s + 4 - (s + 1) = 3 by omega, show s + 4 - (s + 2) = 2 by omega]
  have hg2s4 :
      G (2 * s + 4) = paperCoeff E (s + 1) * G (s + 3) + paperCoeff E (s + 2) * G (s + 2) := by
    rw [eq_sum_Icc_of_order_lt hG (by omega), hL, Icc_one_eq_pair, sum_pair_succ]
    simp [show 2 * s + 4 - (s + 1) = s + 3 by omega, show 2 * s + 4 - (s + 2) = s + 2 by omega]
  rw [hg2s4, hg4, hg3, hg2]; push_cast; ring

/-- Exact algebraic identity in the minimal-order case `E.order = s + 2` with `1 ≤ s`:
`G_{2s+4} - c_{s+1} G_{s+4} - G_{s+3} = (2 - G_3) c_{s+1}^2 - 2 c_{s+1}`. -/
theorem loss_of_uniqueness_case_one_eq {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hG : IsZLRS s E G) (hs : 1 ≤ s) (hs1 : s < paperCoeff E (s + 1))
    (hL : E.order = s + 2) :
    (G (2 * s + 4) : ℤ) - (paperCoeff E (s + 1) : ℤ) * (G (s + 4) : ℤ) - (G (s + 3) : ℤ) =
      (2 - (G 3 : ℤ)) * (paperCoeff E (s + 1) : ℤ) ^ 2 - 2 * (paperCoeff E (s + 1) : ℤ) := by
  rw [case_one_general_eq hG hs1 hL, hG.init_small 2 (by omega) (by omega)]; push_cast; ring

private theorem order_add_one_add_last_le {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hG : IsZLRS s E G) (hs1 : s < paperCoeff E (s + 1))
    (hs2 : 0 < paperCoeff E (s + 2)) :
    G (E.order + 1) + paperCoeff E E.order ≤ G (E.order + 2) := by
  have hs2L := order_ge_add_two_of_second_pos hs2
  have h1 := hG.init_small 1 le_rfl (by omega)
  have h2 := hG.two_le_two hs1 hs2
  have hIcc : Finset.Icc 1 E.order = insert E.order (Finset.Ico 1 E.order) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hG.eq_rec_of_order_lt (by omega : E.order < E.order + 1),
    hG.eq_rec_of_order_lt (by omega : E.order < E.order + 2), hIcc,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Nat.add_sub_cancel_left, show E.order + 2 - E.order = 2 by omega, h1, mul_one]
  have hsum : ∑ i ∈ Finset.Ico 1 E.order, paperCoeff E i * G (E.order + 1 - i) ≤
      ∑ i ∈ Finset.Ico 1 E.order, paperCoeff E i * G (E.order + 2 - i) :=
    Finset.sum_le_sum fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; rw [show E.order + 2 - i = (E.order + 1 - i) + 1 by omega]
      exact Nat.mul_le_mul_left _ (hG.le_succ (by omega) (E.order + 1 - i) (by omega))
  have : paperCoeff E E.order + paperCoeff E E.order ≤ paperCoeff E E.order * G 2 := by nlinarith
  omega

private theorem order_add_last_le_succ {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hG : IsZLRS s E G) (hs1 : s < paperCoeff E (s + 1)) (hs2L : s + 2 ≤ E.order) :
    G E.order + paperCoeff E E.order ≤ G (E.order + 1) + 1 := by
  have h1 := hG.init_small 1 le_rfl (by omega)
  rw [hG.init_mid E.order hs2L le_rfl, eq_sum_Icc_of_order_lt hG (by omega : E.order < E.order + 1)]
  simp only [show ¬ (paperCoeff E (s + 1) ≤ s) by omega, ↓reduceIte]
  have hIcc : Finset.Icc (s + 1) E.order = insert E.order (Finset.Ico (s + 1) E.order) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel_left, h1, mul_one]
  have hsum : ∑ i ∈ Finset.Ico (s + 1) E.order, paperCoeff E i * G (E.order - i) ≤
      ∑ i ∈ Finset.Ico (s + 1) E.order, paperCoeff E i * G (E.order + 1 - i) :=
    Finset.sum_le_sum fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; rw [show E.order + 1 - i = (E.order - i) + 1 by omega]
      exact Nat.mul_le_mul_left _ (hG.le_succ (by omega) (E.order - i) (by omega))
  omega

private theorem eq_reindexed_sum_add_last {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hG : IsZLRS s E G) (hs2L : s + 2 ≤ E.order) {m : ℕ} (hm : 1 ≤ m) :
    G (s + E.order + m) =
      (∑ k ∈ Finset.Ico 1 (E.order - s), paperCoeff E (s + k) * G (E.order + m - k)) +
        paperCoeff E E.order * G (s + m) := by
  rw [eq_sum_Icc_of_order_lt hG (by omega : E.order < s + E.order + m)]
  have hbij : ∑ i ∈ Finset.Icc (s + 1) E.order, paperCoeff E i * G (s + E.order + m - i) =
      ∑ k ∈ Finset.Icc 1 (E.order - s), paperCoeff E (s + k) * G (E.order + m - k) :=
    Finset.sum_bij (fun i _ ↦ i - s)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun k hk ↦ ⟨s + k, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩) fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      rw [show s + (i - s) = i by omega, show E.order + m - (i - s) = s + E.order + m - i by omega]
  have hIcc : Finset.Icc 1 (E.order - s) = insert (E.order - s) (Finset.Ico 1 (E.order - s)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hbij, hIcc, Finset.sum_insert (by simp), show s + (E.order - s) = E.order by omega,
    show E.order + m - (E.order - s) = s + m by omega, Nat.add_comm]

private theorem Ico_one_split_two {M : ℕ} (hM : 3 ≤ M) :
    Finset.Ico 1 M = insert 1 (insert 2 (Finset.Ico 3 M)) := by
  ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega

/-- Fundamental strict inequality for loss of uniqueness: for every `s`-deep ZLRS satisfying
`s < paperCoeff E (s + 1)`, `0 < paperCoeff E (s + 2)`, and `1 < paperCoeff E E.order`,
`G (s + E.order + 2) - ∑_{k=1}^{E.order - s - 1} c_{s+k} G (E.order + 3 - k) - G (s + 3) < 0`. -/
theorem loss_of_uniqueness_lemma {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hG : IsZLRS s E G) (hs1 : s < paperCoeff E (s + 1))
    (hs2 : 0 < paperCoeff E (s + 2)) (hcL : 1 < paperCoeff E E.order) :
    (G (s + E.order + 2) : ℤ) -
        (∑ k ∈ Finset.Ico 1 (E.order - s),
          (paperCoeff E (s + k) : ℤ) * (G (E.order + 3 - k) : ℤ)) -
        (G (s + 3) : ℤ) < 0 := by
  have hs2L := order_ge_add_two_of_second_pos hs2
  rcases (by omega : E.order = s + 2 ∨ s + 3 ≤ E.order) with hL2 | hL3
  · have hsum_one : (∑ k ∈ Finset.Ico 1 (E.order - s),
          (paperCoeff E (s + k) : ℤ) * (G (E.order + 3 - k) : ℤ)) =
        (paperCoeff E (s + 1) : ℤ) * (G (s + 4) : ℤ) := by
      rw [show E.order - s = 2 by omega, Nat.Ico_succ_singleton, Finset.sum_singleton,
        show E.order + 3 - 1 = s + 4 by omega]
    rw [show s + E.order + 2 = 2 * s + 4 by omega, hsum_one, case_one_general_eq hG hs1 hL2]
    have h2 : (2 : ℤ) ≤ G 2 := by exact_mod_cast hG.two_le_two hs1 hs2
    have h23 : (G 2 : ℤ) < G 3 := by
      exact_mod_cast hG.lt_succ hs1 (Or.inr (Or.inl (by omega))) 2 (by omega)
    have hcs1 : (1 : ℤ) ≤ paperCoeff E (s + 1) := by exact_mod_cast (by omega : 1 ≤ _)
    have hcs2 : (0 : ℤ) ≤ paperCoeff E (s + 2) := Nat.cast_nonneg _
    have : (2 - (G 2 : ℤ)) * (paperCoeff E (s + 1) : ℤ) * (paperCoeff E (s + 2) : ℤ) ≤ 0 := by
      have := mul_nonneg (show (0 : ℤ) ≤ G 2 - 2 by linarith)
        (mul_nonneg (show (0 : ℤ) ≤ paperCoeff E (s + 1) by linarith) hcs2)
      linarith
    nlinarith
  · suffices hnat : G (s + E.order + 2) <
        (∑ k ∈ Finset.Ico 1 (E.order - s), paperCoeff E (s + k) * G (E.order + 3 - k)) +
          G (s + 3) by
      have hcast : ((G (s + E.order + 2) : ℕ) : ℤ) <
          (((∑ k ∈ Finset.Ico 1 (E.order - s), paperCoeff E (s + k) * G (E.order + 3 - k)) +
            G (s + 3) : ℕ) : ℤ) := by exact_mod_cast hnat
      push_cast at hcast; linarith
    rw [eq_reindexed_sum_add_last hG hs2L (m := 2) (by omega), hG.s_add_two_eq hs1 hs2L,
      Ico_one_split_two (by omega : 3 ≤ E.order - s), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [show E.order + 2 - 1 = E.order + 1 by omega,
      show E.order + 2 - 2 = E.order by omega, show E.order + 3 - 1 = E.order + 2 by omega,
      show E.order + 3 - 2 = E.order + 1 by omega]
    have hk1 :
        paperCoeff E (s + 1) * G (E.order + 1) + paperCoeff E (s + 1) * paperCoeff E E.order ≤
          paperCoeff E (s + 1) * G (E.order + 2) := by
      have := Nat.mul_le_mul_left (paperCoeff E (s + 1)) (order_add_one_add_last_le hG hs1 hs2)
      rwa [Nat.left_distrib] at this
    have hk2 : paperCoeff E (s + 2) * G E.order + paperCoeff E E.order ≤
        paperCoeff E (s + 2) * G (E.order + 1) + 1 := by
      have := Nat.mul_le_mul_left (paperCoeff E (s + 2)) (order_add_last_le_succ hG hs1 hs2L)
      nlinarith
    have htail : ∑ k ∈ Finset.Ico 3 (E.order - s), paperCoeff E (s + k) * G (E.order + 2 - k) ≤
        ∑ k ∈ Finset.Ico 3 (E.order - s), paperCoeff E (s + k) * G (E.order + 3 - k) :=
      Finset.sum_le_sum fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [show E.order + 3 - k = (E.order + 2 - k) + 1 by omega]
        exact Nat.mul_le_mul_left _ (hG.le_succ (by omega) (E.order + 2 - k) (by omega))
    have hg3 : 3 ≤ G (s + 3) := le_trans (hG.three_le_min_succ_diff hs1 hs2 hcL) (min_le_left _ _)
    nlinarith

/-! ### Interval Placement and Loss of Uniqueness Theorem -/

/-- The base sum `c_{s+1} G_{L+2} + ⋯ + c_{L-1} G_{s+4} + G_{s+3}` appearing in the
loss-of-uniqueness construction. -/
def lossBaseSum (s : ℕ) (E : LinearRecurrence ℕ) (G : ℕ → ℕ) : ℕ :=
  (∑ k ∈ Finset.Ico 1 (E.order - s), paperCoeff E (s + k) * G (E.order + 3 - k)) + G (s + 3)

/-- Definitional specification of `lossBaseSum`. -/
theorem lossBaseSum_def (s : ℕ) (E : LinearRecurrence ℕ) (G : ℕ → ℕ) :
    lossBaseSum s E G =
      (∑ k ∈ Finset.Ico 1 (E.order - s), paperCoeff E (s + k) * G (E.order + 3 - k)) +
        G (s + 3) := by rfl

/-- Under `s < c_{s+1}`, `0 < c_{s+2}`, and `1 < c_L`, `G (E.order + s + 2) < lossBaseSum s E G`. -/
theorem lt_lossBaseSum {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} [IsZLRR s E]
    (hG : IsZLRS s E G) (hs1 : s < paperCoeff E (s + 1)) (hs2 : 0 < paperCoeff E (s + 2))
    (hcL : 1 < paperCoeff E E.order) :
    G (E.order + s + 2) < lossBaseSum s E G := by
  have hlem := loss_of_uniqueness_lemma hG hs1 hs2 hcL
  rw [lossBaseSum_def, show E.order + s + 2 = s + E.order + 2 by omega]
  by_contra hge
  have hcast : (((∑ k ∈ Finset.Ico 1 (E.order - s), paperCoeff E (s + k) * G (E.order + 3 - k)) +
      G (s + 3) : ℕ) : ℤ) ≤ (G (s + E.order + 2) : ℤ) := by exact_mod_cast Nat.le_of_not_lt hge
  push_cast at hcast; linarith

/-- Whenever `0 < x` and `x < min (G (s + 3)) (G (s + 4) - G (s + 3))`, the integer
`N = lossBaseSum s E G + x` lies strictly between `G (E.order + s + 2)` and
`G (E.order + s + 3)`. -/
theorem lossBaseSum_add_mem_Ioo {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ} [IsZLRR s E]
    (hG : IsZLRS s E G) (hs1 : s < paperCoeff E (s + 1)) (hs2 : 0 < paperCoeff E (s + 2))
    (hcL : 1 < paperCoeff E E.order) {x : ℕ} (hx_pos : 0 < x)
    (hx_lt : x < min (G (s + 3)) (G (s + 4) - G (s + 3))) :
    G (E.order + s + 2) < lossBaseSum s E G + x ∧
      lossBaseSum s E G + x < G (E.order + s + 3) := by
  have hs2L := order_ge_add_two_of_second_pos hs2
  have hlow := lt_lossBaseSum hG hs1 hs2 hcL
  refine ⟨by omega, ?_⟩
  have hx_g3 : x < G (s + 3) := lt_of_lt_of_le hx_lt (min_le_left _ _)
  rw [show E.order + s + 3 = s + E.order + 3 by omega,
    eq_reindexed_sum_add_last hG hs2L (m := 3) (by omega), lossBaseSum_def]
  have := Nat.mul_le_mul_right (G (s + 3)) (by omega : 2 ≤ paperCoeff E E.order); omega

private def lossCandidate (E : LinearRecurrence ℕ) (l : ℕ) (u : List ℕ) : List ℕ :=
  (List.range (E.order - 1)).map (fun i ↦ paperCoeff E (i + 1)) ++ 1 :: List.replicate l 0 ++ u

private theorem isZLRSRep_lossCandidate {s : ℕ} {E : LinearRecurrence ℕ}
    (hs2L : s + 2 ≤ E.order) (hcL : 1 < paperCoeff E E.order) (l : ℕ) {u : List ℕ}
    (hu : IsZLRSRep s E u) : IsZLRSRep s E (lossCandidate E l u) :=
  IsZLRSRep.cond3 (by omega : s ≤ E.order - 1) (by omega : E.order - 1 < E.order)
    (by rwa [show E.order - 1 + 1 = E.order by omega]) hu

private theorem length_lossCandidate {s : ℕ} {E : LinearRecurrence ℕ}
    (hs2L : s + 2 ≤ E.order) {l : ℕ} {u : List ℕ} (hlen : l + u.length = s + 2) :
    (lossCandidate E l u).length = E.order + s + 2 := by
  simp only [lossCandidate, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_replicate]; omega

private theorem evalSeq_lossCandidate {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hs2L : s + 2 ≤ E.order) {l : ℕ} {u : List ℕ} (hlen : l + u.length = s + 2) :
    evalSeq G (lossCandidate E l u) = lossBaseSum s E G + evalSeq G u := by
  have hassoc : lossCandidate E l u =
      (List.range (E.order - 1)).map (fun i ↦ paperCoeff E (i + 1)) ++
        (1 :: (List.replicate l 0 ++ u)) := by simp [lossCandidate, List.append_assoc]
  rw [hassoc, evalSeq_prefixCoeffs_append]
  have hvlen : (1 :: (List.replicate l 0 ++ u)).length = s + 3 := by
    simp only [List.length_cons, List.length_append, List.length_replicate]; omega
  rw [hvlen, evalSeq_cons, List.length_append, List.length_replicate,
    evalSeq_replicate_zero_append, one_mul, show l + u.length + 1 = s + 3 by omega]
  have hcongr :
      ∑ k ∈ Finset.Icc 1 (E.order - 1), paperCoeff E k * G (E.order - 1 + (s + 3) + 1 - k) =
        ∑ k ∈ Finset.Icc 1 (E.order - 1), paperCoeff E k * G (E.order + s + 3 - k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [show E.order - 1 + (s + 3) + 1 - k = E.order + s + 3 - k by omega]
  have hsub : ∑ k ∈ Finset.Icc 1 (E.order - 1), paperCoeff E k * G (E.order + s + 3 - k) =
      ∑ k ∈ Finset.Icc (s + 1) (E.order - 1), paperCoeff E k * G (E.order + s + 3 - k) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ s + 1)) fun k hk hnk ↦ ?_
    rw [Finset.mem_Icc] at hk hnk; rw [IsZLRR.zero_prefix (s := s) k hk.1 (by omega), zero_mul]
  have hbij : ∑ k ∈ Finset.Icc (s + 1) (E.order - 1), paperCoeff E k * G (E.order + s + 3 - k) =
      ∑ j ∈ Finset.Ico 1 (E.order - s), paperCoeff E (s + j) * G (E.order + 3 - j) :=
    Finset.sum_bij (fun k _ ↦ k - s)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨s + j, by rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega, by omega⟩)
      fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [show s + (k - s) = k by omega, show E.order + 3 - (k - s) = E.order + s + 3 - k by omega]
  rw [hcongr, hsub, hbij, lossBaseSum_def, Nat.add_assoc]

private theorem coeffAtIndex_lossCandidate (E : LinearRecurrence ℕ) (l : ℕ) (u : List ℕ)
    {k : ℕ} (hk : k ≤ u.length) : coeffAtIndex (lossCandidate E l u) k = coeffAtIndex u k := by
  simp only [lossCandidate, coeffAtIndex_append, hk, ↓reduceIte]

private theorem map_range_eq_replicate_zero {s : ℕ} {E : LinearRecurrence ℕ} [IsZLRR s E] :
    ((List.range s).map fun i ↦ paperCoeff E (i + 1)) = List.replicate s 0 := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  exact IsZLRR.zero_prefix (s := s) (i + 1) (Nat.succ_pos i) hi1

/-- Loss of uniqueness of legal decompositions for `s`-deep Zero Linear Recurrence Sequences of
positive depth `1 ≤ s`: whenever `s < paperCoeff E (s + 1)`, `0 < paperCoeff E (s + 2)`, and
`1 < paperCoeff E E.order`, there exists a positive integer `N` strictly between
`G (E.order + s + 2)` and `G (E.order + s + 3)` admitting two legal decompositions of length
`E.order + s + 2` with distinct 1-indexed coefficient functions. -/
theorem loss_of_uniqueness_zlrs {s : ℕ} {E : LinearRecurrence ℕ} {G : ℕ → ℕ}
    [IsZLRR s E] (hG : IsZLRS s E G) (hs : 1 ≤ s) (hs1 : s < paperCoeff E (s + 1))
    (hs2 : 0 < paperCoeff E (s + 2)) (hcL : 1 < paperCoeff E E.order) :
    ∃ N d₁ d₂, 1 ≤ N ∧
      G (E.order + s + 2) < N ∧ N < G (E.order + s + 3) ∧
      IsZLRSRep s E d₁ ∧ IsZLRSRep s E d₂ ∧
      d₁.length = E.order + s + 2 ∧ d₂.length = E.order + s + 2 ∧
      evalSeq G d₁ = N ∧ evalSeq G d₂ = N ∧
      coeffAtIndex d₁ ≠ coeffAtIndex d₂ := by
  have hs2L := order_ge_add_two_of_second_pos hs2
  have h1 := hG.init_small 1 le_rfl (by omega)
  have h2 := hG.init_small 2 (by omega) (by omega)
  by_cases hcase : 2 < paperCoeff E (s + 1) ∨ s + 2 < E.order
  · have hmin := lt_of_lt_of_le (by omega : 2 < 3) (hG.three_le_min_succ_diff hs1 hs2 hcL)
    have hIoo := lossBaseSum_add_mem_Ioo hG hs1 hs2 hcL (x := 2) (by omega) hmin
    let u₁ : List ℕ := 1 :: List.replicate 1 0
    let u₂ : List ℕ := List.replicate s 0 ++ [2]
    have hu₂_rep : IsZLRSRep s E u₂ := by
      by_cases hgt : 2 < paperCoeff E (s + 1)
      · have h3 := IsZLRSRep.cond3 (s := s) (E := E) (p := s) (b := 2) (l := 0) (t := [])
          le_rfl IsZLRR.succ_le_order hgt IsZLRSRep.nil
        rw [map_range_eq_replicate_zero] at h3; simpa [u₂] using h3
      · have hlt := hcase.resolve_left hgt
        have hc_eq : paperCoeff E (s + 1) = 2 := by omega
        have h2c := IsZLRSRep.cond2 (s := s) (E := E) (m := s + 1) (by omega) (by omega)
        rw [List.range_succ, List.map_append, map_range_eq_replicate_zero, List.map_singleton,
          hc_eq] at h2c; exact h2c
    refine ⟨lossBaseSum s E G + 2, lossCandidate E s u₁, lossCandidate E 1 u₂,
      by omega, hIoo.1, hIoo.2, isZLRSRep_lossCandidate hs2L hcL s (IsZLRSRep.cond1 1),
      isZLRSRep_lossCandidate hs2L hcL 1 hu₂_rep, length_lossCandidate hs2L (by simp [u₁]),
      length_lossCandidate hs2L (by simp [u₂]; omega), ?_, ?_, ?_⟩
    · rw [evalSeq_lossCandidate hs2L (by simp [u₁])]; simp [u₁, h2]
    · rw [evalSeq_lossCandidate hs2L (by simp [u₂]; omega)]; simp [u₂, h1]
    · intro heq; have hne := congrFun heq 1
      rw [coeffAtIndex_lossCandidate E s u₁ (by simp [u₁]),
        coeffAtIndex_lossCandidate E 1 u₂ (by simp [u₂])] at hne
      simp [u₁, u₂, coeffAtIndex_cons] at hne
  · push Not at hcase
    have hs_eq : s = 1 := by omega
    subst hs_eq
    have hsd := hG.s_add_two_eq hs1 hs2L
    simp only [Nat.reduceAdd] at hs1 hs2 hs2L hcase hsd
    have hc2_eq : paperCoeff E 2 = 2 := by omega
    have hL_eq : E.order = 3 := by omega
    have hg3 : G 3 = 3 := by omega
    have hg4 : G 4 = 4 + paperCoeff E 3 := by
      rw [eq_sum_Icc_of_order_lt hG (by omega : E.order < 4), hL_eq,
        show (3 : ℕ) = 2 + 1 from rfl, Icc_one_eq_pair, sum_pair_succ, hc2_eq]
      simp [h2, h1]
    have hg5 : G 5 = 6 + 2 * paperCoeff E 3 := by
      rw [eq_sum_Icc_of_order_lt hG (by omega : E.order < 5), hL_eq,
        show (3 : ℕ) = 2 + 1 from rfl, Icc_one_eq_pair, sum_pair_succ, hc2_eq]
      simp [hg3, h2]; omega
    have hc3_gt : 1 < paperCoeff E 3 := by rwa [← hL_eq]
    have hmin : 3 < min (G (1 + 3)) (G (1 + 4) - G (1 + 3)) := by
      simp only [Nat.reduceAdd]; exact lt_min (by omega) (by omega)
    have hIoo := lossBaseSum_add_mem_Ioo hG hs1 hs2 hcL (x := 3) (by omega) hmin
    let u₁ : List ℕ := 1 :: List.replicate 2 0
    let u₂ : List ℕ := [0, 1, 1]
    have hu₂_rep : IsZLRSRep 1 E u₂ := by
      have h3 := IsZLRSRep.cond3 (s := 1) (E := E) (p := 1) (b := 1) (l := 0)
        (t := 1 :: List.replicate 0 0) le_rfl (by omega) (by omega) (IsZLRSRep.cond1 0)
      rw [map_range_eq_replicate_zero] at h3; simpa [u₂] using h3
    refine ⟨lossBaseSum 1 E G + 3, lossCandidate E 0 u₁, lossCandidate E 0 u₂,
      by omega, hIoo.1, hIoo.2, isZLRSRep_lossCandidate hs2L hcL 0 (IsZLRSRep.cond1 2),
      isZLRSRep_lossCandidate hs2L hcL 0 hu₂_rep, length_lossCandidate hs2L (by simp [u₁]),
      length_lossCandidate hs2L (by simp [u₂]), ?_, ?_, ?_⟩
    · rw [evalSeq_lossCandidate hs2L (by simp [u₁])]; simp [u₁, hg3]
    · rw [evalSeq_lossCandidate hs2L (by simp [u₂])]; simp [u₂, h2, h1]
    · intro heq; have hne := congrFun heq 1
      rw [coeffAtIndex_lossCandidate E 0 u₁ (by simp [u₁]),
        coeffAtIndex_lossCandidate E 0 u₂ (by simp [u₂])] at hne
      simp [u₁, u₂, coeffAtIndex_cons] at hne

/-! ### Counterexample to Loss of Uniqueness at Depth Zero -/

/-- The `0`-deep Zero Linear Recurrence Relation of order `2` with `c_1 = 1` and `c_2 = 2`,
generating the powers-of-two sequence `G_n = 2^{n-1}`. -/
def binaryZeroDeepRec : LinearRecurrence ℕ :=
  ofPaperCoeffs 2 (fun k ↦ if k = 1 then 1 else if k = 2 then 2 else 0)

/-- Definitional specification of `binaryZeroDeepRec`. -/
theorem binaryZeroDeepRec_def :
    binaryZeroDeepRec =
      ofPaperCoeffs 2 (fun k ↦ if k = 1 then 1 else if k = 2 then 2 else 0) := by rfl

/-- The order of `binaryZeroDeepRec` is `2`. -/
@[simp, grind =]
theorem binaryZeroDeepRec_order : binaryZeroDeepRec.order = 2 := by simp [binaryZeroDeepRec_def]

/-- First paper coefficient of `binaryZeroDeepRec`: `c_1 = 1`. -/
@[simp, grind =]
theorem paperCoeff_binaryZeroDeepRec_one : paperCoeff binaryZeroDeepRec 1 = 1 := by
  simp [binaryZeroDeepRec_def]

/-- Second paper coefficient of `binaryZeroDeepRec`: `c_2 = 2`. -/
@[simp, grind =]
theorem paperCoeff_binaryZeroDeepRec_two : paperCoeff binaryZeroDeepRec 2 = 2 := by
  simp [binaryZeroDeepRec_def]

/-- `binaryZeroDeepRec` is a valid `0`-deep Zero Linear Recurrence Relation. -/
instance instIsZLRR_binaryZeroDeepRec : IsZLRR 0 binaryZeroDeepRec := by
  rw [binaryZeroDeepRec_def]
  exact isZLRR_zero_of_isPLRR (isPLRR_ofPaperCoeffs (by decide) (by decide) (by decide))

/-- `binaryZeroDeepRec` satisfies all coefficient hypotheses `s < c_{s+1}`, `0 < c_{s+2}`, and
`1 < c_L` at depth `s = 0`. -/
theorem binaryZeroDeepRec_hypotheses :
    0 < paperCoeff binaryZeroDeepRec (0 + 1) ∧
      0 < paperCoeff binaryZeroDeepRec (0 + 2) ∧
      1 < paperCoeff binaryZeroDeepRec binaryZeroDeepRec.order := by simp

/-- Closed-form formula `zlrsSeq 0 binaryZeroDeepRec n = 2 ^ (n - 1)` for every `n ≥ 1`. -/
theorem zlrsSeq_binaryZeroDeepRec :
    ∀ n, 1 ≤ n → zlrsSeq 0 binaryZeroDeepRec n = 2 ^ (n - 1) := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
    · simp
    · rw [zlrsSeq_of_mid (by omega) (by simp)]; simp
    · rw [zlrsSeq_of_order_lt (by omega) (by simp; omega), binaryZeroDeepRec_order,
        Icc_one_eq_pair, sum_pair_succ, paperCoeff_binaryZeroDeepRec_one,
        paperCoeff_binaryZeroDeepRec_two, ih (n - 1) (by omega) (by omega),
        ih (n - 2) (by omega) (by omega)]
      have hpow1 : 2 * 2 ^ (n - 2 - 1) = 2 ^ (n - 1 - 1) := by
        rw [← pow_succ', show n - 2 - 1 + 1 = n - 1 - 1 by omega]
      have hpow2 : 2 ^ (n - 1 - 1) + 2 ^ (n - 1 - 1) = 2 ^ (n - 1) := by
        rw [← Nat.two_mul, ← pow_succ', show n - 1 - 1 + 1 = n - 1 by omega]
      simpa [one_mul, hpow1] using hpow2

private theorem mem_le_one_of_isZLRSRep_binaryZeroDeepRec {a : List ℕ}
    (ha : IsZLRSRep 0 binaryZeroDeepRec a) : ∀ x ∈ a, x ≤ 1 := by
  induction ha with
  | nil => intro _ hx; simp at hx
  | cond1 k =>
    intro x hx; simp only [List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ <;> omega
  | @cond2 m hsm hmL =>
    simp only [binaryZeroDeepRec_order] at hmL
    obtain rfl : m = 1 := by omega
    intro x hx; simp at hx; omega
  | @cond3 p b l t _ hp hb _ ih =>
    simp only [binaryZeroDeepRec_order] at hp
    intro x hx
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.mem_replicate] at hx
    rcases hx with (⟨i, hi, hxeq⟩ | (rfl | ⟨_, rfl⟩)) | hxt
    · rw [← hxeq, show i = 0 by omega]; simp
    · rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> simp at hb <;> omega
    · omega
    · exact ih x hxt

/-- Every legal decomposition for `binaryZeroDeepRec` has 1-indexed coefficients at most `1`. -/
theorem coeffAtIndex_le_one_of_isZLRSRep_binaryZeroDeepRec {a : List ℕ}
    (ha : IsZLRSRep 0 binaryZeroDeepRec a) (k : ℕ) : coeffAtIndex a k ≤ 1 := by
  rw [coeffAtIndex_def]
  split_ifs with h
  · exact mem_le_one_of_isZLRSRep_binaryZeroDeepRec ha _ (List.getElem_mem _)
  · omega

private theorem sum_two_pow_lt (K : ℕ) : ∑ k ∈ Finset.Icc 1 K, 2 ^ (k - 1) < 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel, pow_succ']; omega

private theorem eq_of_binary_sum_eq {f g : ℕ → ℕ} (hf : ∀ k, f k ≤ 1) (hg : ∀ k, g k ≤ 1) :
    ∀ K, ∑ k ∈ Finset.Icc 1 K, f k * 2 ^ (k - 1) = ∑ k ∈ Finset.Icc 1 K, g k * 2 ^ (k - 1) →
      ∀ k, 1 ≤ k → k ≤ K → f k = g k := by
  intro K; induction K with
  | zero => intro _ k hk1 hk0; omega
  | succ K ih =>
    intro hsum
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Nat.add_sub_cancel] at hsum
    have hlt_f : ∑ k ∈ Finset.Icc 1 K, f k * 2 ^ (k - 1) < 2 ^ K :=
      lt_of_le_of_lt
        (Finset.sum_le_sum fun k _ ↦ by simpa using Nat.mul_le_mul_right (2 ^ (k - 1)) (hf k))
        (sum_two_pow_lt K)
    have hlt_g : ∑ k ∈ Finset.Icc 1 K, g k * 2 ^ (k - 1) < 2 ^ K :=
      lt_of_le_of_lt
        (Finset.sum_le_sum fun k _ ↦ by simpa using Nat.mul_le_mul_right (2 ^ (k - 1)) (hg k))
        (sum_two_pow_lt K)
    have htop : f (K + 1) = g (K + 1) := by
      have hfK := hf (K + 1); have hgK := hg (K + 1)
      rcases (by omega : f (K + 1) = 0 ∨ f (K + 1) = 1) with hf0 | hf1 <;>
        rcases (by omega : g (K + 1) = 0 ∨ g (K + 1) = 1) with hg0 | hg1
      · omega
      · simp [hf0, hg1] at hsum; omega
      · simp [hf1, hg0] at hsum; omega
      · omega
    have htail :
        ∑ k ∈ Finset.Icc 1 K, f k * 2 ^ (k - 1) = ∑ k ∈ Finset.Icc 1 K, g k * 2 ^ (k - 1) := by
      rw [htop] at hsum; omega
    intro k hk1 hk
    rcases (by omega : k ≤ K ∨ k = K + 1) with hkK | rfl
    · exact ih htail k hk1 hkK
    · exact htop

private theorem evalSeq_binaryZeroDeepRec_eq_sum {G : ℕ → ℕ}
    (hG : IsZLRS 0 binaryZeroDeepRec G) (d : List ℕ) {K : ℕ} (hK : d.length ≤ K) :
    evalSeq G d = ∑ k ∈ Finset.Icc 1 K, coeffAtIndex d k * 2 ^ (k - 1) := by
  rw [evalSeq_eq_sum_coeffAtIndex]
  have hsub : ∑ k ∈ Finset.Icc 1 d.length, coeffAtIndex d k * G k =
      ∑ k ∈ Finset.Icc 1 K, coeffAtIndex d k * G k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hK) fun k hk hnk ↦ ?_
    rw [Finset.mem_Icc] at hk hnk; rw [coeffAtIndex_eq_zero_of_gt (by omega), zero_mul]
  rw [hsub]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [hG.eq_zlrsSeq k hk.1, zlrsSeq_binaryZeroDeepRec k hk.1]

/-- Uniqueness of legal decompositions for `binaryZeroDeepRec`: any two legal decompositions
evaluating to the same integer have identical 1-indexed coefficient functions. -/
theorem binaryZeroDeepRec_coeffAtIndex_unique {G : ℕ → ℕ}
    (hG : IsZLRS 0 binaryZeroDeepRec G) {d₁ d₂ : List ℕ}
    (hd₁ : IsZLRSRep 0 binaryZeroDeepRec d₁) (hd₂ : IsZLRSRep 0 binaryZeroDeepRec d₂)
    (heval : evalSeq G d₁ = evalSeq G d₂) : coeffAtIndex d₁ = coeffAtIndex d₂ := by
  let K : ℕ := max d₁.length d₂.length
  rw [evalSeq_binaryZeroDeepRec_eq_sum hG d₁ (le_max_left _ _),
    evalSeq_binaryZeroDeepRec_eq_sum hG d₂ (le_max_right _ _)] at heval
  have heq := eq_of_binary_sum_eq (coeffAtIndex_le_one_of_isZLRSRep_binaryZeroDeepRec hd₁)
    (coeffAtIndex_le_one_of_isZLRSRep_binaryZeroDeepRec hd₂) K heval
  ext k
  rcases (by omega : k = 0 ∨ (1 ≤ k ∧ k ≤ K) ∨ K < k) with rfl | ⟨hk1, hkK⟩ | hkgt
  · simp
  · exact heq k hk1 hkK
  · rw [coeffAtIndex_eq_zero_of_gt (lt_of_le_of_lt (le_max_left _ _) hkgt),
      coeffAtIndex_eq_zero_of_gt (lt_of_le_of_lt (le_max_right _ _) hkgt)]

/-- Genuine-carrier `s = 0` counterexample showing that `binaryZeroDeepRec` admits no positive
integer with two distinct legal decompositions, demonstrating that positive depth `1 ≤ s` is
essential in `loss_of_uniqueness_zlrs`. -/
theorem not_loss_of_uniqueness_binaryZeroDeepRec {G : ℕ → ℕ}
    (hG : IsZLRS 0 binaryZeroDeepRec G) :
    ¬ ∃ N d₁ d₂, 1 ≤ N ∧
      IsZLRSRep 0 binaryZeroDeepRec d₁ ∧ IsZLRSRep 0 binaryZeroDeepRec d₂ ∧
      evalSeq G d₁ = N ∧ evalSeq G d₂ = N ∧
      coeffAtIndex d₁ ≠ coeffAtIndex d₂ := by
  rintro ⟨_, d₁, d₂, _, hd₁, hd₂, he₁, he₂, hne⟩
  exact hne (binaryZeroDeepRec_coeffAtIndex_unique hG hd₁ hd₂ (he₁.trans he₂.symm))

end Papers.arxiv_2001_08455
