module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude-Alexandre Simonetti, "A new
   mathematical symbol : the termirial", arXiv:2005.00348 (v1),
   https://arxiv.org/abs/2005.00348, DOI: https://doi.org/10.13140/RG.2.2.11756.31363. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Termirials: Basic Definitions and Low-Order Identities

This module formalizes Section I of Claude-Alexandre Simonetti's paper *A new mathematical symbol :
the termirial* (`arXiv:2005.00348v1`), defining the first termirial (triangular numbers), the
second termirial (tetrahedral numbers), and the general $p$-th iterated termirial, and establishing
their closed-form formulas and additive identities under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2005_00348.termirial`: The first termirial
  $n \overset{|}{\scriptstyle{+}} = \sum_{i=1}^n i$.
- `Papers.arxiv_2005_00348.termirial_eq_choose_two`: Closed form
  $n \overset{|}{\scriptstyle{+}} = \binom{n+1}{2}$.
- `Papers.arxiv_2005_00348.termirial_add`: Additive identity
  $(n+m)\overset{|}{\scriptstyle{+}} = n\overset{|}{\scriptstyle{+}} + n m +
  m\overset{|}{\scriptstyle{+}}$.
- `Papers.arxiv_2005_00348.secondTermirial`: The second termirial
  $n \overset{(2)}{\overset{|}{\scriptstyle{+}}} = \sum_{k=1}^n k \overset{|}{\scriptstyle{+}}$.
- `Papers.arxiv_2005_00348.secondTermirial_eq_choose_three`: Closed form
  $n \overset{(2)}{\overset{|}{\scriptstyle{+}}} = \binom{n+2}{3}$.
- `Papers.arxiv_2005_00348.secondTermirial_add`: Additive identity for the second termirial.
- `Papers.arxiv_2005_00348.iteratedTermirialNat` and
  `Papers.arxiv_2005_00348.iteratedTermirial`: The $p$-th iterated termirial
  $n \overset{(p)}{\overset{|}{\scriptstyle{+}}}$ for $p \in \{-1\} \cup \mathbb{N}$.

## Source correspondence

- Section I.A (Reminder): `factorial_eq_prod_Icc`, `factorial_zero_eq`,
  `choose_mul_factorial_eq`, `choose_eq_factorial_div_rat`.
- Section I.B (From factorial to termirial): `termirial`, `termirial_eq_div_two`,
  `termirial_eq_choose_two`, `termirial_eq_choose_sub_one`.
- Section I.C (Remarkable identity): `termirial_add`.
- Section I.D (Intellectual path): `choose_five_two_eq_termirial_four`,
  `choose_five_three_eq_sum_termirial`, `secondTermirial`, `secondTermirial_eq_double_sum`,
  `secondTermirial_eq_sum_div_two`, `secondTermirial_eq_choose_three`,
  `secondTermirial_eq_choose_sub_one`, `secondTermirial_eq_div_six`.
- Section I.E (Remarkable identity of the $2^{\mathrm{nd}}$ termirial): `secondTermirial_add`.

## Formalization notes

None in Section I; see `README.md` (`## Formalization Notes`) for notes on Sections II.A and III.B.
-/

public section

namespace Papers.arxiv_2005_00348

open scoped Nat

/-! ### Section 1.1: Binomial Coefficients and Factorial -/

/-- Product representation of the factorial: $n! = \prod_{i=1}^n i$. -/
theorem factorial_eq_prod_Icc (n : ℕ) : n ! = ∏ i ∈ Finset.Icc 1 n, i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ih, Nat.mul_comm]

/-- Base value $0! = 1$. -/
theorem factorial_zero_eq : (0 : ℕ)! = 1 :=
  Nat.factorial_zero

/-- Multiplicative binomial-factorial identity $\binom{n}{p} \cdot (p! \cdot (n-p)!) = n!$
for $p \le n$. -/
theorem choose_mul_factorial_eq {n p : ℕ} (hp : p ≤ n) :
    n.choose p * (p ! * (n - p)!) = n ! := by
  rw [← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial hp]

/-- Rational binomial-factorial formula $\binom{n}{p} = \frac{n!}{p!(n-p)!}$ for $p \le n$. -/
theorem choose_eq_factorial_div_rat {n p : ℕ} (hp : p ≤ n) :
    (n.choose p : ℚ) = (n ! : ℚ) / ((p ! : ℚ) * ((n - p)! : ℚ)) := by
  have hmul : ((n.choose p * (p ! * (n - p)!) : ℕ) : ℚ) = (n ! : ℚ) :=
    congrArg Nat.cast (choose_mul_factorial_eq hp)
  have hp0 : (p ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hnp0 : ((n - p)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - p))
  rw [eq_div_iff (mul_ne_zero hp0 hnp0)]
  push_cast at hmul
  exact hmul

/-! ### Section 1.2: The First Termirial -/

/-- The first termirial $n \overset{|}{\scriptstyle{+}} = \sum_{i=1}^n i$, i.e., the $n$-th
triangular number. -/
def termirial (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, i

/-- Definitional unfolding lemma for `termirial`. -/
theorem termirial_def : termirial = fun n ↦ ∑ i ∈ Finset.Icc 1 n, i := by
  funext n
  simp [termirial]

/-- Evaluation of `termirial` at `0`. -/
@[simp]
theorem termirial_zero : termirial 0 = 0 := by
  simp [termirial]

/-- Recurrence relation $(n + 1)\overset{|}{\scriptstyle{+}} = n\overset{|}{\scriptstyle{+}} +
(n + 1)$. -/
@[simp]
theorem termirial_succ (n : ℕ) : termirial (n + 1) = termirial n + (n + 1) := by
  simp [termirial, Finset.sum_Icc_succ_top]

/-- Base value $1\overset{|}{\scriptstyle{+}} = 1$. -/
theorem termirial_one : termirial 1 = 1 := by
  simp

/-- Sum representation $n\overset{|}{\scriptstyle{+}} = \sum_{i=1}^n i$. -/
theorem termirial_eq_sum_Icc (n : ℕ) : termirial n = ∑ i ∈ Finset.Icc 1 n, i := by
  simp [termirial]

/-- Doubled Gauss sum identity $2 \cdot n\overset{|}{\scriptstyle{+}} = n(n+1)$. -/
theorem two_mul_termirial (n : ℕ) : 2 * termirial n = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [termirial_succ]
    linarith

/-- Closed-form triangular formula $n\overset{|}{\scriptstyle{+}} = \frac{n(n+1)}{2}$. -/
theorem termirial_eq_div_two (n : ℕ) : termirial n = n * (n + 1) / 2 := by
  have h := two_mul_termirial n
  omega

/-- Binomial representation $n\overset{|}{\scriptstyle{+}} = \binom{n+1}{2}$. -/
theorem termirial_eq_choose_two (n : ℕ) : termirial n = (n + 1).choose 2 := by
  rw [termirial_eq_div_two, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

/-- Symmetric binomial representation $n\overset{|}{\scriptstyle{+}} = \binom{n+1}{n-1}$
for $n \ge 1$. -/
theorem termirial_eq_choose_sub_one {n : ℕ} (hn : 1 ≤ n) :
    termirial n = (n + 1).choose (n - 1) := by
  rw [termirial_eq_choose_two, ← Nat.choose_symm (by omega : 2 ≤ n + 1)]
  congr 1

/-! ### Section 1.3: Remarkable Identity for the First Termirial -/

/-- Additive identity $(n + m)\overset{|}{\scriptstyle{+}} = n\overset{|}{\scriptstyle{+}} + n m +
m\overset{|}{\scriptstyle{+}}$. -/
theorem termirial_add (n m : ℕ) :
    termirial (n + m) = termirial n + n * m + termirial m := by
  have hnm := two_mul_termirial (n + m)
  have hn := two_mul_termirial n
  have hm := two_mul_termirial m
  have h2 : 2 * termirial (n + m) = 2 * (termirial n + n * m + termirial m) := by
    calc
      2 * termirial (n + m) = (n + m) * (n + m + 1) := hnm
      _ = n * (n + 1) + 2 * (n * m) + m * (m + 1) := by ring
      _ = 2 * termirial n + 2 * (n * m) + 2 * termirial m := by rw [← hn, ← hm]
      _ = 2 * (termirial n + n * m + termirial m) := by ring
  omega

/-! ### Section 1.4: Intellectual Path and the Second Termirial -/

/-- Worked combinatorial example $\binom{5}{2} = 4\overset{|}{\scriptstyle{+}} = 10$. -/
theorem choose_five_two_eq_termirial_four :
    (5 : ℕ).choose 2 = termirial 4 ∧ termirial 4 = 10 := by
  simp only [termirial]
  decide

/-- Worked combinatorial example $\binom{5}{3} = \binom{5}{2} =
\sum_{i=1}^3 i\overset{|}{\scriptstyle{+}} = 10$. -/
theorem choose_five_three_eq_sum_termirial :
    (5 : ℕ).choose 3 = (5 : ℕ).choose 2 ∧
      (5 : ℕ).choose 3 = ∑ i ∈ Finset.Icc 1 3, termirial i ∧
      ∑ i ∈ Finset.Icc 1 3, termirial i = 10 := by
  simp only [termirial]
  decide

/-- The second termirial $n\overset{(2)}{\overset{|}{\scriptstyle{+}}} =
\sum_{k=1}^n k\overset{|}{\scriptstyle{+}}$, i.e., the $n$-th tetrahedral number. -/
def secondTermirial (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, termirial k

/-- Definitional unfolding lemma for `secondTermirial`. -/
theorem secondTermirial_def :
    secondTermirial = fun n ↦ ∑ k ∈ Finset.Icc 1 n, termirial k := by
  funext n
  simp [secondTermirial]

/-- Evaluation of `secondTermirial` at `0`. -/
@[simp]
theorem secondTermirial_zero : secondTermirial 0 = 0 := by
  simp [secondTermirial]

/-- Recurrence relation `secondTermirial (n + 1) = secondTermirial n + termirial (n + 1)`. -/
@[simp]
theorem secondTermirial_succ (n : ℕ) :
    secondTermirial (n + 1) = secondTermirial n + termirial (n + 1) := by
  simp [secondTermirial, Finset.sum_Icc_succ_top]

/-- Base value $1\overset{(2)}{\overset{|}{\scriptstyle{+}}} = 1$. -/
theorem secondTermirial_one : secondTermirial 1 = 1 := by
  simp

/-- Sum of first termirials: $n\overset{(2)}{\overset{|}{\scriptstyle{+}}} =
\sum_{k=1}^n k\overset{|}{\scriptstyle{+}}$. -/
theorem secondTermirial_eq_sum_Icc (n : ℕ) :
    secondTermirial n = ∑ k ∈ Finset.Icc 1 n, termirial k := by
  simp [secondTermirial]

/-- Iterated double sum $n\overset{(2)}{\overset{|}{\scriptstyle{+}}} =
\sum_{k=1}^n \sum_{i=1}^k i$. -/
theorem secondTermirial_eq_double_sum (n : ℕ) :
    secondTermirial n = ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 k, i := by
  simp [secondTermirial, termirial_eq_sum_Icc]

/-- Sum of triangular formulas $n\overset{(2)}{\overset{|}{\scriptstyle{+}}} =
\sum_{k=1}^n \frac{k(k+1)}{2}$. -/
theorem secondTermirial_eq_sum_div_two (n : ℕ) :
    secondTermirial n = ∑ k ∈ Finset.Icc 1 n, k * (k + 1) / 2 := by
  rw [secondTermirial_eq_sum_Icc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact termirial_eq_div_two k

/-- Sixfold tetrahedral identity $6 \cdot n\overset{(2)}{\overset{|}{\scriptstyle{+}}} =
n(n+1)(n+2)$, proved by induction on $n$. -/
theorem six_mul_secondTermirial (n : ℕ) :
    6 * secondTermirial n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := two_mul_termirial (n + 1)
    rw [secondTermirial_succ]
    calc
      6 * (secondTermirial n + termirial (n + 1)) =
          6 * secondTermirial n + 3 * (2 * termirial (n + 1)) := by ring
      _ = n * (n + 1) * (n + 2) + 3 * ((n + 1) * (n + 2)) := by rw [ih, ht]
      _ = (n + 1) * (n + 1 + 1) * (n + 1 + 2) := by ring

/-- Closed-form tetrahedral formula $n\overset{(2)}{\overset{|}{\scriptstyle{+}}} =
\frac{n(n+1)(n+2)}{3!}$. -/
theorem secondTermirial_eq_div_six (n : ℕ) :
    secondTermirial n = n * (n + 1) * (n + 2) / 6 := by
  have h := six_mul_secondTermirial n
  omega

/-- Binomial representation $n\overset{(2)}{\overset{|}{\scriptstyle{+}}} = \binom{n+2}{3}$. -/
theorem secondTermirial_eq_choose_three (n : ℕ) :
    secondTermirial n = (n + 2).choose 3 := by
  have hmul : (n + 2).choose 3 * 3 ! = n * (n + 1) * (n + 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
    rw [Nat.mul_comm, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one] at h
    have h1 : n + 2 - 1 = n + 1 := by omega
    have h2 : n + 2 - 2 = n := by omega
    rw [h1, h2] at h
    linarith
  have h3 : (3 : ℕ)! = 6 := by decide
  rw [h3] at hmul
  rw [secondTermirial_eq_div_six]
  omega

/-- Symmetric binomial representation $n\overset{(2)}{\overset{|}{\scriptstyle{+}}} =
\binom{n+2}{n-1}$ for $n \ge 1$. -/
theorem secondTermirial_eq_choose_sub_one {n : ℕ} (hn : 1 ≤ n) :
    secondTermirial n = (n + 2).choose (n - 1) := by
  rw [secondTermirial_eq_choose_three, ← Nat.choose_symm (by omega : 3 ≤ n + 2)]
  congr 1

/-! ### Section 1.5: Remarkable Identity of the Second Termirial -/

/-- Additive identity for the second termirial:
$(n+m)\overset{(2)}{\overset{|}{\scriptstyle{+}}} = n\overset{(2)}{\overset{|}{\scriptstyle{+}}} +
n \cdot m\overset{|}{\scriptstyle{+}} + m \cdot n\overset{|}{\scriptstyle{+}} +
m\overset{(2)}{\overset{|}{\scriptstyle{+}}}$. -/
theorem secondTermirial_add (n m : ℕ) :
    secondTermirial (n + m) =
      secondTermirial n + n * termirial m + m * termirial n + secondTermirial m := by
  have h6nm := six_mul_secondTermirial (n + m)
  have h6n := six_mul_secondTermirial n
  have h6m := six_mul_secondTermirial m
  have h2n := two_mul_termirial n
  have h2m := two_mul_termirial m
  have h6 :
      6 * secondTermirial (n + m) =
        6 * (secondTermirial n + n * termirial m + m * termirial n + secondTermirial m) := by
    calc
      6 * secondTermirial (n + m) = (n + m) * (n + m + 1) * (n + m + 2) := h6nm
      _ = n * (n + 1) * (n + 2) + 3 * n * (m * (m + 1)) +
            3 * m * (n * (n + 1)) + m * (m + 1) * (m + 2) := by ring
      _ = 6 * secondTermirial n + 3 * n * (2 * termirial m) +
            3 * m * (2 * termirial n) + 6 * secondTermirial m := by
          rw [← h6n, ← h6m, ← h2n, ← h2m]
      _ = 6 * (secondTermirial n + n * termirial m + m * termirial n + secondTermirial m) := by
          ring
  omega

/-! ### General Iterated Termirials (Section 2.1 Base Definitions) -/

/-- The shifted $m$-th iterated termirial on `ℕ`, where `m = p + 1` corresponds to order
`p ∈ {-1, 0, 1, 2, ...}`: `iteratedTermirialNat 0 n = 1` (`p = -1`) and
`iteratedTermirialNat (m + 1) n = ∑ k ∈ Finset.Icc 1 n, iteratedTermirialNat m k`. -/
def iteratedTermirialNat : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, n => ∑ k ∈ Finset.Icc 1 n, iteratedTermirialNat m k

/-- Order-`0` value of `iteratedTermirialNat` (corresponding to $p = -1$). -/
@[simp]
theorem iteratedTermirialNat_zero (n : ℕ) : iteratedTermirialNat 0 n = 1 := by
  simp [iteratedTermirialNat]

/-- Recursive sum formula for `iteratedTermirialNat (m + 1)`. -/
@[simp]
theorem iteratedTermirialNat_succ (m n : ℕ) :
    iteratedTermirialNat (m + 1) n = ∑ k ∈ Finset.Icc 1 n, iteratedTermirialNat m k := by
  simp [iteratedTermirialNat]

/-- Horizontal step relation for `iteratedTermirialNat (m + 1)` in `n`. -/
theorem iteratedTermirialNat_succ_right (m n : ℕ) :
    iteratedTermirialNat (m + 1) (n + 1) =
      iteratedTermirialNat (m + 1) n + iteratedTermirialNat m (n + 1) := by
  simp [Finset.sum_Icc_succ_top]

/-- Order-`1` value of `iteratedTermirialNat` (corresponding to $p = 0$). -/
theorem iteratedTermirialNat_one (n : ℕ) : iteratedTermirialNat 1 n = n := by
  simp

/-- Order-`2` value of `iteratedTermirialNat` (corresponding to $p = 1$, i.e., `termirial`). -/
theorem iteratedTermirialNat_two (n : ℕ) : iteratedTermirialNat 2 n = termirial n := by
  simp [termirial_eq_sum_Icc]

/-- Order-`3` value of `iteratedTermirialNat` (corresponding to $p = 2$, i.e.,
`secondTermirial`). -/
theorem iteratedTermirialNat_three (n : ℕ) : iteratedTermirialNat 3 n = secondTermirial n := by
  simp [secondTermirial_eq_sum_Icc, termirial_eq_sum_Icc]

/-- The $p$-th iterated termirial $n\overset{(p)}{\overset{|}{\scriptstyle{+}}}$ for integer order
$p \ge -1$ (extended by `0` for $p < -1$), matching the paper's notation for
$p \in \{-1\} \cup \mathbb{N}$. -/
def iteratedTermirial (p : ℤ) (n : ℕ) : ℕ :=
  if -1 ≤ p then iteratedTermirialNat (p + 1).toNat n else 0

/-- Definitional unfolding lemma for `iteratedTermirial`. -/
theorem iteratedTermirial_def :
    iteratedTermirial =
      fun p n ↦ if -1 ≤ p then iteratedTermirialNat (p + 1).toNat n else 0 := by
  funext p n
  simp [iteratedTermirial]

/-- For non-negative integer orders `(p : ℕ)`,
`iteratedTermirial p n = iteratedTermirialNat (p + 1) n`. -/
@[simp]
theorem iteratedTermirial_ofNat (p n : ℕ) :
    iteratedTermirial (p : ℤ) n = iteratedTermirialNat (p + 1) n := by
  simp [iteratedTermirial]

/-- Boundary value for $p = -1$: $n\overset{(-1)}{\overset{|}{\scriptstyle{+}}} = 1$. -/
@[simp]
theorem iteratedTermirial_neg_one (n : ℕ) : iteratedTermirial (-1) n = 1 := by
  simp [iteratedTermirial]

/-- Boundary value for $p = 0$: $n\overset{(0)}{\overset{|}{\scriptstyle{+}}} = n$. -/
@[simp]
theorem iteratedTermirial_zero (n : ℕ) : iteratedTermirial 0 n = n := by
  simpa using iteratedTermirial_ofNat 0 n

/-- Order-`1` specialization: $n\overset{(1)}{\overset{|}{\scriptstyle{+}}} =
n\overset{|}{\scriptstyle{+}}$. -/
@[simp]
theorem iteratedTermirial_one (n : ℕ) : iteratedTermirial 1 n = termirial n := by
  simpa using (iteratedTermirial_ofNat 1 n).trans (iteratedTermirialNat_two n)

/-- Order-`2` specialization: $n\overset{(2)}{\overset{|}{\scriptstyle{+}}} =
n\overset{(2)}{\overset{|}{\scriptstyle{+}}}$. -/
@[simp]
theorem iteratedTermirial_two (n : ℕ) : iteratedTermirial 2 n = secondTermirial n := by
  simpa using (iteratedTermirial_ofNat 2 n).trans (iteratedTermirialNat_three n)

/-- Recursive sum formula $n\overset{(p+1)}{\overset{|}{\scriptstyle{+}}} =
\sum_{k=1}^n k\overset{(p)}{\overset{|}{\scriptstyle{+}}}$ for all integer orders $p \ge -1$. -/
theorem iteratedTermirial_succ {p : ℤ} (hp : -1 ≤ p) (n : ℕ) :
    iteratedTermirial (p + 1) n = ∑ k ∈ Finset.Icc 1 n, iteratedTermirial p k := by
  have hp1 : -1 ≤ p + 1 := by omega
  have htoNat : (p + 1 + 1).toNat = (p + 1).toNat + 1 := by omega
  simp [iteratedTermirial, hp, hp1, htoNat]

/-- Recursive sum formula $n\overset{(p)}{\overset{|}{\scriptstyle{+}}} =
\sum_{k=1}^n k\overset{(p-1)}{\overset{|}{\scriptstyle{+}}}$ for all integer orders $p \ge 0$. -/
theorem iteratedTermirial_eq_sum_sub_one {p : ℤ} (hp : 0 ≤ p) (n : ℕ) :
    iteratedTermirial p n = ∑ k ∈ Finset.Icc 1 n, iteratedTermirial (p - 1) k := by
  have h := iteratedTermirial_succ (by omega : -1 ≤ p - 1) n
  simpa using h

end Papers.arxiv_2005_00348

end
