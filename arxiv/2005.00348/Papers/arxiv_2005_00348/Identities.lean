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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2005_00348.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Identities for the Iterated Termirial

This module formalizes Section II of Claude-Alexandre Simonetti's paper *A new mathematical
symbol : the termirial* (`arXiv:2005.00348v1`), establishing binomial, multichoose, and
rising-factorial closed forms for the $p$-th iterated termirial, Pascal's rule for iterated
termirials, and Newton's binomial theorem for iterated termirials under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2005_00348.iteratedTermirialNat_eq_choose`: Binomial closed form
  `iteratedTermirialNat m n = (n + m - 1).choose m`.
- `Papers.arxiv_2005_00348.iteratedTermirial_eq_choose` and
  `Papers.arxiv_2005_00348.iteratedTermirial_eq_choose_sub_one`: Binomial representations
  $n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \binom{n+p}{p+1} = \binom{n+p}{n-1}$.
- `Papers.arxiv_2005_00348.iteratedTermirial_eq_multichoose`: Multiset combination form
  $n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \left(\!\binom{n}{p+1}\!\right)$.
- `Papers.arxiv_2005_00348.factorial_mul_iteratedTermirial` and
  `Papers.arxiv_2005_00348.iteratedTermirial_eq_real_prod`: Rising-factorial product identity
  $(p+1)! \, n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \prod_{i=0}^{p} (n + i)$.
- `Papers.arxiv_2005_00348.factorial_mul_iteratedTermirial_eq_sum` and
  `Papers.arxiv_2005_00348.iteratedTermirial_eq_real_sum_prod`: Recursive sum of rising
  factorials $p! \, n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \sum_{k=1}^n \prod_{i=0}^{p-1}
  (k + i)$.
- `Papers.arxiv_2005_00348.iteratedTermirial_pascal`: Pascal's rule
  $(n+1)\overset{(p)}{\overset{|}{\scriptstyle{+}}} +
  n\overset{(p+1)}{\overset{|}{\scriptstyle{+}}} =
  (n+1)\overset{(p+1)}{\overset{|}{\scriptstyle{+}}}$.
- `Papers.arxiv_2005_00348.iteratedTermirial_add_newton`: Newton's binomial theorem for termirials
  $(n+m)\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \sum_{i=-1}^p
  n\overset{(i)}{\overset{|}{\scriptstyle{+}}} \cdot
  m\overset{(p-i-1)}{\overset{|}{\scriptstyle{+}}}$.

## Source correspondence

- Section I.D (Intellectual path, general bridge): `choose_eq_iteratedTermirial`,
  `choose_two_eq_termirial`, `choose_three_eq_secondTermirial`.
- Section II.A (The $p$-th termirial): `iteratedTermirialNat_eq_choose`,
  `iteratedTermirial_eq_choose`, `iteratedTermirial_ofNat_eq_choose`,
  `iteratedTermirial_eq_choose_sub_one`, `iteratedTermirial_eq_multichoose`,
  `iteratedTermirial_zero_eq_choose_one`, `iteratedTermirial_neg_one_eq_choose_zero`,
  `factorial_mul_iteratedTermirial`, `iteratedTermirial_eq_real_prod`,
  `iteratedTermirial_one_eq_self`, `factorial_mul_iteratedTermirial_eq_sum`,
  `iteratedTermirial_eq_real_sum_prod`.
- Section II.B (Pascal's rule): `iteratedTermirial_pascal`, `iteratedTermirial_ofNat_pascal`.
- Section II.C (Newton's binomial theorem): `succ_mul_iteratedTermirial_succ`,
  `iteratedTermirial_add_newton`, `iteratedTermirial_add_one_eq`, `iteratedTermirial_add_two_eq`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the product-index adjustment in Equation `(16)`
(Section II.A).
-/

public section

namespace Papers.arxiv_2005_00348

open scoped Nat

/-! ### Section 2.1: The $p$-th Termirial -/

private theorem iteratedTermirial_eq_nat_of_le {p : ℤ} (hp : -1 ≤ p) (n : ℕ) :
    iteratedTermirial p n = iteratedTermirialNat (p + 1).toNat n := by
  rw [iteratedTermirial_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

/-- Binomial closed form for the shifted $m$-th iterated termirial:
`iteratedTermirialNat m n = (n + m - 1).choose m`, proved by double induction via Pascal's
binomial recurrence. -/
theorem iteratedTermirialNat_eq_choose (m n : ℕ) :
    iteratedTermirialNat m n = (n + m - 1).choose m := by
  induction m generalizing n with
  | zero =>
    simp
  | succ m ihm =>
    induction n with
    | zero =>
      simp
    | succ n ihn =>
      rw [iteratedTermirialNat_succ_right, ihn, ihm]
      have h1 : n + (m + 1) - 1 = n + m := by omega
      have h2 : n + 1 + m - 1 = n + m := by omega
      have h3 : n + 1 + (m + 1) - 1 = (n + m) + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ, Nat.add_comm]

/-- Binomial closed form $n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \binom{n+p}{p+1}$ for all
integer orders $p \ge -1$. -/
theorem iteratedTermirial_eq_choose {p : ℤ} (hp : -1 ≤ p) (n : ℕ) :
    iteratedTermirial p n = (n + p).toNat.choose (p + 1).toNat := by
  rw [iteratedTermirial_eq_nat_of_le hp, iteratedTermirialNat_eq_choose]
  congr 1
  omega

/-- Binomial closed form $n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \binom{n+p}{p+1}$ for
non-negative integer orders $p \in \mathbb{N}$. -/
theorem iteratedTermirial_ofNat_eq_choose (p n : ℕ) :
    iteratedTermirial (p : ℤ) n = (n + p).choose (p + 1) := by
  rw [iteratedTermirial_ofNat, iteratedTermirialNat_eq_choose]
  congr 1

/-- Symmetric binomial closed form $n\overset{(p)}{\overset{|}{\scriptstyle{+}}} =
\binom{n+p}{n-1}$ for $p \ge -1$ and $n \ge 1$. -/
theorem iteratedTermirial_eq_choose_sub_one {p : ℤ} (hp : -1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    iteratedTermirial p n = (n + p).toNat.choose (n - 1) := by
  rw [iteratedTermirial_eq_choose hp, ← Nat.choose_symm (by omega : (p + 1).toNat ≤ (n + p).toNat)]
  congr 1
  omega

/-- Multiset combination representation $n\overset{(p)}{\overset{|}{\scriptstyle{+}}} =
\left(\!\binom{n}{p+1}\!\right)$ for $p \ge -1$ and $n \in \mathbb{N}$. -/
theorem iteratedTermirial_eq_multichoose {p : ℤ} (hp : -1 ≤ p) (n : ℕ) :
    iteratedTermirial p n = n.multichoose (p + 1).toNat := by
  rw [iteratedTermirial_eq_choose hp, Nat.multichoose_eq]
  congr 1
  omega

/-- General binomial-to-termirial identity $\binom{n}{p} =
(n - p + 1)\overset{(p-1)}{\overset{|}{\scriptstyle{+}}}$ for $1 \le p \le n$, generalizing
the combinatorial tree decomposition in Section 1.4. -/
theorem choose_eq_iteratedTermirial {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    n.choose p = iteratedTermirial ((p : ℤ) - 1) (n - p + 1) := by
  rw [iteratedTermirial_eq_choose (by omega : -1 ≤ (p : ℤ) - 1)]
  have h1 : ((n - p + 1 : ℕ) + ((p : ℤ) - 1)).toNat = n := by omega
  have h2 : ((p : ℤ) - 1 + 1).toNat = p := by omega
  rw [h1, h2]

/-- Low-order specialization $\binom{n}{2} = (n - 1)\overset{|}{\scriptstyle{+}}$ for $n \ge 2$. -/
theorem choose_two_eq_termirial {n : ℕ} (hn : 2 ≤ n) :
    n.choose 2 = termirial (n - 1) := by
  have h := choose_eq_iteratedTermirial (by omega : 1 ≤ 2) hn
  have hn1 : n - 2 + 1 = n - 1 := by omega
  rw [hn1] at h
  norm_num at h
  exact h

/-- Low-order specialization $\binom{n}{3} = (n - 2)\overset{(2)}{\overset{|}{\scriptstyle{+}}}$
for $n \ge 3$. -/
theorem choose_three_eq_secondTermirial {n : ℕ} (hn : 3 ≤ n) :
    n.choose 3 = secondTermirial (n - 2) := by
  have h := choose_eq_iteratedTermirial (by omega : 1 ≤ 3) hn
  have hn2 : n - 3 + 1 = n - 2 := by omega
  rw [hn2] at h
  norm_num at h
  exact h

/-- Boundary binomial representation at $p = 0$:
$n\overset{(0)}{\overset{|}{\scriptstyle{+}}} = \binom{n}{1}$. -/
theorem iteratedTermirial_zero_eq_choose_one (n : ℕ) :
    iteratedTermirial 0 n = n.choose 1 := by
  rw [iteratedTermirial_zero, Nat.choose_one_right]

/-- Boundary binomial representation at $p = -1$:
$n\overset{(-1)}{\overset{|}{\scriptstyle{+}}} = \binom{n-1}{0}$. -/
theorem iteratedTermirial_neg_one_eq_choose_zero (n : ℕ) :
    iteratedTermirial (-1) n = (n - 1).choose 0 := by
  rw [iteratedTermirial_neg_one, Nat.choose_zero_right]

/-- Expansion of the ascending factorial $n^{\overline{k}} = \prod_{i=0}^{k-1} (n + i)$. -/
theorem ascFactorial_eq_prod_range (n k : ℕ) :
    n.ascFactorial k = ∏ i ∈ Finset.range k, (n + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

/-- Rising-factorial identity $(p + 1)! \cdot n\overset{(p)}{\overset{|}{\scriptstyle{+}}} =
n^{\overline{p+1}}$ for all integer orders $p \ge -1$. -/
theorem factorial_mul_iteratedTermirial {p : ℤ} (hp : -1 ≤ p) (n : ℕ) :
    (p + 1).toNat ! * iteratedTermirial p n = n.ascFactorial (p + 1).toNat := by
  rw [iteratedTermirial_eq_choose hp, Nat.ascFactorial_eq_factorial_mul_choose']
  congr 2
  omega

/-- Real-valued rising-factorial product formula
$n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \frac{1}{(p+1)!} \prod_{i=0}^p (n + i)$ for all
integer orders $p \ge -1$. -/
theorem iteratedTermirial_eq_real_prod {p : ℤ} (hp : -1 ≤ p) (n : ℕ) :
    (iteratedTermirial p n : ℝ) =
      (1 / ((p + 1).toNat ! : ℝ)) *
        ∏ i ∈ Finset.range (p + 1).toNat, ((n + i : ℕ) : ℝ) := by
  have hmul :
      (((p + 1).toNat ! * iteratedTermirial p n : ℕ) : ℝ) =
        ((∏ i ∈ Finset.range (p + 1).toNat, (n + i) : ℕ) : ℝ) := by
    rw [factorial_mul_iteratedTermirial hp, ascFactorial_eq_prod_range]
  have hfac : ((p + 1).toNat ! : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Nat.cast_mul, Nat.cast_prod] at hmul
  apply mul_left_cancel₀ hfac
  rw [← mul_assoc, mul_one_div_cancel hfac, one_mul]
  exact hmul

/-- Unit evaluation $1\overset{(p)}{\overset{|}{\scriptstyle{+}}} = 1$ for all integer orders
$p \ge -1$. -/
theorem iteratedTermirial_one_eq_self {p : ℤ} (hp : -1 ≤ p) :
    iteratedTermirial p 1 = 1 := by
  rw [iteratedTermirial_eq_choose hp]
  have h1 : ((1 : ℕ) + p).toNat = (p + 1).toNat := by omega
  rw [h1, Nat.choose_self]

/-- Recursive sum of ascending factorials
$p! \cdot n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \sum_{k=1}^n k^{\overline{p}}$ for all
$p \in \mathbb{N}$. -/
theorem factorial_mul_iteratedTermirial_eq_sum (p n : ℕ) :
    p ! * iteratedTermirial (p : ℤ) n = ∑ k ∈ Finset.Icc 1 n, k.ascFactorial p := by
  rw [iteratedTermirial_eq_sum_sub_one (Int.natCast_nonneg p) n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hq : -1 ≤ (p : ℤ) - 1 := by omega
  have htoNat : ((p : ℤ) - 1 + 1).toNat = p := by omega
  have h := factorial_mul_iteratedTermirial hq k
  rwa [htoNat] at h

/-- Real-valued recursive sum of rising-factorial products
$n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \sum_{k=1}^n \frac{1}{p!} \prod_{i=0}^{p-1}
(k + i)$ for all $p \in \mathbb{N}$. -/
theorem iteratedTermirial_eq_real_sum_prod (p n : ℕ) :
    (iteratedTermirial (p : ℤ) n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, (1 / (p ! : ℝ)) * ∏ i ∈ Finset.range p, ((k + i : ℕ) : ℝ) := by
  rw [iteratedTermirial_eq_sum_sub_one (Int.natCast_nonneg p) n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hq : -1 ≤ (p : ℤ) - 1 := by omega
  have htoNat : ((p : ℤ) - 1 + 1).toNat = p := by omega
  have h := iteratedTermirial_eq_real_prod hq k
  rwa [htoNat] at h

/-! ### Section 2.2: Pascal's Rule -/

/-- Pascal's rule for iterated termirials:
$(n+1)\overset{(p)}{\overset{|}{\scriptstyle{+}}} + n\overset{(p+1)}{\overset{|}{\scriptstyle{+}}} =
(n+1)\overset{(p+1)}{\overset{|}{\scriptstyle{+}}}$ for all integer orders $p \ge -1$. -/
theorem iteratedTermirial_pascal {p : ℤ} (hp : -1 ≤ p) (n : ℕ) :
    iteratedTermirial p (n + 1) + iteratedTermirial (p + 1) n =
      iteratedTermirial (p + 1) (n + 1) := by
  have hp1 : -1 ≤ p + 1 := by omega
  have htoNat : (p + 1 + 1).toNat = (p + 1).toNat + 1 := by omega
  rw [iteratedTermirial_eq_nat_of_le hp, iteratedTermirial_eq_nat_of_le hp1,
    iteratedTermirial_eq_nat_of_le hp1, htoNat, iteratedTermirialNat_succ_right, Nat.add_comm]

/-- Pascal's rule for iterated termirials of non-negative integer order $p \in \mathbb{N}$. -/
theorem iteratedTermirial_ofNat_pascal (p n : ℕ) :
    iteratedTermirial (p : ℤ) (n + 1) + iteratedTermirial ((p + 1 : ℕ) : ℤ) n =
      iteratedTermirial ((p + 1 : ℕ) : ℤ) (n + 1) := by
  simpa using iteratedTermirial_pascal (by omega : -1 ≤ (p : ℤ)) n

/-! ### Section 2.3: Newton's Binomial Theorem for Iterated Termirials -/

/-- Order-shifting absorption identity
$(p + 2) \cdot n\overset{(p+1)}{\overset{|}{\scriptstyle{+}}} =
(n + p + 1) \cdot n\overset{(p)}{\overset{|}{\scriptstyle{+}}}$ for all $p \ge -1$. -/
theorem succ_mul_iteratedTermirial_succ {p : ℤ} (hp : -1 ≤ p) (n : ℕ) :
    ((p + 1).toNat + 1) * iteratedTermirial (p + 1) n =
      (n + (p + 1).toNat) * iteratedTermirial p n := by
  have hp1 : -1 ≤ p + 1 := by omega
  rw [iteratedTermirial_eq_choose hp, iteratedTermirial_eq_choose hp1]
  have h1 : (p + 1 + 1).toNat = (p + 1).toNat + 1 := by omega
  have h2 : (n + (p + 1)).toNat = n + (p + 1).toNat := by omega
  have h3 : (n + p).toNat = n + (p + 1).toNat - 1 := by omega
  rw [h1, h2, h3]
  cases hnk : n + (p + 1).toNat with
  | zero =>
    simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    linarith [Nat.add_one_mul_choose_eq m (p + 1).toNat]

private theorem sum_Icc_int_shift_add_one (p : ℤ) (f : ℤ → ℕ) :
    ∑ i ∈ Finset.Icc (-1 : ℤ) p, f (i + 1) = ∑ i ∈ Finset.Icc (0 : ℤ) (p + 1), f i := by
  have hmap : Finset.Icc (0 : ℤ) (p + 1) = (Finset.Icc (-1 : ℤ) p).map (addRightEmbedding 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · intro hx
      exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hmap, Finset.sum_map]
  rfl

private theorem sum_Icc_int_neg_one_eq_zero_add {p : ℤ} (hp : -1 ≤ p) (f : ℤ → ℕ) :
    ∑ i ∈ Finset.Icc (-1 : ℤ) p, f i = f (-1) + ∑ i ∈ Finset.Icc (0 : ℤ) p, f i := by
  have hset : Finset.Icc (-1 : ℤ) p = insert (-1 : ℤ) (Finset.Icc (0 : ℤ) p) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp)]

private theorem sum_Icc_int_succ_top {p : ℤ} (hp : -1 ≤ p) (f : ℤ → ℕ) :
    ∑ i ∈ Finset.Icc (-1 : ℤ) (p + 1), f i =
      (∑ i ∈ Finset.Icc (-1 : ℤ) p, f i) + f (p + 1) := by
  have hset : Finset.Icc (-1 : ℤ) (p + 1) = insert (p + 1) (Finset.Icc (-1 : ℤ) p) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp), Nat.add_comm]

private theorem iteratedTermirial_add_newton_nat (k n m : ℕ) :
    iteratedTermirial ((k : ℤ) - 1) (n + m) =
      ∑ i ∈ Finset.Icc (-1 : ℤ) ((k : ℤ) - 1),
        iteratedTermirial i n * iteratedTermirial ((k : ℤ) - 1 - i - 1) m := by
  induction k with
  | zero =>
    have hIcc : Finset.Icc (-1 : ℤ) (-1 : ℤ) = {-1} := by decide
    norm_num [hIcc]
  | succ k ih =>
    have hp : -1 ≤ (k : ℤ) - 1 := by omega
    have htoNat : ((k : ℤ) - 1 + 1).toNat = k := by omega
    have hsucc : (k : ℤ) - 1 + 1 = ((k + 1 : ℕ) : ℤ) - 1 := by omega
    have hpos : 0 < k + 1 := Nat.succ_pos k
    apply Nat.eq_of_mul_eq_mul_left hpos
    have hL :
        (k + 1) * iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1) (n + m) =
          (n + m + k) * iteratedTermirial ((k : ℤ) - 1) (n + m) := by
      have h := succ_mul_iteratedTermirial_succ hp (n + m)
      rwa [htoNat, hsucc] at h
    rw [hL, ih, Finset.mul_sum]
    have hsplit :
        ∑ i ∈ Finset.Icc (-1 : ℤ) ((k : ℤ) - 1),
          (n + m + k) * (iteratedTermirial i n * iteratedTermirial ((k : ℤ) - 1 - i - 1) m) =
          (∑ i ∈ Finset.Icc (-1 : ℤ) ((k : ℤ) - 1),
            ((i + 1).toNat + 1) * iteratedTermirial (i + 1) n *
              iteratedTermirial ((k : ℤ) - 1 - i - 1) m) +
          (∑ i ∈ Finset.Icc (-1 : ℤ) ((k : ℤ) - 1),
            ((k + 1) - (i + 1).toNat) * iteratedTermirial i n *
              iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : (-1 : ℤ) ≤ i := (Finset.mem_Icc.mp hi).1
      have hi2 : i ≤ (k : ℤ) - 1 := (Finset.mem_Icc.mp hi).2
      have hq : -1 ≤ (k : ℤ) - 1 - i - 1 := by omega
      have hq_toNat : ((k : ℤ) - 1 - i - 1 + 1).toNat = (k + 1) - (i + 1).toNat - 1 := by omega
      have hq_succ : (k : ℤ) - 1 - i - 1 + 1 = ((k + 1 : ℕ) : ℤ) - 1 - i - 1 := by omega
      have hA :
          (n + (i + 1).toNat) * iteratedTermirial i n =
            ((i + 1).toNat + 1) * iteratedTermirial (i + 1) n :=
        (succ_mul_iteratedTermirial_succ hi1 n).symm
      have hB :
          (m + ((k + 1) - (i + 1).toNat - 1)) * iteratedTermirial ((k : ℤ) - 1 - i - 1) m =
            ((k + 1) - (i + 1).toNat) * iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m := by
        have h := (succ_mul_iteratedTermirial_succ hq m).symm
        rw [hq_toNat, hq_succ] at h
        have hsub : (k + 1) - (i + 1).toNat - 1 + 1 = (k + 1) - (i + 1).toNat := by omega
        rwa [hsub] at h
      have hnm : n + m + k = (n + (i + 1).toNat) + (m + ((k + 1) - (i + 1).toNat - 1)) := by
        omega
      calc
        (n + m + k) * (iteratedTermirial i n * iteratedTermirial ((k : ℤ) - 1 - i - 1) m) =
            ((n + (i + 1).toNat) * iteratedTermirial i n) *
              iteratedTermirial ((k : ℤ) - 1 - i - 1) m +
            iteratedTermirial i n *
              ((m + ((k + 1) - (i + 1).toNat - 1)) *
                iteratedTermirial ((k : ℤ) - 1 - i - 1) m) := by
          rw [hnm]
          ring
        _ = ((i + 1).toNat + 1) * iteratedTermirial (i + 1) n *
              iteratedTermirial ((k : ℤ) - 1 - i - 1) m +
            ((k + 1) - (i + 1).toNat) * iteratedTermirial i n *
              iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m := by
          rw [hA, hB]
          ring
    have hsum1 :
        ∑ i ∈ Finset.Icc (-1 : ℤ) ((k : ℤ) - 1),
          ((i + 1).toNat + 1) * iteratedTermirial (i + 1) n *
            iteratedTermirial ((k : ℤ) - 1 - i - 1) m =
          ∑ i ∈ Finset.Icc (-1 : ℤ) (((k + 1 : ℕ) : ℤ) - 1),
            (i + 1).toNat * iteratedTermirial i n *
              iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m := by
      have hshift := sum_Icc_int_shift_add_one ((k : ℤ) - 1) fun i ↦
        (i + 1).toNat * iteratedTermirial i n *
          iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m
      have hext := sum_Icc_int_neg_one_eq_zero_add (by omega : -1 ≤ (((k + 1 : ℕ) : ℤ) - 1))
        fun i ↦ (i + 1).toNat * iteratedTermirial i n *
          iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m
      have hrew :
          ∑ i ∈ Finset.Icc (-1 : ℤ) ((k : ℤ) - 1),
            ((i + 1).toNat + 1) * iteratedTermirial (i + 1) n *
              iteratedTermirial ((k : ℤ) - 1 - i - 1) m =
            ∑ i ∈ Finset.Icc (-1 : ℤ) ((k : ℤ) - 1),
              (i + 1 + 1).toNat * iteratedTermirial (i + 1) n *
                iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - (i + 1) - 1) m := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : (-1 : ℤ) ≤ i := (Finset.mem_Icc.mp hi).1
        have h1 : (i + 1 + 1).toNat = (i + 1).toNat + 1 := by omega
        have h2 : ((k + 1 : ℕ) : ℤ) - 1 - (i + 1) - 1 = (k : ℤ) - 1 - i - 1 := by omega
        rw [h1, h2]
      rw [hrew, hshift, hext]
      simp
    have hsum2 :
        ∑ i ∈ Finset.Icc (-1 : ℤ) ((k : ℤ) - 1),
          ((k + 1) - (i + 1).toNat) * iteratedTermirial i n *
            iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m =
          ∑ i ∈ Finset.Icc (-1 : ℤ) (((k + 1 : ℕ) : ℤ) - 1),
            ((k + 1) - (i + 1).toNat) * iteratedTermirial i n *
              iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m := by
      have hext := sum_Icc_int_succ_top hp fun i ↦
        ((k + 1) - (i + 1).toNat) * iteratedTermirial i n *
          iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m
      have htop : ((k : ℤ) - 1 + 1) = ((k + 1 : ℕ) : ℤ) - 1 := by omega
      have hzero : (k + 1) - (((k + 1 : ℕ) : ℤ) - 1 + 1).toNat = 0 := by omega
      rw [htop] at hext
      rw [hext, hzero]
      simp
    rw [hsplit, hsum1, hsum2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : i ≤ ((k + 1 : ℕ) : ℤ) - 1 := (Finset.mem_Icc.mp hi).2
    have hle : (i + 1).toNat ≤ k + 1 := by omega
    calc
      (i + 1).toNat * iteratedTermirial i n *
            iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m +
          ((k + 1) - (i + 1).toNat) * iteratedTermirial i n *
            iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m =
          ((i + 1).toNat + ((k + 1) - (i + 1).toNat)) *
            (iteratedTermirial i n * iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m) := by
        ring
      _ = (k + 1) *
            (iteratedTermirial i n * iteratedTermirial (((k + 1 : ℕ) : ℤ) - 1 - i - 1) m) := by
        rw [Nat.add_sub_of_le hle]

/-- Newton's binomial theorem for iterated termirials:
$(n+m)\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \sum_{i=-1}^p
n\overset{(i)}{\overset{|}{\scriptstyle{+}}} \cdot m\overset{(p-i-1)}{\overset{|}{\scriptstyle{+}}}$
for all integer orders $p \ge -1$. -/
theorem iteratedTermirial_add_newton {p : ℤ} (hp : -1 ≤ p) (n m : ℕ) :
    iteratedTermirial p (n + m) =
      ∑ i ∈ Finset.Icc (-1 : ℤ) p, iteratedTermirial i n * iteratedTermirial (p - i - 1) m := by
  have hp_eq : (((p + 1).toNat : ℤ) - 1) = p := by omega
  have h := iteratedTermirial_add_newton_nat (p + 1).toNat n m
  rwa [hp_eq] at h

/-- Specialization of Newton's binomial theorem for iterated termirials at $p = 1$, recovering the
additive identity for the first termirial:
$(n+m)\overset{|}{\scriptstyle{+}} = n\overset{|}{\scriptstyle{+}} + n m +
m\overset{|}{\scriptstyle{+}}$. -/
theorem iteratedTermirial_add_one_eq (n m : ℕ) :
    termirial (n + m) = termirial n + n * m + termirial m := by
  have h := iteratedTermirial_add_newton (by decide : (-1 : ℤ) ≤ 1) n m
  have hIcc : Finset.Icc (-1 : ℤ) 1 = insert (-1 : ℤ) (insert (0 : ℤ) {1}) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  norm_num at h
  linarith

/-- Specialization of Newton's binomial theorem for iterated termirials at $p = 2$, recovering the
additive identity for the second termirial:
$(n+m)\overset{(2)}{\overset{|}{\scriptstyle{+}}} = n\overset{(2)}{\overset{|}{\scriptstyle{+}}} +
n \cdot m\overset{|}{\scriptstyle{+}} + m \cdot n\overset{|}{\scriptstyle{+}} +
m\overset{(2)}{\overset{|}{\scriptstyle{+}}}$. -/
theorem iteratedTermirial_add_two_eq (n m : ℕ) :
    secondTermirial (n + m) =
      secondTermirial n + n * termirial m + m * termirial n + secondTermirial m := by
  have h := iteratedTermirial_add_newton (by decide : (-1 : ℤ) ≤ 2) n m
  have hIcc : Finset.Icc (-1 : ℤ) 2 = insert (-1 : ℤ) (insert (0 : ℤ) (insert (1 : ℤ) {2})) := by
    decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  norm_num at h
  linarith

end Papers.arxiv_2005_00348

end
