module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mümün Can, Levent Kargın, Ayhan Dil, Gültekin Soylu, "Euler sums of generalized harmonic numbers
and connected extensions", arXiv:2006.00620v2 (revised March 17, 2021),
https://arxiv.org/abs/2006.00620. Original paper copyright (c) 2020-2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Unsigned $r$-Stirling Numbers of the First Kind, Vieta Expansion, and Nyul--Rácz Identity

This module formalizes the $r$-Stirling and symmetric-polynomial foundations of Section 2 of
Mümün Can, Levent Kargın, Ayhan Dil, and Gültekin Soylu, *"Euler sums of generalized harmonic
numbers and connected extensions"* (`arXiv:2006.00620v2`):
* unsigned $r$-Stirling numbers of the first kind $\genfrac{[}{]}{0pt}{}{q}{j}_r$
  (`rStirlingFirst`), their recurrence and boundary values, and specialization at $r = 0$ to
  `Nat.stirlingFirst`;
* the horizontal rising-factorial generating function
  $\prod_{i=0}^{q-1} (x + r + i) = \sum_{j=0}^q \genfrac{[}{]}{0pt}{}{q}{j}_r x^j$;
* Vieta's elementary symmetric polynomial expansion $\prod_{j=1}^q (x - X_j) =
  \sum_{j=0}^q (-1)^{q - j} e_{q - j}(X_1, \dots, X_q) x^j$ together with a counterexample at
  $(q, r) = (1, 0)$ showing the paper's printed exponent $(-1)^{r - j}$ does not hold;
* Merris's identity $e_{q - j}(n + 1, \dots, n + q) = \genfrac{[}{]}{0pt}{}{q}{j}_{n + 1}$;
* the Nyul--Rácz expansion of $\genfrac{[}{]}{0pt}{}{n}{k}_{r + 1}$ in terms of ordinary
  Stirling numbers of the first kind $\genfrac{[}{]}{0pt}{}{n + 1}{m + 1}$.

## Main declarations

- `Papers.arxiv_2006_00620.rStirlingFirst`, `rStirlingFirst_def`, `rStirlingFirst_eq_zero_of_lt`,
  `rStirlingFirst_self`, `rStirlingFirst_zero_right`, `rStirlingFirst_zero_left`: unsigned
  $r$-Stirling numbers of the first kind and basic identities.
- `Papers.arxiv_2006_00620.prod_add_eq_sum_rStirlingFirst`: horizontal rising-factorial
  generating function.
- `Papers.arxiv_2006_00620.prod_sub_eq_sum_esymm`,
  `Papers.arxiv_2006_00620.vieta_r_exponent_counterexample`: Vieta expansion and counterexample to
  the unbound exponent $(-1)^{r - j}$.
- `Papers.arxiv_2006_00620.esymm_nat_add_one_eq_rStirlingFirst`: Merris's identity.
- `Papers.arxiv_2006_00620.rStirlingFirst_succ_eq_sum_range`,
  `Papers.arxiv_2006_00620.rStirlingFirst_succ_eq_sum_stirlingFirst`: Nyul--Rácz identity.

## Source correspondence

- `arXiv:2006.00620v2`, Section 2, Eqs. `(14)`–`(16)` (`main.tex` lines 397–430) and Section 3
  (`main.tex` lines 946–956): `rStirlingFirst`, `rStirlingFirst_zero_right`, `rStirlingFirst_self`,
  `prod_add_eq_sum_rStirlingFirst`, `prod_sub_eq_sum_esymm`, `vieta_r_exponent_counterexample`,
  `esymm_nat_add_one_eq_rStirlingFirst`.
- `arXiv:2006.00620v2`, Section 2 (Nyul--Rácz expansion in the proof of Theorem 3, `main.tex` lines
  521–533): `rStirlingFirst_succ_eq_sum_range`, `rStirlingFirst_succ_eq_sum_stirlingFirst`.

## Formalization notes

- In `arXiv:2006.00620v2`, Section 2, Eq. `(15)` (`main.tex` lines 417–420), the sign factor in
  Vieta's expansion of $\prod_{j=1}^q (x - X_j)$ is printed as $(-1)^{r - j}$ with an unbound
  exponent $r$ in place of $q$. At $q = 1$, $r = 0$, $X_1 = 1$, and $x = 0$, the printed expression
  evaluates to $1$ whereas $\prod_{j=1}^1 (0 - 1) = -1$ (`vieta_r_exponent_counterexample`).
  Replacing $(-1)^{r - j}$ with $(-1)^{q - j}$ restores the standard Vieta identity
  (`prod_sub_eq_sum_esymm`), and downstream Eq. `(16)` and Theorem 2 are unaffected.
-/

public section

namespace Papers.arxiv_2006_00620

/-- The unsigned $r$-Stirling number of the first kind $\genfrac{[}{]}{0pt}{}{q}{j}_r$, defined
recursively by $\genfrac{[}{]}{0pt}{}{0}{0}_r = 1$, $\genfrac{[}{]}{0pt}{}{0}{j + 1}_r = 0$,
$\genfrac{[}{]}{0pt}{}{q + 1}{0}_r = (r + q)\genfrac{[}{]}{0pt}{}{q}{0}_r$, and
$\genfrac{[}{]}{0pt}{}{q + 1}{j + 1}_r = (r + q)\genfrac{[}{]}{0pt}{}{q}{j + 1}_r +
\genfrac{[}{]}{0pt}{}{q}{j}_r$. -/
@[expose]
def rStirlingFirst : ℕ → ℕ → ℕ → ℕ
  | _, 0, 0 => 1
  | _, 0, _ + 1 => 0
  | r, q + 1, 0 => (r + q) * rStirlingFirst r q 0
  | r, q + 1, j + 1 => (r + q) * rStirlingFirst r q (j + 1) + rStirlingFirst r q j

/-- Pattern-matching characterization of `rStirlingFirst`. -/
theorem rStirlingFirst_def (r q j : ℕ) :
    rStirlingFirst r q j =
      match q, j with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | q + 1, 0 => (r + q) * rStirlingFirst r q 0
      | q + 1, j + 1 => (r + q) * rStirlingFirst r q (j + 1) + rStirlingFirst r q j := by
  cases q <;> cases j <;> rfl

/-- Boundary vanishing $\genfrac{[}{]}{0pt}{}{0}{j + 1}_r = 0$ for all $r, j \in \mathbb{N}$. -/
@[simp, grind =]
theorem rStirlingFirst_zero_succ (r j : ℕ) : rStirlingFirst r 0 (j + 1) = 0 := rfl

/-- Zeroth-column recurrence
$\genfrac{[}{]}{0pt}{}{q + 1}{0}_r = (r + q)\genfrac{[}{]}{0pt}{}{q}{0}_r$ for all
$r, q \in \mathbb{N}$. -/
@[simp, grind =]
theorem rStirlingFirst_succ_zero (r q : ℕ) :
    rStirlingFirst r (q + 1) 0 = (r + q) * rStirlingFirst r q 0 := rfl

/-- Triangular recurrence $\genfrac{[}{]}{0pt}{}{q + 1}{j + 1}_r =
(r + q)\genfrac{[}{]}{0pt}{}{q}{j + 1}_r + \genfrac{[}{]}{0pt}{}{q}{j}_r$ for all
$r, q, j \in \mathbb{N}$. -/
@[simp, grind =]
theorem rStirlingFirst_succ_succ (r q j : ℕ) :
    rStirlingFirst r (q + 1) (j + 1) =
      (r + q) * rStirlingFirst r q (j + 1) + rStirlingFirst r q j := rfl

/-- Unsigned $r$-Stirling numbers of the first kind vanish above the main diagonal ($q < j$). -/
theorem rStirlingFirst_eq_zero_of_lt {r q j : ℕ} (h : q < j) :
    rStirlingFirst r q j = 0 := by
  induction q generalizing j with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp
  | succ q ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [rStirlingFirst_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]
      simp

/-- Diagonal evaluation $\genfrac{[}{]}{0pt}{}{q}{q}_r = 1$ for all $r, q \in \mathbb{N}$. -/
@[simp, grind =]
theorem rStirlingFirst_self (r q : ℕ) : rStirlingFirst r q q = 1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [rStirlingFirst_succ_succ, rStirlingFirst_eq_zero_of_lt q.lt_succ_self, ih]
    simp

/-- Base evaluation $\genfrac{[}{]}{0pt}{}{0}{0}_r = 1$ for all $r \in \mathbb{N}$. -/
@[simp, grind =]
theorem rStirlingFirst_zero_mid (r : ℕ) : rStirlingFirst r 0 0 = 1 := rfl

/-- Rising-product evaluation $\genfrac{[}{]}{0pt}{}{q}{0}_r = \prod_{i=0}^{q-1} (r + i)$ for all
$r, q \in \mathbb{N}$. -/
theorem rStirlingFirst_zero_right (r q : ℕ) :
    rStirlingFirst r q 0 = ∏ i ∈ Finset.range q, (r + i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [rStirlingFirst_succ_zero, ih, Finset.prod_range_succ, mul_comm]

/-- At $r = 0$, the $r$-Stirling number $\genfrac{[}{]}{0pt}{}{q}{j}_0$ coincides with the ordinary
unsigned Stirling number of the first kind `Nat.stirlingFirst q j`. -/
@[simp, grind =]
theorem rStirlingFirst_zero_left (q j : ℕ) :
    rStirlingFirst 0 q j = Nat.stirlingFirst q j := by
  induction q generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp
  | succ q ih =>
    cases j with
    | zero =>
      rw [rStirlingFirst_succ_zero, zero_add, ih 0, Nat.stirlingFirst_succ_zero]
      cases q <;> simp
    | succ j =>
      rw [rStirlingFirst_succ_succ, zero_add, ih (j + 1), ih j, Nat.stirlingFirst_succ_succ]

/-- Horizontal generating function of the $r$-Stirling numbers of the first kind over any
commutative semiring $R$:
$\prod_{i=0}^{q-1} (x + r + i) = \sum_{j=0}^q \genfrac{[}{]}{0pt}{}{q}{j}_r x^j$. -/
theorem prod_add_eq_sum_rStirlingFirst {R : Type*} [CommSemiring R] (r q : ℕ) (x : R) :
    ∏ i ∈ Finset.range q, (x + (r : R) + (i : R)) =
      ∑ j ∈ Finset.range (q + 1), (rStirlingFirst r q j : R) * x ^ j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_range_succ' _ (q + 1)]
    simp only [rStirlingFirst_succ_succ, rStirlingFirst_succ_zero, Nat.cast_add, Nat.cast_mul,
      pow_zero, mul_one]
    have hshift :
        ∑ j ∈ Finset.range (q + 1),
            ((r : R) + (q : R)) * (rStirlingFirst r q j : R) * x ^ j =
          ∑ j ∈ Finset.range (q + 1),
              ((r : R) + (q : R)) * (rStirlingFirst r q (j + 1) : R) * x ^ (j + 1) +
            ((r : R) + (q : R)) * (rStirlingFirst r q 0 : R) := by
      have htop :
          ((r : R) + (q : R)) * (rStirlingFirst r q (q + 1) : R) * x ^ (q + 1) = 0 := by
        simp [rStirlingFirst_eq_zero_of_lt q.lt_succ_self]
      rw [← add_zero (∑ j ∈ Finset.range (q + 1), _), ← htop,
        ← Finset.sum_range_succ _ (q + 1), Finset.sum_range_succ' _ (q + 1), pow_zero, mul_one]
    calc
      (∑ j ∈ Finset.range (q + 1), (rStirlingFirst r q j : R) * x ^ j) * (x + (r : R) + (q : R))
          = (∑ j ∈ Finset.range (q + 1),
              ((r : R) + (q : R)) * (rStirlingFirst r q j : R) * x ^ j) +
            ∑ j ∈ Finset.range (q + 1), (rStirlingFirst r q j : R) * x ^ (j + 1) := by
        rw [show x + (r : R) + (q : R) = ((r : R) + (q : R)) + x by ring, mul_add,
          Finset.sum_mul, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
        · exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
      _ = ∑ k ∈ Finset.range (q + 1),
            (((r : R) + (q : R)) * (rStirlingFirst r q (k + 1) : R) +
              (rStirlingFirst r q k : R)) * x ^ (k + 1) +
          ((r : R) + (q : R)) * (rStirlingFirst r q 0 : R) := by
        rw [hshift, add_right_comm, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Vieta's expansion for an indexed tuple $X : \mathrm{Fin}\,q \to R$ over any commutative ring
$R$: $\prod_{j=0}^{q-1} (x - X_j) = \sum_{j=0}^q (-1)^{q - j} e_{q - j}(X) x^j$. -/
theorem prod_sub_eq_sum_esymm {R : Type*} [CommRing R] (q : ℕ) (X : Fin q → R) (x : R) :
    ∏ j : Fin q, (x - X j) =
      ∑ j ∈ Finset.range (q + 1),
        (-1 : R) ^ (q - j) *
          MvPolynomial.eval X (MvPolynomial.esymm (Fin q) R (q - j)) * x ^ j := by
  let s : Multiset R := (Finset.univ : Finset (Fin q)).val.map X
  have hcard : s.card = q := by simp [s]
  have hprod : (s.map fun w ↦ x - w).prod = ∏ j : Fin q, (x - X j) := by
    rw [Finset.prod_eq_multiset_prod]
    dsimp only [s]
    rw [Multiset.map_map]
    rfl
  have hesymm : ∀ k : ℕ, MvPolynomial.eval X (MvPolynomial.esymm (Fin q) R k) = s.esymm k := by
    intro k
    simpa [s] using MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin q) R k X
  rw [← hprod, Multiset.prod_map_sub_eq_sum_esymm, hcard, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : q + 1 - 1 - j = q - j := by omega
  rw [hsub, Nat.sub_sub_self hjq, hesymm]

/-- Counterexample on $\mathbb{R}$ at $q = 1$, $r = 0$, $X_0 = 1$, and $x = 0$ witnessing that
replacing $(-1)^{q - j}$ by $(-1)^{r - j}$ in Vieta's identity yields $-1 \ne 1$. -/
theorem vieta_r_exponent_counterexample :
    (∏ j : Fin 1, ((0 : ℝ) - (fun _ : Fin 1 ↦ (1 : ℝ)) j)) ≠
      ∑ j ∈ Finset.range (1 + 1),
        (-1 : ℝ) ^ (((0 : ℕ) : ℤ) - (j : ℤ)) *
          MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℝ))
            (MvPolynomial.esymm (Fin 1) ℝ (1 - j)) * (0 : ℝ) ^ j := by
  have hlhs : (∏ j : Fin 1, ((0 : ℝ) - (fun _ : Fin 1 ↦ (1 : ℝ)) j)) = -1 := by norm_num
  have hrhs :
      ∑ j ∈ Finset.range (1 + 1),
          (-1 : ℝ) ^ (((0 : ℕ) : ℤ) - (j : ℤ)) *
            MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℝ))
              (MvPolynomial.esymm (Fin 1) ℝ (1 - j)) * (0 : ℝ) ^ j = 1 := by
    simp [Finset.sum_range_succ]
  rw [hlhs, hrhs]
  norm_num

/-- Merris's identity relating elementary symmetric polynomials at consecutive positive integers to
$r$-Stirling numbers of the first kind: for $j \le q$,
$e_{q - j}(n + 1, n + 2, \dots, n + q) = \genfrac{[}{]}{0pt}{}{q}{j}_{n + 1}$. -/
theorem esymm_nat_add_one_eq_rStirlingFirst (n q j : ℕ) (hj : j ≤ q) :
    MvPolynomial.eval (fun i : Fin q ↦ n + 1 + i.val) (MvPolynomial.esymm (Fin q) ℕ (q - j)) =
      rStirlingFirst (n + 1) q j := by
  let f : Fin q → ℕ := fun i ↦ n + 1 + i.val
  have heval :
      MvPolynomial.eval f (MvPolynomial.esymm (Fin q) ℕ (q - j)) =
        (((Finset.univ : Finset (Fin q)).val.map f).esymm (q - j)) := by
    simpa using MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin q) ℕ (q - j) f
  have hcard : ((Finset.univ : Finset (Fin q)).val).card = q := by simp
  have hcoeff := Multiset.prod_X_add_C_coeff' (Finset.univ : Finset (Fin q)).val f
    (hcard.symm ▸ hj)
  rw [hcard, ← heval] at hcoeff
  rw [← hcoeff]
  have hpoly :
      (((Finset.univ : Finset (Fin q)).val.map fun i : Fin q ↦
          (Polynomial.X : Polynomial ℕ) + Polynomial.C (f i)).prod) =
        ∑ m ∈ Finset.range (q + 1),
          (rStirlingFirst (n + 1) q m : Polynomial ℕ) * (Polynomial.X : Polynomial ℕ) ^ m := by
    calc
      (((Finset.univ : Finset (Fin q)).val.map fun i : Fin q ↦
          (Polynomial.X : Polynomial ℕ) + Polynomial.C (f i)).prod)
          = ∏ i : Fin q,
              (fun k : ℕ ↦ (Polynomial.X : Polynomial ℕ) + Polynomial.C (n + 1 + k)) i.val := by
        simp [f, Finset.prod_eq_multiset_prod]
      _ = ∏ i ∈ Finset.range q,
            ((Polynomial.X : Polynomial ℕ) + ((n + 1 : ℕ) : Polynomial ℕ) +
              (i : Polynomial ℕ)) := by
        rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [add_assoc]
      _ = ∑ m ∈ Finset.range (q + 1),
            (rStirlingFirst (n + 1) q m : Polynomial ℕ) * (Polynomial.X : Polynomial ℕ) ^ m :=
        prod_add_eq_sum_rStirlingFirst (n + 1) q Polynomial.X
  rw [hpoly, Polynomial.finsetSum_coeff]
  simp_rw [← Polynomial.C_eq_natCast, Nat.cast_id, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.lt_succ_of_le hj) hnot

/-- Unconditional Nyul--Rácz identity expressing $(r + 1)$-Stirling numbers of the first kind in
terms of ordinary Stirling numbers of the first kind over $\mathrm{range}\,(n + 1)$:
$\genfrac{[}{]}{0pt}{}{n}{k}_{r + 1} =
\sum_{m=0}^n \genfrac{[}{]}{0pt}{}{n + 1}{m + 1} \binom{m}{k} r^{m - k}$. -/
theorem rStirlingFirst_succ_eq_sum_range (r n k : ℕ) :
    rStirlingFirst (r + 1) n k =
      ∑ m ∈ Finset.range (n + 1),
        Nat.stirlingFirst (n + 1) (m + 1) * m.choose k * r ^ (m - k) := by
  suffices hZ :
      (rStirlingFirst (r + 1) n k : ℤ) =
        ∑ m ∈ Finset.range (n + 1),
          (Nat.stirlingFirst (n + 1) (m + 1) : ℤ) * (m.choose k : ℤ) * (r : ℤ) ^ (m - k) by
    exact_mod_cast hZ
  let Y : Polynomial ℤ := Polynomial.X + Polynomial.C (r : ℤ)
  have hY_ne : Y ≠ 0 := (Polynomial.monic_X_add_C (r : ℤ)).ne_zero
  have hprod1 :
      ∏ i ∈ Finset.range (n + 1), (Y + (i : Polynomial ℤ)) =
        Y * ∑ m ∈ Finset.range (n + 1),
          Polynomial.C (Nat.stirlingFirst (n + 1) (m + 1) : ℤ) * Y ^ m := by
    have h := prod_add_eq_sum_rStirlingFirst 0 (n + 1) Y
    simp only [Nat.cast_zero, add_zero, rStirlingFirst_zero_left] at h
    rw [h, Finset.sum_range_succ' _ (n + 1), Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul,
      add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Polynomial.C_eq_natCast]
    ring
  have hprod2 :
      ∏ i ∈ Finset.range (n + 1), (Y + (i : Polynomial ℤ)) =
        Y * ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (rStirlingFirst (r + 1) n j : ℤ) *
            (Polynomial.X : Polynomial ℤ) ^ j := by
    rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
    congr 1
    have hcongr :
        ∏ i ∈ Finset.range n, (Y + ((i + 1 : ℕ) : Polynomial ℤ)) =
          ∏ i ∈ Finset.range n,
            ((Polynomial.X : Polynomial ℤ) + ((r + 1 : ℕ) : Polynomial ℤ) +
              (i : Polynomial ℤ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [Y]
      rw [Polynomial.C_eq_natCast]
      push_cast
      ring
    rw [hcongr, prod_add_eq_sum_rStirlingFirst (r + 1) n (Polynomial.X : Polynomial ℤ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.C_eq_natCast]
  have hpoly :
      ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (rStirlingFirst (r + 1) n j : ℤ) * (Polynomial.X : Polynomial ℤ) ^ j =
        ∑ m ∈ Finset.range (n + 1),
          Polynomial.C (Nat.stirlingFirst (n + 1) (m + 1) : ℤ) * Y ^ m :=
    mul_left_cancel₀ hY_ne (hprod2.symm.trans hprod1)
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) hpoly
  have hlhs :
      (∑ j ∈ Finset.range (n + 1),
          Polynomial.C (rStirlingFirst (r + 1) n j : ℤ) *
            (Polynomial.X : Polynomial ℤ) ^ j).coeff k =
        (rStirlingFirst (r + 1) n k : ℤ) := by
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · symm
      exact_mod_cast rStirlingFirst_eq_zero_of_lt (by omega : n < k)
  have hrhs :
      (∑ m ∈ Finset.range (n + 1),
          Polynomial.C (Nat.stirlingFirst (n + 1) (m + 1) : ℤ) * Y ^ m).coeff k =
        ∑ m ∈ Finset.range (n + 1),
          (Nat.stirlingFirst (n + 1) (m + 1) : ℤ) * (m.choose k : ℤ) * (r : ℤ) ^ (m - k) := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.coeff_C_mul, mul_assoc]
    congr 1
    have hpow : Y ^ m = ∑ j ∈ Finset.range (m + 1),
        Polynomial.C ((m.choose j : ℤ) * (r : ℤ) ^ (m - j)) *
          (Polynomial.X : Polynomial ℤ) ^ j := by
      dsimp only [Y]
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, map_mul]
      ring
    rw [hpow, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hkm
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < k), Nat.cast_zero, zero_mul]
  exact hlhs.symm.trans (hcoeff.trans hrhs)

/-- Nyul--Rácz identity expressing $(r + 1)$-Stirling numbers of the first kind in terms of
ordinary Stirling numbers of the first kind for $k \le n$:
$\genfrac{[}{]}{0pt}{}{n}{k}_{r + 1} =
\sum_{m=k}^n \genfrac{[}{]}{0pt}{}{n + 1}{m + 1} \binom{m}{k} r^{m - k}$. -/
theorem rStirlingFirst_succ_eq_sum_stirlingFirst (r n k : ℕ) (hk : k ≤ n) :
    rStirlingFirst (r + 1) n k =
      ∑ m ∈ Finset.Icc k n,
        Nat.stirlingFirst (n + 1) (m + 1) * m.choose k * r ^ (m - k) := by
  rw [rStirlingFirst_succ_eq_sum_range,
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right_of_le hk)]
  have hzero :
      ∑ m ∈ Finset.range k,
          Nat.stirlingFirst (n + 1) (m + 1) * m.choose k * r ^ (m - k) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hm)]
  rw [hzero, zero_add, Finset.Ico_add_one_right_eq_Icc]

end Papers.arxiv_2006_00620
