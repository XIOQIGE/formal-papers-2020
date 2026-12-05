module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, "Correlation decay and the
   absence of zeros property of partition functions", arXiv:2011.04915,
   https://arxiv.org/abs/2011.04915, DOI: https://doi.org/10.1002/rsa.21083. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Reciprocal Root Power Sums and Girard's Formula

This module develops the algebraic machinery for reciprocal root power sums of univariate
polynomials with nonvanishing constant term, together with Vieta's formula, Newton's identities,
explicit Girard polynomial expansions, and specialization to real polynomials.

## Main declarations

* `recipRootSum`: reciprocal root power sum $\sum_{\zeta \in \mathrm{roots}(p)} \zeta^{-k}$
  of a complex polynomial $p \in \mathbb{C}[X]$.
* `ne_zero_of_mem_roots_of_eval_zero_ne_zero`,
  `eq_C_eval_zero_mul_prod_one_sub_C_inv_mul_X`,
  `eval_eq_eval_zero_mul_prod_one_sub_div`,
  `coeff_eq_eval_zero_mul_neg_one_pow_mul_esymm`: reciprocal root factorization and Vieta formula
  for complex polynomials with $p(0) \neq 0$.
* `mul_coeff_eq_neg_sum_coeff_mul_recipRootSum`: Newton's identity relating the coefficients of
  $p$ and its reciprocal root power sums.
* `girardWeightSet`, `girardCoeff`, `recipRootSum_eq_girard`: Girard's explicit polynomial
  formula for reciprocal root power sums when $p(0) = 1$.
* `rawGirardFormula`, `rawGirardFormula_ne_recipRootSum`: counterexample to the paper's
  unadjusted $(-1)^k$ prefactor in Girard's formula.
* `realRecipRootSum`, `coe_realRecipRootSum`, `realRecipRootSum_eq_girard`,
  `realRecipRootSum_eq_girard_div_eval_zero`: specialization of reciprocal root power sums to real
  polynomials $p \in \mathbb{R}[X]$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* `eq:iterations-roots` — `mul_coeff_eq_neg_sum_coeff_mul_recipRootSum`
* `eq:roots-in-c` — `recipRootSum_eq_girard`, `realRecipRootSum_eq_girard`
* `eq:roots-additive` — `recipRootSum_mul`, `realRecipRootSum_mul`
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open scoped Polynomial
open Polynomial

/-! ### Reciprocal root power sums and reciprocal root factorization -/

/-- The $k$-th reciprocal root power sum $\sum_{\zeta \in \mathrm{roots}(p)} \zeta^{-k}$ of a
complex polynomial $p \in \mathbb{C}[X]$, counted with multiplicity. -/
noncomputable def recipRootSum (p : ℂ[X]) (k : ℕ) : ℂ :=
  (p.roots.map fun ζ ↦ ζ⁻¹ ^ k).sum

lemma recipRootSum_def (p : ℂ[X]) (k : ℕ) :
    recipRootSum p k = (p.roots.map fun ζ ↦ ζ⁻¹ ^ k).sum :=
  rfl

@[simp, grind =]
lemma recipRootSum_zero_poly (k : ℕ) : recipRootSum (0 : ℂ[X]) k = 0 := by
  simp [recipRootSum]

@[simp, grind =]
lemma recipRootSum_C (c : ℂ) (k : ℕ) : recipRootSum (C c) k = 0 := by
  simp [recipRootSum]

@[simp, grind =]
lemma recipRootSum_one (k : ℕ) : recipRootSum (1 : ℂ[X]) k = 0 := by
  simp [recipRootSum]

@[simp, grind =]
lemma recipRootSum_X_sub_C (a : ℂ) (k : ℕ) : recipRootSum (X - C a) k = a⁻¹ ^ k := by
  simp [recipRootSum]

@[simp, grind =]
lemma recipRootSum_zero_right_eq_card_roots (p : ℂ[X]) :
    recipRootSum p 0 = (Multiset.card p.roots : ℂ) := by
  simp [recipRootSum]

/-- For a nonzero complex polynomial $p$, the zeroth reciprocal root power sum equals the degree
of $p$. -/
lemma recipRootSum_zero_right {p : ℂ[X]} (hp : p ≠ 0) :
    recipRootSum p 0 = (natDegree p : ℂ) := by
  have hp_split : C p.leadingCoeff * (p.roots.map fun ζ ↦ X - C ζ).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hcard : Multiset.card p.roots = natDegree p := by
    conv_rhs => rw [← hp_split]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hp), natDegree_multiset_prod_X_sub_C_eq_card]
  rw [recipRootSum_zero_right_eq_card_roots, hcard]

/-- Scaling a complex polynomial by a nonzero constant preserves all reciprocal root power
sums. -/
lemma recipRootSum_C_mul {c : ℂ} (hc : c ≠ 0) (p : ℂ[X]) (k : ℕ) :
    recipRootSum (C c * p) k = recipRootSum p k := by
  rw [recipRootSum, roots_C_mul p hc, ← recipRootSum]

/-- **Additivity of reciprocal root power sums**: for nonzero complex polynomials $p$ and $q$,
the reciprocal root power sum of $p q$ is the sum of the reciprocal root power sums of $p$ and
$q$. -/
theorem recipRootSum_mul {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    recipRootSum (p * q) k = recipRootSum p k + recipRootSum q k := by
  rw [recipRootSum, roots_mul (mul_ne_zero hp hq), Multiset.map_add, Multiset.sum_add]
  rfl

@[simp, grind =]
lemma recipRootSum_one_sub_C_mul_X {a : ℂ} (ha : a ≠ 0) (k : ℕ) :
    recipRootSum (1 - C a * X) k = a ^ k := by
  have hfac : (1 - C a * X : ℂ[X]) = C (-a) * (X - C a⁻¹) := by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ ha, C_neg, C_neg, C_1]
    ring
  rw [hfac, recipRootSum_C_mul (neg_ne_zero.mpr ha), recipRootSum_X_sub_C, inv_inv]

/-- Every complex root of a polynomial $p \in \mathbb{C}[X]$ with $p(0) \neq 0$ is nonzero. -/
theorem ne_zero_of_mem_roots_of_eval_zero_ne_zero {p : ℂ[X]} (hp0 : p.eval 0 ≠ 0) {ζ : ℂ}
    (hζ : ζ ∈ p.roots) : ζ ≠ 0 := by
  rintro rfl
  exact hp0 (isRoot_of_mem_roots hζ)

/-- **Reciprocal root factorization**: every complex polynomial $p \in \mathbb{C}[X]$ with
$p(0) \neq 0$ factors as $p(X) = p(0) \prod_{\zeta \in \mathrm{roots}(p)} (1 - \zeta^{-1} X)$. -/
theorem eq_C_eval_zero_mul_prod_one_sub_C_inv_mul_X {p : ℂ[X]} (hp0 : p.eval 0 ≠ 0) :
    p = C (p.eval 0) * (p.roots.map fun ζ ↦ 1 - C ζ⁻¹ * X).prod := by
  have hp_split : C p.leadingCoeff * (p.roots.map fun ζ ↦ X - C ζ).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hlin : p.roots.map (fun ζ : ℂ ↦ X - C ζ) =
      p.roots.map (fun ζ : ℂ ↦ C (-ζ) * (1 - C ζ⁻¹ * X)) := by
    refine Multiset.map_congr rfl fun ζ hζ ↦ ?_
    have hζ0 : ζ ≠ 0 := ne_zero_of_mem_roots_of_eval_zero_ne_zero hp0 hζ
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ hζ0, C_neg, C_neg, C_1]
    ring
  have hprod : (p.roots.map fun ζ : ℂ ↦ X - C ζ).prod =
      C (p.roots.map fun ζ : ℂ ↦ -ζ).prod * (p.roots.map fun ζ : ℂ ↦ 1 - C ζ⁻¹ * X).prod := by
    rw [hlin, Multiset.prod_map_mul]
    congr 1
    rw [map_multiset_prod C, Multiset.map_map]
    rfl
  have heval0 : p.eval 0 = p.leadingCoeff * (p.roots.map fun ζ : ℂ ↦ -ζ).prod := by
    conv_lhs => rw [← hp_split, hprod]
    simp [eval_multiset_prod]
  conv_lhs => rw [← hp_split]
  rw [hprod, ← mul_assoc, ← C_mul, ← heval0]

/-- Pointwise reciprocal root factorization: if $p \in \mathbb{C}[X]$ satisfies $p(0) \neq 0$,
then $p(z) = p(0) \prod_{\zeta \in \mathrm{roots}(p)} (1 - z / \zeta)$ for every
$z \in \mathbb{C}$. -/
theorem eval_eq_eval_zero_mul_prod_one_sub_div {p : ℂ[X]} (hp0 : p.eval 0 ≠ 0) (z : ℂ) :
    p.eval z = p.eval 0 * (p.roots.map fun ζ ↦ 1 - z / ζ).prod := by
  conv_lhs => rw [eq_C_eval_zero_mul_prod_one_sub_C_inv_mul_X hp0]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun ζ _ ↦ ?_
  simp [div_eq_inv_mul]

private lemma coeff_multiset_prod_one_sub_C_mul_X {R : Type*} [CommRing R] (s : Multiset R)
    (i : ℕ) : ((s.map fun a ↦ 1 - C a * X).prod).coeff i = (-1) ^ i * s.esymm i := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rcases i with _ | i
    · simp
    · simp [coeff_one, Multiset.esymm_of_card_lt (s := (0 : Multiset R)) (n := i + 1) (by simp)]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    rcases i with _ | i
    · simp [ih 0]
    · have hmul : ((1 - C a * X) * (s.map fun b ↦ 1 - C b * X).prod).coeff (i + 1) =
          ((s.map fun b ↦ 1 - C b * X).prod).coeff (i + 1) -
            a * ((s.map fun b ↦ 1 - C b * X).prod).coeff i := by
        rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul]
      rw [hmul, ih (i + 1), ih i, Multiset.esymm_cons]
      ring

/-- **Vieta's formula for reciprocal roots**: if $p \in \mathbb{C}[X]$ satisfies $p(0) \neq 0$,
then the $i$-th coefficient of $p$ equals $p(0) (-1)^i e_i(\zeta_1^{-1}, \dots, \zeta_n^{-1})$. -/
theorem coeff_eq_eval_zero_mul_neg_one_pow_mul_esymm {p : ℂ[X]} (hp0 : p.eval 0 ≠ 0) (i : ℕ) :
    p.coeff i = p.eval 0 * (-1) ^ i * (p.roots.map (·⁻¹)).esymm i := by
  conv_lhs => rw [eq_C_eval_zero_mul_prod_one_sub_C_inv_mul_X hp0]
  have hmap : (p.roots.map fun ζ : ℂ ↦ 1 - C ζ⁻¹ * X) =
      (p.roots.map (·⁻¹)).map fun a : ℂ ↦ 1 - C a * X := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, coeff_C_mul, coeff_multiset_prod_one_sub_C_mul_X, mul_assoc]

/-! ### Newton's identity for reciprocal root power sums -/

/-- **Newton's identity for reciprocal root power sums**: for every $p \in \mathbb{C}[X]$ with
$p(0) \neq 0$ and every $k \in \mathbb{N}$,
$$k c_k(p) = -\sum_{i=0}^{k-1} c_i(p) \,\mathrm{recipRootSum}(p, k - i).$$ -/
theorem mul_coeff_eq_neg_sum_coeff_mul_recipRootSum {p : ℂ[X]} (hp0 : p.eval 0 ≠ 0) (k : ℕ) :
    (k : ℂ) * p.coeff k = -∑ i ∈ Finset.range k, p.coeff i * recipRootSum p (k - i) := by
  let s : Multiset ℂ := p.roots.map (·⁻¹)
  have hpow (j : ℕ) : (s.map (· ^ j)).sum = recipRootSum p j := by
    rw [recipRootSum, Multiset.map_map]
    rfl
  have hnewt := congrArg (fun x : ℂ ↦ p.eval 0 * (-1 : ℂ) ^ k * x) (Multiset.mul_esymm_eq_sum s k)
  have hlhs : p.eval 0 * (-1 : ℂ) ^ k * ((k : ℂ) * s.esymm k) = (k : ℂ) * p.coeff k := by
    rw [coeff_eq_eval_zero_mul_neg_one_pow_mul_esymm hp0 k]
    ring
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + 1) = -1 := by
    rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega, pow_succ, pow_mul]
    norm_num
  rw [hlhs] at hnewt
  have hrhs : p.eval 0 * (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (k + 1) *
        ∑ a ∈ Finset.antidiagonal k with a.1 < k,
          (-1 : ℂ) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum) =
      -∑ a ∈ Finset.antidiagonal k with a.1 < k, p.coeff a.1 * recipRootSum p a.2 := by
    calc
      p.eval 0 * (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (k + 1) *
          ∑ a ∈ Finset.antidiagonal k with a.1 < k,
            (-1 : ℂ) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum)
        = -(p.eval 0 * ∑ a ∈ Finset.antidiagonal k with a.1 < k,
            (-1 : ℂ) ^ a.1 * s.esymm a.1 * (s.map (· ^ a.2)).sum) := by
          rw [← mul_assoc, mul_assoc (p.eval 0), hsign]
          ring
      _ = -∑ a ∈ Finset.antidiagonal k with a.1 < k, p.coeff a.1 * recipRootSum p a.2 := by
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hpow a.2, coeff_eq_eval_zero_mul_neg_one_pow_mul_esymm hp0 a.1]
          ring
  rw [hrhs] at hnewt
  rw [hnewt, neg_inj]
  refine Finset.sum_nbij' (fun a ↦ a.1) (fun i ↦ (i, k - i)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    exact Finset.mem_range.mpr ha.2
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_antidiagonal]
    exact ⟨by omega, hi⟩
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    ext <;> omega
  · intro _ _
    rfl
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
    have ha2 : a.2 = k - a.1 := by omega
    rw [ha2]

/-! ### Girard's formula, raw-formula witness, and real polynomial specialization -/

/-- The finite set $\Gamma_k$ of weight tuples $m : \mathrm{Fin}\,k \to \mathbb{N}$ satisfying
$\sum_{i=0}^{k-1} (i + 1) m_i = k$. -/
def girardWeightSet (k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter fun m ↦
    ∑ i : Fin k, (i.1 + 1) * m i = k

lemma girardWeightSet_def (k : ℕ) :
    girardWeightSet k = (Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter fun m ↦
      ∑ i : Fin k, (i.1 + 1) * m i = k :=
  rfl

@[simp, grind =]
lemma mem_girardWeightSet_iff {k : ℕ} {m : Fin k → ℕ} :
    m ∈ girardWeightSet k ↔ ∑ i : Fin k, (i.1 + 1) * m i = k := by
  rw [girardWeightSet, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
  rw [Finset.mem_range]
  have hj : (j.1 + 1) * m j ≤ ∑ i : Fin k, (i.1 + 1) * m i :=
    Finset.single_le_sum (f := fun i : Fin k ↦ (i.1 + 1) * m i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)
  have hm : m j ≤ (j.1 + 1) * m j := Nat.le_mul_of_pos_left _ (Nat.succ_pos j.1)
  omega

/-- The real combinatorial coefficient
$k \frac{(\sum_i m_i - 1)!}{\prod_i m_i!} (-1)^{\sum_i m_i}$ appearing in Girard's formula for
reciprocal root power sums. -/
noncomputable def girardCoeff (k : ℕ) (m : Fin k → ℕ) : ℝ :=
  (k : ℝ) * (((∑ i, m i) - 1).factorial : ℝ) / (∏ i, ((m i).factorial : ℝ)) *
    (-1 : ℝ) ^ (∑ i, m i)

lemma girardCoeff_def (k : ℕ) (m : Fin k → ℕ) :
    girardCoeff k m =
      (k : ℝ) * (((∑ i, m i) - 1).factorial : ℝ) / (∏ i, ((m i).factorial : ℝ)) *
        (-1 : ℝ) ^ (∑ i, m i) :=
  rfl

/-- The paper's unadjusted Girard expression carrying the extraneous $(-1)^k$ prefactor. -/
noncomputable def rawGirardFormula (p : ℂ[X]) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * (k : ℂ) * ∑ m ∈ girardWeightSet k,
    (((∑ i, m i) - 1).factorial : ℂ) / (∏ i, ((m i).factorial : ℂ)) *
      ∏ i : Fin k, (-p.coeff (i.1 + 1)) ^ m i

lemma rawGirardFormula_def (p : ℂ[X]) (k : ℕ) :
    rawGirardFormula p k =
      (-1 : ℂ) ^ k * (k : ℂ) * ∑ m ∈ girardWeightSet k,
        (((∑ i, m i) - 1).factorial : ℂ) / (∏ i, ((m i).factorial : ℂ)) *
          ∏ i : Fin k, (-p.coeff (i.1 + 1)) ^ m i :=
  rfl

/-- On $p(X) = 1 - X$ (which satisfies $p(0) = 1$) and $k = 1$, the unadjusted Girard expression
with the $(-1)^k$ prefactor equals $-1$, whereas the reciprocal root power sum equals $+1$. -/
theorem rawGirardFormula_ne_recipRootSum :
    rawGirardFormula (1 - X : ℂ[X]) 1 ≠ recipRootSum (1 - X : ℂ[X]) 1 := by
  have hset : girardWeightSet 1 = {fun _ : Fin 1 ↦ 1} := by
    ext m
    rw [mem_girardWeightSet_iff, Finset.mem_singleton, Fin.sum_univ_one]
    constructor
    · intro hm
      ext i
      rw [Subsingleton.elim i 0]
      omega
    · rintro rfl
      rfl
  have hcoeff : (1 - X : ℂ[X]).coeff 1 = -1 := by
    rw [coeff_sub, coeff_one, coeff_X]
    norm_num
  have hraw : rawGirardFormula (1 - X : ℂ[X]) 1 = -1 := by
    rw [rawGirardFormula, hset, Finset.sum_singleton, Fin.sum_univ_one, Fin.prod_univ_one,
      Fin.prod_univ_one]
    simp only [Fin.val_zero, zero_add, hcoeff, Nat.sub_self, Nat.factorial_zero, Nat.factorial_one]
    norm_num
  have hrec : recipRootSum (1 - X : ℂ[X]) 1 = 1 := by
    simpa using recipRootSum_one_sub_C_mul_X (a := (1 : ℂ)) one_ne_zero 1
  rw [hraw, hrec]
  norm_num

private lemma sum_bounds_of_mem_girardWeightSet {k : ℕ} (hk : 1 ≤ k) {m : Fin k → ℕ}
    (hm : m ∈ girardWeightSet k) : 1 ≤ ∑ i : Fin k, m i ∧ ∑ i : Fin k, m i ≤ k := by
  rw [mem_girardWeightSet_iff] at hm
  refine ⟨?_, ?_⟩
  · by_contra! h0
    have hall : ∀ i : Fin k, m i = 0 := fun i ↦ by
      have hi : m i ≤ ∑ j : Fin k, m j :=
        Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hsum : ∑ i : Fin k, (i.1 + 1) * m i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    omega
  · calc
      ∑ i : Fin k, m i = ∑ i : Fin k, 1 * m i := by simp
      _ ≤ ∑ i : Fin k, (i.1 + 1) * m i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Nat.mul_le_mul_right (m i) (Nat.succ_pos i.1)
      _ = k := hm

private lemma one_add_mul_geom_neg {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    (1 + q) * ∑ j ∈ Finset.range k, (-q) ^ j = 1 - (-q) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma coeff_eq_zero_of_X_pow_dvd {R : Type*} [CommSemiring R] {P : R[X]} {k j : ℕ}
    (hdvd : X ^ k ∣ P) (hj : j < k) : P.coeff j = 0 := by
  rcases hdvd with ⟨B, rfl⟩
  rw [coeff_X_pow_mul']
  simp [hj.not_ge]

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private noncomputable def girardTruncPoly (p : ℂ[X]) (k : ℕ) : ℂ[X] :=
  ∑ i : Fin k, C (p.coeff (i.1 + 1)) * X ^ (i.1 + 1)

private noncomputable def girardLogPoly (p : ℂ[X]) (k : ℕ) : ℂ[X] :=
  ∑ M ∈ Finset.Icc 1 k, C ((-1 : ℂ) ^ (M - 1) / (M : ℂ)) * girardTruncPoly p k ^ M

private lemma recipRootSum_eq_neg_mul_girardLogPoly_coeff {p : ℂ[X]} (hp0 : p.eval 0 = 1) {k : ℕ}
    (hk : 1 ≤ k) :
    recipRootSum p k = -(k : ℂ) * (girardLogPoly p k).coeff k := by
  classical
  have hp_ne : p.eval 0 ≠ 0 := by simp [hp0]
  set Q := girardTruncPoly p k
  set L := girardLogPoly p k
  have hQ_coeff_zero : Q.coeff 0 = 0 := by
    dsimp [Q, girardTruncPoly]
    rw [coeff_finset_sum]
    simp [coeff_X_pow]
  have hQ_coeff_pos : ∀ r, 1 ≤ r → r ≤ k → Q.coeff r = p.coeff r := by
    intro r hr1 hrk
    let idx : Fin k := ⟨r - 1, by omega⟩
    have hidx : idx.1 + 1 = r := by dsimp [idx]; omega
    simp only [Q, girardTruncPoly, coeff_finset_sum, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single idx]
    · simp [hidx]
    · intro j _ hj
      have hjr : r ≠ j.1 + 1 := fun hEq ↦ hj (by ext; dsimp [idx]; omega)
      simp only [hjr, ↓reduceIte]
    · simp
  have h1Q_coeff : ∀ i ≤ k, (1 + Q).coeff i = p.coeff i := by
    intro i hik
    rcases i.eq_zero_or_pos with rfl | hi
    · rw [coeff_add, coeff_one, ite_eq_left rfl, hQ_coeff_zero, add_zero,
        coeff_zero_eq_eval_zero, hp0]
    · rw [coeff_add, coeff_one]
      simp only [hi.ne', ↓reduceIte, zero_add]
      exact hQ_coeff_pos i hi hik
  have hX_dvd_Q : X ∣ Q := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [pow_succ']
    exact dvd_mul_of_dvd_right (dvd_mul_right X (X ^ i.1)) _
  have hderiv_L : (1 + Q) * derivative L = (1 - (-Q) ^ k) * derivative Q := by
    have hdL : derivative L = (∑ j ∈ Finset.range k, (-Q) ^ j) * derivative Q := by
      simp only [L, girardLogPoly, derivative_sum, derivative_C_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_nbij' (fun M ↦ M - 1) (fun j ↦ j + 1)
        (fun M hM ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hM; omega))
        (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun M hM ↦ by have := Finset.mem_Icc.mp hM; omega)
        (fun _ _ ↦ by omega) fun M hM ↦ ?_
      rw [Finset.mem_Icc] at hM
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hneg_pow : C ((-1 : ℂ) ^ (M - 1)) * Q ^ (M - 1) = (-Q) ^ (M - 1) := by
        rw [map_pow, C_neg, C_1, ← mul_pow, neg_one_mul]
      rw [derivative_pow, ← mul_assoc, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hM0, hneg_pow]
    rw [hdL, ← mul_assoc, one_add_mul_geom_neg]
  have hrec : ∀ r, 1 ≤ r → r ≤ k →
      ∑ i ∈ Finset.range r, p.coeff i * (((r - i : ℕ) : ℂ) * L.coeff (r - i)) =
        (r : ℂ) * p.coeff r := by
    intro r hr1 hrk
    have hdvd : X ^ k ∣ (-Q) ^ k * derivative Q :=
      dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_neg.mpr hX_dvd_Q) k) _
    have hvan : ((-Q) ^ k * derivative Q).coeff (r - 1) = 0 :=
      coeff_eq_zero_of_X_pow_dvd hdvd (by omega)
    have hce := congrArg (fun P : ℂ[X] ↦ P.coeff (r - 1)) hderiv_L
    have hr_nat : (r - 1).succ = r := by omega
    have hr_cast : ((r - 1 : ℕ) : ℂ) + 1 = (r : ℂ) := by exact_mod_cast hr_nat
    rw [sub_mul, one_mul, coeff_sub, hvan, sub_zero, coeff_derivative,
      show r - 1 + 1 = r by omega, hQ_coeff_pos r hr1 hrk, hr_cast] at hce
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
      (1 + Q).coeff i * (derivative L).coeff j, hr_nat] at hce
    calc
      ∑ i ∈ Finset.range r, p.coeff i * (((r - i : ℕ) : ℂ) * L.coeff (r - i))
        = ∑ i ∈ Finset.range r, (1 + Q).coeff i * (derivative L).coeff (r - 1 - i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hri_nat : r - 1 - i + 1 = r - i := by omega
          have hri_cast : ((r - 1 - i : ℕ) : ℂ) + 1 = ((r - i : ℕ) : ℂ) := by
            exact_mod_cast hri_nat
          rw [h1Q_coeff i (by omega), coeff_derivative, hri_nat, hri_cast,
            mul_comm (L.coeff (r - i))]
      _ = (r : ℂ) * p.coeff r := by rw [hce, mul_comm]
  have hmatch : ∀ r, 1 ≤ r → r ≤ k → ((r : ℕ) : ℂ) * L.coeff r = -recipRootSum p r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr1 hrk
      have h1 := hrec r hr1 hrk
      have h2 := mul_coeff_eq_neg_sum_coeff_mul_recipRootSum hp_ne r
      have h2' : ∑ i ∈ Finset.range r, p.coeff i * (-recipRootSum p (r - i)) =
          (r : ℂ) * p.coeff r := by
        simp only [mul_neg, Finset.sum_neg_distrib]; linear_combination -h2
      have hdiff : ∑ i ∈ Finset.range r, p.coeff i *
          ((((r - i : ℕ) : ℂ) * L.coeff (r - i)) - (-recipRootSum p (r - i))) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2', sub_self]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hr1)] at hdiff
      have hrest : ∑ i ∈ (Finset.range r).erase 0, p.coeff i *
          ((((r - i : ℕ) : ℂ) * L.coeff (r - i)) - (-recipRootSum p (r - i))) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_erase, Finset.mem_range] at hi
        rw [ih (r - i) (by omega) (by omega) (by omega), sub_self, mul_zero]
      rw [hrest, add_zero, Nat.sub_zero, coeff_zero_eq_eval_zero, hp0, one_mul,
        sub_eq_zero] at hdiff
      exact hdiff
  have hmk := hmatch k hk le_rfl
  linear_combination hmk

/-- **Girard's formula for reciprocal root power sums**: for every complex polynomial
$p \in \mathbb{C}[X]$ with $p(0) = 1$ and every integer $k \ge 1$,
$$\mathrm{recipRootSum}(p, k) = \sum_{m \in \Gamma_k} \mathrm{girardCoeff}(k, m)
  \prod_{i=0}^{k-1} c_{i+1}(p)^{m_i}.$$ -/
theorem recipRootSum_eq_girard {p : ℂ[X]} (hp0 : p.eval 0 = 1) {k : ℕ} (hk : 1 ≤ k) :
    recipRootSum p k =
      ∑ m ∈ girardWeightSet k, (girardCoeff k m : ℂ) * ∏ i : Fin k, p.coeff (i.1 + 1) ^ m i := by
  classical
  set Q := girardTruncPoly p k
  set L := girardLogPoly p k
  have hLk : recipRootSum p k = -(k : ℂ) * L.coeff k :=
    recipRootSum_eq_neg_mul_girardLogPoly_coeff hp0 hk
  have hQM_coeff : ∀ M, (Q ^ M).coeff k =
      ∑ m ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) M).filter
          (fun m ↦ ∑ i : Fin k, (i.1 + 1) * m i = k),
        (Nat.multinomial Finset.univ m : ℂ) * ∏ i : Fin k, p.coeff (i.1 + 1) ^ m i := by
    intro M
    dsimp [Q, girardTruncPoly]
    rw [Finset.sum_pow_eq_sum_piAntidiag, coeff_finset_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hprod : (∏ i ∈ (Finset.univ : Finset (Fin k)),
          (C (p.coeff (i.1 + 1)) * X ^ (i.1 + 1)) ^ m i) =
        C (∏ i : Fin k, p.coeff (i.1 + 1) ^ m i) *
          X ^ (∑ i : Fin k, (i.1 + 1) * m i) := by
      simp_rw [mul_pow, ← map_pow, ← pow_mul, Finset.prod_mul_distrib, ← map_prod,
        Finset.prod_pow_eq_pow_sum]
    rw [← C_eq_natCast, hprod, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
    by_cases hsum : ∑ i : Fin k, (i.1 + 1) * m i = k
    · simp [hsum]
    · have hne : k ≠ ∑ i : Fin k, (i.1 + 1) * m i := fun h ↦ hsum h.symm
      simp [hsum, hne]
  have hL_coeff : L.coeff k = ∑ M ∈ Finset.Icc 1 k,
      ((-1 : ℂ) ^ (M - 1) / (M : ℂ)) * (Q ^ M).coeff k := by
    dsimp only [L, girardLogPoly, Q]
    rw [coeff_finset_sum]
    simp
  rw [hLk, hL_coeff, Finset.mul_sum]
  simp_rw [hQM_coeff, Finset.mul_sum]
  have hindep : ∑ M ∈ Finset.Icc 1 k,
      ∑ m ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) M).filter
          (fun m ↦ ∑ i : Fin k, (i.1 + 1) * m i = k),
        -(k : ℂ) * (((-1 : ℂ) ^ (M - 1) / (M : ℂ)) *
          ((Nat.multinomial Finset.univ m : ℂ) * ∏ i : Fin k, p.coeff (i.1 + 1) ^ m i)) =
      ∑ M ∈ Finset.Icc 1 k,
      ∑ m ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) M).filter
          (fun m ↦ ∑ i : Fin k, (i.1 + 1) * m i = k),
        -(k : ℂ) * (((-1 : ℂ) ^ ((∑ i : Fin k, m i) - 1) / ((∑ i : Fin k, m i : ℕ) : ℂ)) *
          ((Nat.multinomial Finset.univ m : ℂ) * ∏ i : Fin k, p.coeff (i.1 + 1) ^ m i)) := by
    refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hm
    rw [hm.1.1]
  rw [hindep, ← Finset.sum_biUnion]
  · have hbi : (Finset.Icc 1 k).biUnion (fun M ↦
        (Finset.piAntidiag (Finset.univ : Finset (Fin k)) M).filter
          fun m ↦ ∑ i : Fin k, (i.1 + 1) * m i = k) = girardWeightSet k := by
      ext m
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_piAntidiag,
        Finset.mem_univ, implies_true, and_true, mem_girardWeightSet_iff]
      refine ⟨fun ⟨_, _, _, hm⟩ ↦ hm, fun hm ↦ ?_⟩
      have hb := sum_bounds_of_mem_girardWeightSet hk (mem_girardWeightSet_iff.mpr hm)
      exact ⟨∑ i : Fin k, m i, hb, rfl, hm⟩
    rw [hbi]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hb := sum_bounds_of_mem_girardWeightSet hk hm
    set M := ∑ i : Fin k, m i
    have hM1 : 1 ≤ M := hb.1
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdvd : (∏ i : Fin k, (m i).factorial) ∣ M.factorial :=
      Nat.prod_factorial_dvd_factorial_sum Finset.univ m
    have hmult : (Nat.multinomial Finset.univ m : ℂ) =
        (M.factorial : ℂ) / ∏ i : Fin k, ((m i).factorial : ℂ) := by
      rw [Nat.multinomial, show ∑ i ∈ (Finset.univ : Finset (Fin k)), m i = M from rfl]
      have hprod_ne : (∏ i : Fin k, ((m i).factorial : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [eq_div_iff hprod_ne, ← Nat.cast_prod, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    have hfac : (M.factorial : ℂ) = (M : ℂ) * (((M - 1).factorial : ℂ)) := by
      rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
    have hsign : -((-1 : ℂ) ^ (M - 1)) = (-1 : ℂ) ^ M := by
      conv_rhs => rw [show M = M - 1 + 1 by omega, pow_succ]
      ring
    rw [girardCoeff]
    push_cast
    rw [hmult, hfac]
    have hscalar : -(k : ℂ) * (((-1 : ℂ) ^ (M - 1) / (M : ℂ)) *
        (((M : ℂ) * ((M - 1).factorial : ℂ) / ∏ i : Fin k, ((m i).factorial : ℂ)) *
          ∏ i : Fin k, p.coeff (i.1 + 1) ^ m i)) =
        ((k : ℂ) * ((M - 1).factorial : ℂ) / (∏ i : Fin k, ((m i).factorial : ℂ)) *
          (-1 : ℂ) ^ M) * ∏ i : Fin k, p.coeff (i.1 + 1) ^ m i := by
      calc
        -(k : ℂ) * (((-1 : ℂ) ^ (M - 1) / (M : ℂ)) *
            (((M : ℂ) * ((M - 1).factorial : ℂ) / ∏ i : Fin k, ((m i).factorial : ℂ)) *
              ∏ i : Fin k, p.coeff (i.1 + 1) ^ m i))
          = ((k : ℂ) * (-((-1 : ℂ) ^ (M - 1))) * (((M : ℂ) / (M : ℂ)) *
              (((M - 1).factorial : ℂ) / ∏ i : Fin k, ((m i).factorial : ℂ)))) *
              ∏ i : Fin k, p.coeff (i.1 + 1) ^ m i := by ring
        _ = ((k : ℂ) * ((M - 1).factorial : ℂ) / (∏ i : Fin k, ((m i).factorial : ℂ)) *
              (-1 : ℂ) ^ M) * ∏ i : Fin k, p.coeff (i.1 + 1) ^ m i := by
          rw [div_self hM0, one_mul, hsign]
          ring
    exact hscalar
  · intro M₁ _ M₂ _ hne
    exact Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
      rw [Finset.mem_filter, Finset.mem_piAntidiag] at hm₁ hm₂
      exact hne (hm₁.1.1.symm.trans hm₂.1.1)

/-- The $k$-th reciprocal root power sum of a real polynomial $p \in \mathbb{R}[X]$, defined as
the real part of the reciprocal root power sum of its complexification $p_{\mathbb{C}}$. -/
noncomputable def realRecipRootSum (p : ℝ[X]) (k : ℕ) : ℝ :=
  (recipRootSum (p.map (algebraMap ℝ ℂ)) k).re

lemma realRecipRootSum_def (p : ℝ[X]) (k : ℕ) :
    realRecipRootSum p k = (recipRootSum (p.map (algebraMap ℝ ℂ)) k).re :=
  rfl

@[simp, grind =]
lemma realRecipRootSum_zero_poly (k : ℕ) : realRecipRootSum (0 : ℝ[X]) k = 0 := by
  simp [realRecipRootSum]

@[simp, grind =]
lemma realRecipRootSum_C (c : ℝ) (k : ℕ) : realRecipRootSum (C c) k = 0 := by
  simp [realRecipRootSum]

@[simp, grind =]
lemma realRecipRootSum_one (k : ℕ) : realRecipRootSum (1 : ℝ[X]) k = 0 := by
  simp [realRecipRootSum]

/-- Scaling a real polynomial by a nonzero real constant preserves all reciprocal root power sums.
-/
lemma realRecipRootSum_C_mul {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) (k : ℕ) :
    realRecipRootSum (C c * p) k = realRecipRootSum p k := by
  have hc' : algebraMap ℝ ℂ c ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [realRecipRootSum, Polynomial.map_mul, Polynomial.map_C, recipRootSum_C_mul hc',
    ← realRecipRootSum]

/-- **Additivity of real reciprocal root power sums**: for nonzero real polynomials $p$ and $q$,
the reciprocal root power sum of $p q$ equals the sum of those of $p$ and $q$. -/
theorem realRecipRootSum_mul {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    realRecipRootSum (p * q) k = realRecipRootSum p k + realRecipRootSum q k := by
  have hp' : p.map (algebraMap ℝ ℂ) ≠ 0 := map_ne_zero hp
  have hq' : q.map (algebraMap ℝ ℂ) ≠ 0 := map_ne_zero hq
  rw [realRecipRootSum, Polynomial.map_mul, recipRootSum_mul hp' hq', Complex.add_re,
    ← realRecipRootSum, ← realRecipRootSum]

private lemma eval_map_real_complex (p : ℝ[X]) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [eval_map]
  exact eval₂_hom (algebraMap ℝ ℂ) x

private lemma eval_zero_map_real_complex (p : ℝ[X]) :
    (p.map (algebraMap ℝ ℂ)).eval 0 = ((p.eval 0 : ℝ) : ℂ) := by
  simpa using eval_map_real_complex p 0

/-- For every real polynomial $p \in \mathbb{R}[X]$ with $p(0) \neq 0$, the complex reciprocal
root power sum of $p_{\mathbb{C}}$ is purely real and coincides with `realRecipRootSum p k`. -/
theorem coe_realRecipRootSum {p : ℝ[X]} (hp0 : p.eval 0 ≠ 0) (k : ℕ) :
    ((realRecipRootSum p k : ℝ) : ℂ) = recipRootSum (p.map (algebraMap ℝ ℂ)) k := by
  let pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hp0C : ((p.eval 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0
  have hpC0 : pC.eval 0 ≠ 0 := by
    rw [eval_zero_map_real_complex]
    exact hp0C
  suffices hreal : ∃ r : ℝ, (r : ℂ) = recipRootSum pC k by
    rcases hreal with ⟨r, hr⟩
    rw [realRecipRootSum, show p.map (algebraMap ℝ ℂ) = pC from rfl, ← hr, Complex.ofReal_re]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · refine ⟨(Multiset.card pC.roots : ℝ), ?_⟩
      rw [recipRootSum_zero_right_eq_card_roots]
      norm_cast
    · have hnewt := mul_coeff_eq_neg_sum_coeff_mul_recipRootSum hpC0 k
      have h0mem : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk
      rw [← Finset.add_sum_erase _ _ h0mem, Nat.sub_zero] at hnewt
      have hpC_c0 : pC.coeff 0 = ((p.eval 0 : ℝ) : ℂ) := by
        rw [coeff_zero_eq_eval_zero, eval_zero_map_real_complex]
      have hsolve : recipRootSum pC k =
          (-(k : ℂ) * pC.coeff k -
            ∑ i ∈ (Finset.range k).erase 0, pC.coeff i * recipRootSum pC (k - i)) /
              ((p.eval 0 : ℝ) : ℂ) := by
        rw [hpC_c0] at hnewt
        rw [eq_div_iff hp0C]
        linear_combination hnewt
      have hsum_real : ∃ s : ℝ, (s : ℂ) =
          ∑ i ∈ (Finset.range k).erase 0, pC.coeff i * recipRootSum pC (k - i) := by
        refine ⟨∑ i ∈ (Finset.range k).erase 0,
            p.coeff i * (recipRootSum pC (k - i)).re, ?_⟩
        push_cast
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_erase, Finset.mem_range] at hi
        rcases ih (k - i) (by omega) with ⟨ri, hri⟩
        have hre : ((recipRootSum pC (k - i)).re : ℂ) = recipRootSum pC (k - i) := by
          rw [← hri, Complex.ofReal_re]
        rw [hre]
        simp [pC]
      rcases hsum_real with ⟨s, hs⟩
      refine ⟨(-(k : ℝ) * p.coeff k - s) / p.eval 0, ?_⟩
      rw [hsolve, ← hs]
      push_cast
      simp [pC]

/-- **Girard's formula for real polynomials**: for every $p \in \mathbb{R}[X]$ with $p(0) = 1$ and
every integer $k \ge 1$,
$$\mathrm{realRecipRootSum}(p, k) = \sum_{m \in \Gamma_k} \mathrm{girardCoeff}(k, m)
  \prod_{i=0}^{k-1} c_{i+1}(p)^{m_i}.$$ -/
theorem realRecipRootSum_eq_girard {p : ℝ[X]} (hp0 : p.eval 0 = 1) {k : ℕ} (hk : 1 ≤ k) :
    realRecipRootSum p k =
      ∑ m ∈ girardWeightSet k, girardCoeff k m * ∏ i : Fin k, p.coeff (i.1 + 1) ^ m i := by
  have hpC0 : (p.map (algebraMap ℝ ℂ)).eval 0 = 1 := by
    rw [eval_zero_map_real_complex, hp0, Complex.ofReal_one]
  have hC := recipRootSum_eq_girard hpC0 hk
  have hcoe := coe_realRecipRootSum (p := p) (by simp [hp0]) k
  rw [← hcoe] at hC
  apply Complex.ofReal_injective
  rw [hC]
  push_cast
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Normalized Girard formula for real polynomials with arbitrary nonzero constant term
$p(0) \neq 0$: normalizing $p$ by $p(0)^{-1}$ expresses `realRecipRootSum p k` as a polynomial in
the normalized coefficients $c_{i+1}(p) / p(0)$. -/
theorem realRecipRootSum_eq_girard_div_eval_zero {p : ℝ[X]} (hp0 : p.eval 0 ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    realRecipRootSum p k =
      ∑ m ∈ girardWeightSet k,
        girardCoeff k m * ∏ i : Fin k, (p.coeff (i.1 + 1) / p.eval 0) ^ m i := by
  let q : ℝ[X] := C (p.eval 0)⁻¹ * p
  have hq0 : q.eval 0 = 1 := by
    simp [q, inv_mul_cancel₀ hp0]
  have hscale : realRecipRootSum q k = realRecipRootSum p k :=
    realRecipRootSum_C_mul (inv_ne_zero hp0) p k
  rw [← hscale, realRecipRootSum_eq_girard hq0 hk]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [q, div_eq_inv_mul]

end Papers.arxiv_2011_04915
