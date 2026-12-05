module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Varchenko, "Determinant of
   $\mathbb F_p$-hypergeometric solutions under ample reduction", arXiv:2010.11275,
   https://arxiv.org/abs/2010.11275. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_11275.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathbb{F}_p$-Hypergeometric Solutions, Ample Reduction, and Coefficient Formulas

This module formalizes Sections 2.4–2.6 and Section 3.1 of Alexander Varchenko,
*Determinant of $\mathbb{F}_p$-hypergeometric solutions under ample reduction*
(`main.tex`, `arXiv:2010.11275v1`), under standard Lean axioms:

- `Papers.arxiv_2010_11275.hypergeomSol_isKZSolution`: the $\mathbb{F}_p$-hypergeometric
  vectors $I^{[l]}(z)$ solve the KZ system Eq. (2.1) (Theorem 2.1).
- `Papers.arxiv_2010_11275.hypergeomRank_lt`: the rank bound $r < n$ (Lemma 2.3).
- `Papers.arxiv_2010_11275.ampleReduction_of_prime_eq`: the ample-reduction family
  $p = lq + q - 1$ with $q > n$ and $m_i = 1$ (Section 2.5).
- `Papers.arxiv_2010_11275.ampleReduction_subset_sum_bounds`: the subset exponent inequalities
  $(|I| - 1) p < \sum_{i \in I} M_i < |I| p$ under ample reduction (Lemma 2.5).
- `Papers.arxiv_2010_11275.example_n2_p3_q2`: the example $n = 2, p = 3, q = 2, m = (1, 1)$
  having $r = 0$ and $\mathcal{M} = 0$ alongside a nonzero polynomial KZ solution (Section 2.6).
- `Papers.arxiv_2010_11275.hypergeomSolDeg`,
  `Papers.arxiv_2010_11275.hypergeomSol_isHomogeneous`,
  `Papers.arxiv_2010_11275.hypergeomSol_eq_zero_of_rank_lt`: homogeneity of $I^{[l]}(z)$ of
  degree $\delta_l = \sum_{j=1}^n M_j - l p$ for $1 \le l \le r$ (Eq. (3.1)) and vanishing
  for $l > r$.
- `Papers.arxiv_2010_11275.hypergeomSol_coeff_eq`,
  `Papers.arxiv_2010_11275.hypergeomSol_coeff_ne_zero_iff`,
  `Papers.arxiv_2010_11275.hypergeomSol_coeff_weight_eq`: the explicit coefficient formula
  Eq. (3.3), nonvanishing criterion Eq. (3.2), and orthogonality Eq. (3.4)
  (Lemma 3.1).
-/

@[expose] public section

namespace Papers.arxiv_2010_11275

open MvPolynomial Finset

/-! ### Private Definitional Bridges to `Defs` -/

private theorem masterPoly_eq (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) :
    masterPoly p q m =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (X i)) ^ exponentM p q m i :=
  rfl

private theorem integrandPoly_eq (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) (j : Fin n) :
    integrandPoly p q m j =
      (Polynomial.X - Polynomial.C (X j)) ^ (exponentM p q m j - 1) *
        ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (X i)) ^ exponentM p q m i :=
  rfl

private theorem hypergeomSol_eq (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (l : ℕ) (j : Fin n) :
    hypergeomSol p q m l j = fpIntegral p l (integrandPoly p q m j) :=
  rfl

private theorem hypergeomRank_eq (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) :
    hypergeomRank p q m = (∑ i : Fin n, exponentM p q m i) / p :=
  rfl

private theorem hasAmpleReduction_iff (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) :
    HasAmpleReduction p q m ↔ hypergeomRank p q m = n - 1 :=
  Iff.rfl

private theorem hypergeomModule_eq (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) :
    hypergeomModule p q m =
      Submodule.span (frobeniusSubring p n)
        (Set.range fun l : Fin (hypergeomRank p q m) ↦ hypergeomSol p q m (l.1 + 1)) :=
  rfl

/-! ### Univariate Polynomial Differentiation and $\mathbb{F}_p$-Hypergeometric KZ Solutions -/

private theorem poly_coeff_sum {ι : Type*} (s : Finset ι) {R : Type*} [Semiring R]
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem fpIntegral_sum {ι : Type*} (s : Finset ι) (p l : ℕ) {R : Type*} [Semiring R]
    (f : ι → Polynomial R) :
    fpIntegral p l (∑ i ∈ s, f i) = ∑ i ∈ s, fpIntegral p l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, fpIntegral_add, ih, Finset.sum_insert ha]

/-- Termwise partial differentiation $\partial / \partial z_i$ on univariate polynomials
$P(x, z) \in (\mathbb{F}_p[z_1, \dots, z_n])[x]$. -/
private noncomputable def polyPderiv {p n : ℕ} (i : Fin n)
    (P : Polynomial (MvPolynomial (Fin n) (ZMod p))) :
    Polynomial (MvPolynomial (Fin n) (ZMod p)) :=
  P.sum fun k c ↦ Polynomial.monomial k (pderiv i c)

private theorem polyPderiv_coeff {p n : ℕ} (i : Fin n)
    (P : Polynomial (MvPolynomial (Fin n) (ZMod p))) (k : ℕ) :
    (polyPderiv i P).coeff k = pderiv i (P.coeff k) := by
  dsimp only [polyPderiv]
  rw [Polynomial.coeff_sum]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Polynomial.sum_def, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]

private theorem pderiv_fpIntegral {p n : ℕ} (i : Fin n) {l : ℕ} (hl : 1 ≤ l)
    (P : Polynomial (MvPolynomial (Fin n) (ZMod p))) :
    pderiv i (fpIntegral p l P) = fpIntegral p l (polyPderiv i P) := by
  rw [fpIntegral_of_one_le hl, fpIntegral_of_one_le hl, polyPderiv_coeff]

private theorem polyPderiv_add {p n : ℕ} (i : Fin n)
    (P Q : Polynomial (MvPolynomial (Fin n) (ZMod p))) :
    polyPderiv i (P + Q) = polyPderiv i P + polyPderiv i Q := by
  ext k
  simp [polyPderiv_coeff]

private theorem polyPderiv_sub {p n : ℕ} (i : Fin n)
    (P Q : Polynomial (MvPolynomial (Fin n) (ZMod p))) :
    polyPderiv i (P - Q) = polyPderiv i P - polyPderiv i Q := by
  ext k
  simp [polyPderiv_coeff]

private theorem polyPderiv_neg {p n : ℕ} (i : Fin n)
    (P : Polynomial (MvPolynomial (Fin n) (ZMod p))) :
    polyPderiv i (-P) = -polyPderiv i P := by
  ext k
  simp [polyPderiv_coeff]

private theorem polyPderiv_C {p n : ℕ} (i : Fin n) (f : MvPolynomial (Fin n) (ZMod p)) :
    polyPderiv i (Polynomial.C f) = Polynomial.C (pderiv i f) := by
  ext k
  cases k <;> simp [polyPderiv_coeff]

private theorem polyPderiv_X {p n : ℕ} (i : Fin n) :
    polyPderiv (p := p) i Polynomial.X = 0 := by
  ext k
  rcases k with _ | _ | k
  · simp [polyPderiv_coeff]
  · simp [polyPderiv_coeff]
  · rw [polyPderiv_coeff, Polynomial.coeff_X_of_ne_one (by omega), map_zero,
      Polynomial.coeff_zero]

private theorem polyPderiv_X_sub_C_X {p n : ℕ} (i k : Fin n) :
    polyPderiv (p := p) i (Polynomial.X - Polynomial.C (X k)) =
      if k = i then -1 else 0 := by
  rw [polyPderiv_sub, polyPderiv_X, polyPderiv_C, pderiv_X]
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki]

private theorem polyPderiv_mul {p n : ℕ} (i : Fin n)
    (P Q : Polynomial (MvPolynomial (Fin n) (ZMod p))) :
    polyPderiv i (P * Q) = polyPderiv i P * Q + P * polyPderiv i Q := by
  ext k
  simp only [polyPderiv_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum,
    pderiv_mul, Finset.sum_add_distrib]

private theorem polyPderiv_pow {p n : ℕ} (i : Fin n)
    (P : Polynomial (MvPolynomial (Fin n) (ZMod p))) (k : ℕ) :
    polyPderiv i (P ^ k) =
      (k : MvPolynomial (Fin n) (ZMod p)) • (P ^ (k - 1) * polyPderiv i P) := by
  induction k with
  | zero =>
    have h1 : (1 : Polynomial (MvPolynomial (Fin n) (ZMod p))) = Polynomial.C 1 := by simp
    rw [pow_zero, h1, polyPderiv_C]
    simp
  | succ k ih =>
    rw [pow_succ, polyPderiv_mul, ih]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, Algebra.smul_def, Polynomial.algebraMap_eq,
        Polynomial.C_eq_natCast]
      conv_rhs => rw [pow_succ]
      push_cast
      ring

private theorem derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {R : Type*} [CommSemiring R] (f : ι → Polynomial R) :
    (∏ a ∈ s, f a).derivative =
      ∑ a ∈ s, Polynomial.derivative (f a) * ∏ b ∈ s.erase a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Polynomial.derivative_mul, ih, Finset.mul_sum,
      Finset.sum_insert hxs, Finset.erase_insert hxs]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    have hax : a ≠ x := fun h ↦ hxs (h ▸ ha)
    rw [Finset.erase_insert_of_ne (Ne.symm hax), Finset.prod_insert (by simp [hxs])]
    ring

private theorem masterPoly_derivative {p n : ℕ} (q : ℕ) [Fact p.Prime] (m : Fin n → ℕ) :
    (masterPoly p q m).derivative =
      ∑ a : Fin n,
        Polynomial.C ((exponentM p q m a : ℕ) : MvPolynomial (Fin n) (ZMod p)) *
          integrandPoly p q m a := by
  rw [masterPoly_eq, derivative_finset_prod]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one, integrandPoly_eq,
    ← mul_assoc]

private theorem q_mul_exponentM_cast {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) (m : Fin n → ℕ) (j : Fin n) :
    (q : MvPolynomial (Fin n) (ZMod p)) *
        ((exponentM p q m j : ℕ) : MvPolynomial (Fin n) (ZMod p)) =
      -C (m j : ZMod p) := by
  have hmul := exponentM_mul_q_add_m hq hqp m j
  push_cast at hmul
  have hC := congr_arg (C : ZMod p → MvPolynomial (Fin n) (ZMod p)) hmul
  simp only [map_add, map_mul, map_natCast, map_zero] at hC
  exact eq_neg_of_add_eq_zero_left (by simpa [mul_comm] using hC)

private theorem hypergeomSol_isKZWeightEq {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) (m : Fin n → ℕ) (l : ℕ) :
    IsKZWeightEq p m (hypergeomSol p q m l) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hderiv := congr_arg (fun P ↦ (q : MvPolynomial (Fin n) (ZMod p)) * fpIntegral p l P)
    (masterPoly_derivative q m)
  rw [fpIntegral_derivative hp l (masterPoly p q m), mul_zero, fpIntegral_sum,
    Finset.mul_sum] at hderiv
  have hterm : ∀ a : Fin n,
      (q : MvPolynomial (Fin n) (ZMod p)) *
          fpIntegral p l
            (Polynomial.C ((exponentM p q m a : ℕ) : MvPolynomial (Fin n) (ZMod p)) *
              integrandPoly p q m a) =
        -(C (m a : ZMod p) * hypergeomSol p q m l a) := by
    intro a
    rw [fpIntegral_C_mul, hypergeomSol_eq]
    calc
      (q : MvPolynomial (Fin n) (ZMod p)) *
          (((exponentM p q m a : ℕ) : MvPolynomial (Fin n) (ZMod p)) *
            fpIntegral p l (integrandPoly p q m a))
        = ((q : MvPolynomial (Fin n) (ZMod p)) *
            ((exponentM p q m a : ℕ) : MvPolynomial (Fin n) (ZMod p))) *
            fpIntegral p l (integrandPoly p q m a) := by ring
      _ = -(C (m a : ZMod p) * fpIntegral p l (integrandPoly p q m a)) := by
        rw [q_mul_exponentM_cast hq hqp m a]; ring
  simp_rw [hterm] at hderiv
  rw [Finset.sum_neg_distrib] at hderiv
  exact neg_eq_zero.mp hderiv.symm

/-- The auxiliary polynomial $\Phi_p(x, z) / ((x - z_i)(x - z_j))$ for $i \ne j$. -/
private noncomputable def doubleIntegrandPoly (p q : ℕ) [Fact p.Prime] {n : ℕ}
    (m : Fin n → ℕ) (i j : Fin n) :
    Polynomial (MvPolynomial (Fin n) (ZMod p)) :=
  (Polynomial.X - Polynomial.C (X i)) ^ (exponentM p q m i - 1) *
    (Polynomial.X - Polynomial.C (X j)) ^ (exponentM p q m j - 1) *
    ∏ k ∈ (Finset.univ.erase i).erase j,
      (Polynomial.X - Polynomial.C (X k)) ^ exponentM p q m k

private theorem X_sub_C_mul_doubleIntegrandPoly_right {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q) {i j : Fin n} (hij : i ≠ j) :
    (Polynomial.X - Polynomial.C (X j)) * doubleIntegrandPoly p q m i j =
      integrandPoly p q m i := by
  have hjpos : 1 ≤ exponentM p q m j := exponentM_pos hq hqp (hm₀ j) (hmq j)
  dsimp only [doubleIntegrandPoly]
  rw [integrandPoly_eq]
  have hpow :
      (Polynomial.X - Polynomial.C (X j : MvPolynomial (Fin n) (ZMod p))) *
          (Polynomial.X - Polynomial.C (X j)) ^ (exponentM p q m j - 1) =
        (Polynomial.X - Polynomial.C (X j)) ^ exponentM p q m j := by
    rw [← pow_succ', Nat.sub_add_cancel hjpos]
  calc
    (Polynomial.X - Polynomial.C (X j)) *
        ((Polynomial.X - Polynomial.C (X i)) ^ (exponentM p q m i - 1) *
          (Polynomial.X - Polynomial.C (X j)) ^ (exponentM p q m j - 1) *
          ∏ k ∈ (Finset.univ.erase i).erase j,
            (Polynomial.X - Polynomial.C (X k)) ^ exponentM p q m k)
      = (Polynomial.X - Polynomial.C (X i)) ^ (exponentM p q m i - 1) *
          (((Polynomial.X - Polynomial.C (X j)) *
            (Polynomial.X - Polynomial.C (X j)) ^ (exponentM p q m j - 1)) *
          ∏ k ∈ (Finset.univ.erase i).erase j,
            (Polynomial.X - Polynomial.C (X k)) ^ exponentM p q m k) := by ring
    _ = (Polynomial.X - Polynomial.C (X i)) ^ (exponentM p q m i - 1) *
          ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (X k)) ^ exponentM p q m k := by
      rw [hpow, Finset.mul_prod_erase (Finset.univ.erase i)
        (fun k ↦ (Polynomial.X - Polynomial.C (X k)) ^ exponentM p q m k)
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]

private theorem X_sub_C_mul_doubleIntegrandPoly_left {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q) {i j : Fin n} (hij : i ≠ j) :
    (Polynomial.X - Polynomial.C (X i)) * doubleIntegrandPoly p q m i j =
      integrandPoly p q m j := by
  have hipos : 1 ≤ exponentM p q m i := exponentM_pos hq hqp (hm₀ i) (hmq i)
  dsimp only [doubleIntegrandPoly]
  rw [integrandPoly_eq]
  have hpow :
      (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin n) (ZMod p))) *
          (Polynomial.X - Polynomial.C (X i)) ^ (exponentM p q m i - 1) =
        (Polynomial.X - Polynomial.C (X i)) ^ exponentM p q m i := by
    rw [← pow_succ', Nat.sub_add_cancel hipos]
  have herase : (Finset.univ.erase i).erase j = (Finset.univ.erase j).erase i :=
    Finset.erase_right_comm
  calc
    (Polynomial.X - Polynomial.C (X i)) *
        ((Polynomial.X - Polynomial.C (X i)) ^ (exponentM p q m i - 1) *
          (Polynomial.X - Polynomial.C (X j)) ^ (exponentM p q m j - 1) *
          ∏ k ∈ (Finset.univ.erase i).erase j,
            (Polynomial.X - Polynomial.C (X k)) ^ exponentM p q m k)
      = (Polynomial.X - Polynomial.C (X j)) ^ (exponentM p q m j - 1) *
          (((Polynomial.X - Polynomial.C (X i)) *
            (Polynomial.X - Polynomial.C (X i)) ^ (exponentM p q m i - 1)) *
          ∏ k ∈ (Finset.univ.erase j).erase i,
            (Polynomial.X - Polynomial.C (X k)) ^ exponentM p q m k) := by
      rw [herase]; ring
    _ = (Polynomial.X - Polynomial.C (X j)) ^ (exponentM p q m j - 1) *
          ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (X k)) ^ exponentM p q m k := by
      rw [hpow, Finset.mul_prod_erase (Finset.univ.erase j)
        (fun k ↦ (Polynomial.X - Polynomial.C (X k)) ^ exponentM p q m k)
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]

private theorem C_sub_mul_doubleIntegrandPoly {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q) {i j : Fin n} (hij : i ≠ j) :
    Polynomial.C (X i - X j) * doubleIntegrandPoly p q m i j =
      integrandPoly p q m i - integrandPoly p q m j := by
  have hlin : Polynomial.C (X i - X j : MvPolynomial (Fin n) (ZMod p)) =
      (Polynomial.X - Polynomial.C (X j)) - (Polynomial.X - Polynomial.C (X i)) := by
    rw [map_sub]
    ring
  rw [hlin, sub_mul, X_sub_C_mul_doubleIntegrandPoly_right hq hqp hm₀ hmq hij,
    X_sub_C_mul_doubleIntegrandPoly_left hq hqp hm₀ hmq hij]

private theorem polyPderiv_prod_of_not_mem {p n : ℕ} (i : Fin n)
    (s : Finset (Fin n)) (his : i ∉ s) (e : Fin n → ℕ) :
    polyPderiv (p := p) i
      (∏ k ∈ s, (Polynomial.X - Polynomial.C (X k)) ^ e k) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : Polynomial (MvPolynomial (Fin n) (ZMod p))) = Polynomial.C 1 := by simp
    rw [Finset.prod_empty, h1, polyPderiv_C]
    simp
  | @insert a s has ih =>
    rw [Finset.mem_insert, not_or] at his
    rw [Finset.prod_insert has, polyPderiv_mul, ih his.2, mul_zero, add_zero,
      polyPderiv_pow, polyPderiv_X_sub_C_X, ite_eq_right_iff.mpr fun h ↦ absurd h.symm his.1]
    simp

private theorem polyPderiv_integrandPoly_of_ne {p n : ℕ} (q : ℕ) [Fact p.Prime]
    (m : Fin n → ℕ) {i a : Fin n} (hai : a ≠ i) :
    polyPderiv i (integrandPoly p q m a) =
      -(Polynomial.C ((exponentM p q m i : ℕ) : MvPolynomial (Fin n) (ZMod p)) *
        doubleIntegrandPoly p q m i a) := by
  have hi_mem : i ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hai, Finset.mem_univ i⟩
  rw [integrandPoly_eq, ← Finset.mul_prod_erase (Finset.univ.erase a) _ hi_mem,
    polyPderiv_mul, polyPderiv_pow, polyPderiv_X_sub_C_X,
    ite_eq_right_iff.mpr fun h ↦ absurd h hai, mul_zero, smul_zero,
    zero_mul, zero_add, polyPderiv_mul, polyPderiv_pow, polyPderiv_X_sub_C_X,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    polyPderiv_prod_of_not_mem i ((Finset.univ.erase a).erase i) (by simp), mul_zero, add_zero,
    doubleIntegrandPoly, Finset.erase_right_comm, Algebra.smul_def, Polynomial.algebraMap_eq]
  ring

private theorem polyPderiv_integrandPoly_self_add_derivative {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q) (i : Fin n) :
    polyPderiv i (integrandPoly p q m i) + (integrandPoly p q m i).derivative =
      ∑ j ∈ Finset.univ.erase i,
        Polynomial.C ((exponentM p q m j : ℕ) : MvPolynomial (Fin n) (ZMod p)) *
          doubleIntegrandPoly p q m i j := by
  have hprod := X_sub_C_mul_integrandPoly hq hqp hm₀ hmq i
  have hpd := congr_arg (polyPderiv i) hprod
  rw [polyPderiv_mul, polyPderiv_X_sub_C_X,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, neg_one_mul] at hpd
  have hd := congr_arg Polynomial.derivative hprod
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hd
  have hsum_eq :
      (Polynomial.X - Polynomial.C (X i)) *
          (polyPderiv i (integrandPoly p q m i) + (integrandPoly p q m i).derivative) =
        polyPderiv i (masterPoly p q m) + (masterPoly p q m).derivative := by
    calc
      (Polynomial.X - Polynomial.C (X i)) *
          (polyPderiv i (integrandPoly p q m i) + (integrandPoly p q m i).derivative)
        = (-integrandPoly p q m i +
            (Polynomial.X - Polynomial.C (X i)) * polyPderiv i (integrandPoly p q m i)) +
          (integrandPoly p q m i +
            (Polynomial.X - Polynomial.C (X i)) * (integrandPoly p q m i).derivative) := by ring
      _ = polyPderiv i (masterPoly p q m) + (masterPoly p q m).derivative := by
        rw [← hpd, ← hd]
  have hmpd : polyPderiv i (masterPoly p q m) =
      -(Polynomial.C ((exponentM p q m i : ℕ) : MvPolynomial (Fin n) (ZMod p)) *
        integrandPoly p q m i) := by
    rw [masterPoly_eq,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      polyPderiv_mul, polyPderiv_pow, polyPderiv_X_sub_C_X,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      polyPderiv_prod_of_not_mem i (Finset.univ.erase i) (by simp),
      mul_zero, add_zero, integrandPoly_eq, Algebra.smul_def, Polynomial.algebraMap_eq]
    ring
  rw [hmpd, masterPoly_derivative q m,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    neg_add_cancel_left] at hsum_eq
  apply mul_left_cancel₀ (Polynomial.monic_X_sub_C (X i)).ne_zero
  rw [hsum_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
  rw [← X_sub_C_mul_doubleIntegrandPoly_left hq hqp hm₀ hmq hij]
  ring

private theorem hypergeomSol_isPolyKZDiffEq {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q) {l : ℕ} (hl : 1 ≤ l) :
    IsPolyKZDiffEq p q m (hypergeomSol p q m l) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  intro i a
  rw [hypergeomSol_eq, pderiv_fpIntegral i hl, Algebra.smul_def]
  have hqmap : algebraMap (ZMod p) (MvPolynomial (Fin n) (ZMod p)) (q : ZMod p) =
      (q : MvPolynomial (Fin n) (ZMod p)) := by simp
  rw [hqmap]
  by_cases hai : a = i
  · subst a
    have hpoly := polyPderiv_integrandPoly_self_add_derivative hq hqp hm₀ hmq i
    have hmul := congr_arg
      (fun Q ↦ Polynomial.C ((q : MvPolynomial (Fin n) (ZMod p)) *
        ∏ k ∈ Finset.univ.erase i, (X i - X k)) * Q) hpoly
    rw [mul_add, Finset.mul_sum] at hmul
    have hint := congr_arg (fpIntegral p l) hmul
    rw [fpIntegral_add, fpIntegral_C_mul, fpIntegral_C_mul,
      fpIntegral_derivative hp l (integrandPoly p q m i), mul_zero, add_zero,
      fpIntegral_sum] at hint
    rw [← mul_assoc, hint]
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ X i - X k) hj]
    have hterm :
        Polynomial.C ((q : MvPolynomial (Fin n) (ZMod p)) *
            ((X i - X j) * ∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k))) *
          (Polynomial.C ((exponentM p q m j : ℕ) : MvPolynomial (Fin n) (ZMod p)) *
            doubleIntegrandPoly p q m i j) =
          Polynomial.C ((∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k)) *
            (-C (m j : ZMod p))) *
            (integrandPoly p q m i - integrandPoly p q m j) := by
      rw [← q_mul_exponentM_cast hq hqp m j,
        ← C_sub_mul_doubleIntegrandPoly hq hqp hm₀ hmq hij]
      simp only [map_mul]
      ring
    rw [hterm, fpIntegral_C_mul, fpIntegral_sub, mul_assoc]
    refine congr_arg ((∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k)) * ·) ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest :
        ∑ b ∈ (Finset.univ.erase i).erase j,
          C (omegaMat p m i j i b) * hypergeomSol p q m l b = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      rw [Finset.mem_erase, Finset.mem_erase] at hb
      rw [omegaMat_apply_of_col_ne m ⟨hb.2.1, hb.1⟩, map_zero, zero_mul]
    rw [hrest, add_zero, omegaMat_apply_left_left hij, omegaMat_apply_left_right hij,
      hypergeomSol_eq, hypergeomSol_eq, map_neg]
    ring
  · have hpoly := polyPderiv_integrandPoly_of_ne (p := p) q m hai
    have hmul := congr_arg
      (fun Q ↦ Polynomial.C ((q : MvPolynomial (Fin n) (ZMod p)) *
        ∏ k ∈ Finset.univ.erase i, (X i - X k)) * Q) hpoly
    have hint := congr_arg (fpIntegral p l) hmul
    rw [fpIntegral_C_mul] at hint
    rw [← mul_assoc, hint]
    have ha_mem : a ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ X i - X k) ha_mem]
    have hia : i ≠ a := Ne.symm hai
    have hterm :
        Polynomial.C ((q : MvPolynomial (Fin n) (ZMod p)) *
            ((X i - X a) * ∏ k ∈ (Finset.univ.erase i).erase a, (X i - X k))) *
          -(Polynomial.C ((exponentM p q m i : ℕ) : MvPolynomial (Fin n) (ZMod p)) *
            doubleIntegrandPoly p q m i a) =
          Polynomial.C ((∏ k ∈ (Finset.univ.erase i).erase a, (X i - X k)) *
            C (m i : ZMod p)) *
            (integrandPoly p q m i - integrandPoly p q m a) := by
      have hqM := q_mul_exponentM_cast hq hqp m i
      have hneg :
          -((q : MvPolynomial (Fin n) (ZMod p)) *
            ((exponentM p q m i : ℕ) : MvPolynomial (Fin n) (ZMod p))) =
            C (m i : ZMod p) := by
        rw [hqM, neg_neg]
      rw [← hneg, ← C_sub_mul_doubleIntegrandPoly hq hqp hm₀ hmq hia]
      simp only [map_mul, map_neg]
      ring
    rw [hterm, fpIntegral_C_mul, fpIntegral_sub,
      ← Finset.add_sum_erase (Finset.univ.erase i) _ ha_mem]
    have hrest :
        ∑ j ∈ (Finset.univ.erase i).erase a,
          (∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k)) *
            ∑ b : Fin n, C (omegaMat p m i j a b) * hypergeomSol p q m l b = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      have hsum0 : ∑ b : Fin n, C (omegaMat p m i j a b) * hypergeomSol p q m l b = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        rw [omegaMat_apply_of_ne m ⟨hai, Ne.symm hj.1⟩, map_zero, zero_mul]
      rw [hsum0, mul_zero]
    rw [hrest, add_zero, mul_assoc]
    refine congr_arg ((∏ k ∈ (Finset.univ.erase i).erase a, (X i - X k)) * ·) ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩)]
    have hrestb :
        ∑ b ∈ (Finset.univ.erase i).erase a,
          C (omegaMat p m i a a b) * hypergeomSol p q m l b = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      rw [Finset.mem_erase, Finset.mem_erase] at hb
      rw [omegaMat_apply_of_col_ne m ⟨hb.2.1, hb.1⟩, map_zero, zero_mul]
    rw [hrestb, add_zero, omegaMat_apply_right_left hia, omegaMat_apply_right_right hia,
      hypergeomSol_eq, hypergeomSol_eq, map_neg]
    ring

/-- For every positive integer $l \ge 1$, the $\mathbb{F}_p$-hypergeometric vector
$I^{[l]}(z)$ is a polynomial solution of the KZ system. -/
theorem hypergeomSol_isKZSolution {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q)
    {l : ℕ} (hl : 1 ≤ l) :
    IsKZSolution p q m (hypergeomSol p q m l) :=
  ⟨hypergeomSol_isPolyKZDiffEq hq hqp hm₀ hmq hl,
    hypergeomSol_isKZWeightEq hq hqp m l⟩

/-! ### Rank Bound, Ample Reduction, and Example -/

/-- For $n > 0$, the hypergeometric rank $r = \lfloor \sum_{i=1}^n M_i / p \rfloor$
satisfies $r < n$. -/
theorem hypergeomRank_lt {p q n : ℕ} [Fact p.Prime] (hn : 0 < n) (m : Fin n → ℕ) :
    hypergeomRank p q m < n := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hsum : ∑ i : Fin n, exponentM p q m i < p * n := by
    calc
      ∑ i : Fin n, exponentM p q m i < ∑ _i : Fin n, p :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ exponentM_lt m i
      _ = p * n := by simp [mul_comm]
  rw [hypergeomRank_eq]
  exact Nat.div_lt_of_lt_mul hsum

/-- If $q > n$, $p = lq + q - 1$ for some $l > 0$, and $m_i = 1$ for all $i$, then
$M_i = p - l - 1$ and the KZ system has ample reduction. -/
theorem ampleReduction_of_prime_eq {p q n l : ℕ} [Fact p.Prime]
    (hq : 1 < q) (hnq : n < q) (hl : 0 < l) (hp : p = l * q + q - 1)
    {m : Fin n → ℕ} (hm : ∀ i, m i = 1) :
    (∀ i : Fin n, exponentM p q m i = p - l - 1) ∧ HasAmpleReduction p q m := by
  have hq_pos : 0 < q := by omega
  have hp_add : p + 1 = l * q + q := by
    have : 2 ≤ l * q + q := by nlinarith
    omega
  have hqp : q < p := by nlinarith
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq_pos hqp
  have hp_l : l ≤ p := by nlinarith
  have hp_sub1 : 1 ≤ p - l := by
    have : l + 2 ≤ p := by nlinarith
    omega
  have hp_z : (p : ℤ) + 1 = (l : ℤ) * q + q := by exact_mod_cast hp_add
  have hM : ∀ i : Fin n, exponentM p q m i = p - l - 1 := by
    intro i
    symm
    refine exponentM_unique m i (by omega) ?_
    have hm1 : (m i : ZMod p) = 1 := by simp [hm i]
    rw [hm1]
    have hmul_nat : (p - l - 1) * q + 1 = (q - 1) * p := by
      zify [show 1 ≤ q by omega, hp_l, hp_sub1]
      nlinarith
    have hmul_zmod : (((p - l - 1) * q + 1 : ℕ) : ZMod p) = 0 := by
      rw [hmul_nat, Nat.cast_mul, CharP.cast_eq_zero (ZMod p) p, mul_zero]
    push_cast at hmul_zmod
    field_simp [hq0]
    linear_combination hmul_zmod
  refine ⟨hM, ?_⟩
  rw [hasAmpleReduction_iff, hypergeomRank_eq]
  simp_rw [hM]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp only [Nat.succ_sub_one]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · have h1 : (k + 1) * (l + 1) ≤ (q - 1) * (l + 1) := Nat.mul_le_mul_right _ (by omega)
      zify [show 1 ≤ q by omega, hp_l, hp_sub1] at h1 ⊢
      nlinarith
    · exact Nat.mul_lt_mul_of_pos_left (by omega : p - l - 1 < p) (Nat.succ_pos k)

/-- Under ample reduction, for every subset $I \subset \{1, \dots, n\}$ with
$1 \le |I| \le n - 1$, we have $(|I| - 1) p < \sum_{i \in I} M_i < |I| p$. -/
theorem ampleReduction_subset_sum_bounds {p q n : ℕ} [Fact p.Prime] {m : Fin n → ℕ}
    (hamp : HasAmpleReduction p q m) {I : Finset (Fin n)}
    (hI₁ : 1 ≤ I.card) (hI₂ : I.card ≤ n - 1) :
    (I.card - 1) * p < ∑ i ∈ I, exponentM p q m i ∧
      ∑ i ∈ I, exponentM p q m i < I.card * p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hIne : I.Nonempty := Finset.card_pos.mp hI₁
  have hupper : ∑ i ∈ I, exponentM p q m i < I.card * p := by
    calc
      ∑ i ∈ I, exponentM p q m i < ∑ _i ∈ I, p :=
        Finset.sum_lt_sum_of_nonempty hIne fun i _ ↦ exponentM_lt m i
      _ = I.card * p := by simp
  refine ⟨?_, hupper⟩
  have hn : 2 ≤ n := by omega
  rw [hasAmpleReduction_iff, hypergeomRank_eq] at hamp
  have htot : (n - 1) * p ≤ ∑ i : Fin n, exponentM p q m i := by
    rw [← hamp]
    exact Nat.div_mul_le_self _ _
  have hcomp_card : (Finset.univ \ I).card = n - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hcomp_ne : (Finset.univ \ I).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hcomp_lt : ∑ i ∈ Finset.univ \ I, exponentM p q m i < (n - I.card) * p := by
    calc
      ∑ i ∈ Finset.univ \ I, exponentM p q m i < ∑ _i ∈ Finset.univ \ I, p :=
        Finset.sum_lt_sum_of_nonempty hcomp_ne fun i _ ↦ exponentM_lt m i
      _ = (n - I.card) * p := by simp [hcomp_card]
  have hsplit :
      (∑ i ∈ I, exponentM p q m i) + ∑ i ∈ Finset.univ \ I, exponentM p q m i =
        ∑ i : Fin n, exponentM p q m i := by
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ I)
  have hpart : (I.card - 1) * p + (n - I.card) * p = (n - 1) * p := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

/-- For $n = 2$, $p = 3$, $q = 2$, and $m = (1, 1)$, the hypergeometric rank is $r = 0$ and
the module $\mathcal{M}$ is trivial, whereas $I(z) = ((z_1 - z_2)^2, -(z_1 - z_2)^2)$ is a
nonzero polynomial solution of the KZ system. -/
theorem example_n2_p3_q2 :
    let _inst : Fact (Nat.Prime 3) := ⟨by decide⟩
    let m : Fin 2 → ℕ := ![1, 1]
    let sol : Fin 2 → MvPolynomial (Fin 2) (ZMod 3) :=
      ![(X 0 - X 1) ^ 2, -(X 0 - X 1) ^ 2]
    hypergeomRank 3 2 m = 0 ∧
      hypergeomModule 3 2 m = ⊥ ∧
      IsKZSolution 3 2 m sol ∧
      sol ≠ 0 := by
  let _inst : Fact (Nat.Prime 3) := ⟨by decide⟩
  let m : Fin 2 → ℕ := ![1, 1]
  let sol : Fin 2 → MvPolynomial (Fin 2) (ZMod 3) :=
    ![(X 0 - X 1) ^ 2, -(X 0 - X 1) ^ 2]
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hM0 : exponentM 3 2 m 0 = 1 := by
    symm
    refine exponentM_unique m 0 (by decide) ?_
    change (1 : ZMod 3) = -((1 : ZMod 3) / (2 : ZMod 3))
    field_simp [h2]
    decide
  have hM1 : exponentM 3 2 m 1 = 1 := by
    symm
    refine exponentM_unique m 1 (by decide) ?_
    change (1 : ZMod 3) = -((1 : ZMod 3) / (2 : ZMod 3))
    field_simp [h2]
    decide
  have hrank : hypergeomRank 3 2 m = 0 := by
    rw [hypergeomRank_eq, Fin.sum_univ_two, hM0, hM1]
    decide
  refine ⟨hrank, ?_, ?_, ?_⟩
  · rw [hypergeomModule_eq, hrank]
    have hemp : Set.range (fun l : Fin 0 ↦ hypergeomSol 3 2 m (l.1 + 1)) = ∅ :=
      Set.range_eq_empty _
    rw [hemp, Submodule.span_empty]
  · constructor
    · intro i a
      have hemp01 : ((Finset.univ.erase (0 : Fin 2)).erase 1) = ∅ := by decide
      have hemp10 : ((Finset.univ.erase (1 : Fin 2)).erase 0) = ∅ := by decide
      have hpd0 : pderiv (0 : Fin 2) ((X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2) =
          2 * (X 0 - X 1) := by
        rw [pderiv_pow, map_sub, pderiv_X, pderiv_X]
        simp
      have hpd1 : pderiv (1 : Fin 2) ((X 0 - X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2) =
          -(2 * (X 0 - X 1)) := by
        rw [pderiv_pow, map_sub, pderiv_X, pderiv_X]
        simp
      have h22 : (2 : MvPolynomial (Fin 2) (ZMod 3)) * 2 = 1 := by
        have hc : (2 * 2 : ZMod 3) = 1 := by decide
        calc
          (2 : MvPolynomial (Fin 2) (ZMod 3)) * 2 = C (2 * 2 : ZMod 3) := by
            rw [map_mul, map_ofNat]
          _ = 1 := by rw [hc, map_one]
      have h11 : (-1 : MvPolynomial (Fin 2) (ZMod 3)) + -1 = 1 := by
        have hc : (-1 - 1 : ZMod 3) = 1 := by decide
        calc
          (-1 : MvPolynomial (Fin 2) (ZMod 3)) + -1 = C (-1 - 1 : ZMod 3) := by
            rw [map_sub, map_neg, map_one, sub_eq_add_neg]
          _ = 1 := by rw [hc, map_one]
      have hom00 : omegaMat 3 ![1, 1] 0 1 0 0 = -1 := by decide
      have hom01 : omegaMat 3 ![1, 1] 0 1 0 1 = 1 := by decide
      have hom10 : omegaMat 3 ![1, 1] 0 1 1 0 = 1 := by decide
      have hom11 : omegaMat 3 ![1, 1] 0 1 1 1 = -1 := by decide
      have hom00' : omegaMat 3 ![1, 1] 1 0 0 0 = -1 := by decide
      have hom01' : omegaMat 3 ![1, 1] 1 0 0 1 = 1 := by decide
      have hom10' : omegaMat 3 ![1, 1] 1 0 1 0 = 1 := by decide
      have hom11' : omegaMat 3 ![1, 1] 1 0 1 1 = -1 := by decide
      fin_cases i <;> fin_cases a
      · dsimp only [sol, m]
        simp only [Fin.zero_eta]
        rw [Finset.prod_eq_single 1 (fun k _ hk1 ↦ by fin_cases k <;> simp_all)
            (fun h ↦ absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩) h),
          Finset.sum_eq_single 1 (fun k _ hk1 ↦ by fin_cases k <;> simp_all)
            (fun h ↦ absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩) h),
          hemp01, Finset.prod_empty, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hom00, hom01,
          hpd0, Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.cast_ofNat, map_ofNat,
          map_neg, map_one, one_mul]
        calc
          2 * ((X 0 - X 1) * (2 * (X 0 - X 1)))
            = (2 * 2) * (X 0 - X 1) ^ 2 := by ring
          _ = ((-1 : MvPolynomial (Fin 2) (ZMod 3)) + -1) * (X 0 - X 1) ^ 2 := by rw [h22, h11]
          _ = -1 * (X 0 - X 1) ^ 2 + -(X 0 - X 1) ^ 2 := by ring
      · dsimp only [sol, m]
        simp only [Fin.zero_eta, Fin.mk_one]
        rw [Finset.prod_eq_single 1 (fun k _ hk1 ↦ by fin_cases k <;> simp_all)
            (fun h ↦ absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩) h),
          Finset.sum_eq_single 1 (fun k _ hk1 ↦ by fin_cases k <;> simp_all)
            (fun h ↦ absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩) h),
          hemp01, Finset.prod_empty, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hom10, hom11,
          map_neg, hpd0, Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.cast_ofNat,
          map_ofNat, map_one, one_mul]
        calc
          2 * ((X 0 - X 1) * -(2 * (X 0 - X 1)))
            = -((2 * 2) * (X 0 - X 1) ^ 2) := by ring
          _ = -(((-1 : MvPolynomial (Fin 2) (ZMod 3)) + -1) * (X 0 - X 1) ^ 2) := by rw [h22, h11]
          _ = (X 0 - X 1) ^ 2 + -1 * -(X 0 - X 1) ^ 2 := by ring
      · dsimp only [sol, m]
        simp only [Fin.zero_eta, Fin.mk_one]
        rw [Finset.prod_eq_single 0 (fun k _ hk0 ↦ by fin_cases k <;> simp_all)
            (fun h ↦ absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩) h),
          Finset.sum_eq_single 0 (fun k _ hk0 ↦ by fin_cases k <;> simp_all)
            (fun h ↦ absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩) h),
          hemp10, Finset.prod_empty, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hom00', hom01',
          hpd1, Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.cast_ofNat, map_ofNat,
          map_neg, map_one, one_mul]
        calc
          2 * ((X 1 - X 0) * -(2 * (X 0 - X 1)))
            = (2 * 2) * (X 0 - X 1) ^ 2 := by ring
          _ = ((-1 : MvPolynomial (Fin 2) (ZMod 3)) + -1) * (X 0 - X 1) ^ 2 := by rw [h22, h11]
          _ = -1 * (X 0 - X 1) ^ 2 + -(X 0 - X 1) ^ 2 := by ring
      · dsimp only [sol, m]
        simp only [Fin.mk_one]
        rw [Finset.prod_eq_single 0 (fun k _ hk0 ↦ by fin_cases k <;> simp_all)
            (fun h ↦ absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩) h),
          Finset.sum_eq_single 0 (fun k _ hk0 ↦ by fin_cases k <;> simp_all)
            (fun h ↦ absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩) h),
          hemp10, Finset.prod_empty, Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hom10', hom11',
          map_neg, hpd1, Algebra.smul_def, MvPolynomial.algebraMap_eq, Nat.cast_ofNat,
          map_ofNat, map_one, one_mul]
        calc
          2 * ((X 1 - X 0) * - -(2 * (X 0 - X 1)))
            = -((2 * 2) * (X 0 - X 1) ^ 2) := by ring
          _ = -(((-1 : MvPolynomial (Fin 2) (ZMod 3)) + -1) * (X 0 - X 1) ^ 2) := by rw [h22, h11]
          _ = (X 0 - X 1) ^ 2 + -1 * -(X 0 - X 1) ^ 2 := by ring
    · change ∑ a : Fin 2, C (m a : ZMod 3) * sol a = 0
      dsimp only [sol, m]
      simp [Fin.sum_univ_two]
  · intro h0
    have hev := congr_arg (eval (![1, 0] : Fin 2 → ZMod 3)) (congr_fun h0 0)
    simp at hev

/-! ### Homogeneity and Explicit Coefficient Formulas (Section 3.1) -/

/-- The degree $\delta_l := \sum_{j=1}^n M_j - l p$ of the $l$-th $\mathbb{F}_p$-hypergeometric
solution $I^{[l]}(z)$. -/
def hypergeomSolDeg (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) (l : ℕ) : ℕ :=
  (∑ j : Fin n, exponentM p q m j) - l * p

/-- Partial product $\prod_{i \in s} (x - z_i)^{a_i}$ in $(\mathbb{F}_p[z_1, \dots, z_n])[x]$. -/
private noncomputable def linProd (p n : ℕ) (s : Finset (Fin n)) (a : Fin n → ℕ) :
    Polynomial (MvPolynomial (Fin n) (ZMod p)) :=
  ∏ i ∈ s, (Polynomial.X - Polynomial.C (X i)) ^ a i

private theorem coeff_X_sub_C_pow (p n : ℕ) (i : Fin n) (e k : ℕ) :
    ((Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin n) (ZMod p))) ^ e).coeff k =
      if k ≤ e then
        ((Nat.choose e (e - k) : ZMod p) * (-1 : ZMod p) ^ (e - k)) • (X i ^ (e - k))
      else 0 := by
  have hsub :
      (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin n) (ZMod p))) =
        Polynomial.X + Polynomial.C (-X i) := by
    rw [sub_eq_add_neg, ← map_neg]
  rw [hsub, add_pow, poly_coeff_sum]
  have hterm : ∀ r ∈ Finset.range (e + 1),
      (Polynomial.X ^ r * Polynomial.C (-X i : MvPolynomial (Fin n) (ZMod p)) ^ (e - r) *
        (Nat.choose e r : Polynomial (MvPolynomial (Fin n) (ZMod p)))).coeff k =
      if r = k then
        ((Nat.choose e (e - k) : ZMod p) * (-1 : ZMod p) ^ (e - k)) • (X i ^ (e - k))
      else 0 := by
    intro r hr
    have hre : r ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul,
      mul_comm, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    by_cases hrk : r = k
    · subst hrk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Nat.choose_symm hre, neg_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hrk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)) h2
  · exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h2)) h1
  · rfl

private theorem mv_coeff_sum {ι : Type*} (s : Finset ι) {R : Type*} [CommSemiring R] {n : ℕ}
    (f : ι → MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  MvPolynomial.coeff_sum s f d

private theorem coeff_X_pow_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (i : Fin n) (r : ℕ) (f : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) :
    ((X i : MvPolynomial (Fin n) R) ^ r * f).coeff d =
      if r ≤ d i then f.coeff (d - Finsupp.single i r) else 0 := by
  conv_lhs => rw [MvPolynomial.as_sum f, Finset.mul_sum]
  rw [mv_coeff_sum]
  have hterm : ∀ s ∈ f.support,
      ((X i : MvPolynomial (Fin n) R) ^ r * monomial s (f.coeff s)).coeff d =
        if r ≤ d i ∧ s = d - Finsupp.single i r then f.coeff s else 0 := by
    intro s _
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial]
    by_cases hcond : r ≤ d i ∧ s = d - Finsupp.single i r
    · have heq : Finsupp.single i r + s = d := by
        rw [hcond.2]
        exact add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hcond.1)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    · have hne : Finsupp.single i r + s ≠ d := by
        intro heq
        apply hcond
        have hle : r ≤ d i := by
          rw [← heq]
          simp
        refine ⟨hle, ?_⟩
        rw [← heq, add_tsub_cancel_left]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
  rw [Finset.sum_congr rfl hterm]
  by_cases hr : r ≤ d i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
    have hsimp : ∀ s ∈ f.support,
        (if r ≤ d i ∧ s = d - Finsupp.single i r then f.coeff s else 0) =
          if s = d - Finsupp.single i r then f.coeff s else 0 := by
      intro s _
      by_cases hs : s = d - Finsupp.single i r
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr, hs⟩ h, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hs, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
    rw [Finset.sum_congr rfl hsimp, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    apply Finset.sum_eq_zero
    intro s _
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hr

private theorem coeff_coeff_linProd (p n : ℕ) (s : Finset (Fin n)) (a : Fin n → ℕ)
    (k : ℕ) (d : Fin n →₀ ℕ) :
    ((linProd p n s a).coeff k).coeff d =
      if (∀ i ∉ s, d i = 0) ∧ (∑ i ∈ s, (a i - d i) = k) ∧ (∀ i ∈ s, d i ≤ a i) then
        ∏ i ∈ s, (Nat.choose (a i) (d i) : ZMod p) * (-1 : ZMod p) ^ d i
      else 0 := by
  induction s using Finset.induction_on generalizing k d with
  | empty =>
    simp only [linProd, Finset.prod_empty, Finset.notMem_empty, not_false_eq_true,
      forall_true_left, Finset.sum_empty, IsEmpty.forall_iff]
    by_cases hk : k = 0
    · subst hk
      simp only [AddMonoidAlgebra.coeff_one_zero, true_and]
      by_cases hd : ∀ i : Fin n, d i = 0
      · have hd0 : d = 0 := Finsupp.ext hd
        subst hd0; simp
      · have hdne : d ≠ 0 := fun h ↦ hd fun i ↦ by simp [h]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hd, coeff_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hdne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.1.symm hk, Polynomial.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply]
  | @insert i s his ih =>
    have hprod : linProd p n (insert i s) a =
        (Polynomial.X - Polynomial.C (X i)) ^ a i * linProd p n s a := by
      simp only [linProd, Finset.prod_insert his]
    rw [hprod, Polynomial.coeff_mul, mv_coeff_sum]
    have hterm : ∀ x ∈ Finset.antidiagonal k,
        (((Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin n) (ZMod p))) ^ a i).coeff x.1 *
          (linProd p n s a).coeff x.2).coeff d =
        if x.1 = a i - d i ∧ x.2 = ∑ u ∈ s, (a u - d u) ∧
            (∀ u ∉ insert i s, d u = 0) ∧ (∀ u ∈ insert i s, d u ≤ a u) then
          ∏ u ∈ insert i s, (Nat.choose (a u) (d u) : ZMod p) * (-1 : ZMod p) ^ d u
        else 0 := by
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      rw [coeff_X_sub_C_pow]
      by_cases hx1 : x.1 ≤ a i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h, smul_mul_assoc, coeff_smul, coeff_X_pow_mul]
        by_cases hr : a i - x.1 ≤ d i
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, ih]
          by_cases hcond :
              (∀ u ∉ s, (d - Finsupp.single i (a i - x.1)) u = 0) ∧
                (∑ u ∈ s, (a u - (d - Finsupp.single i (a i - x.1)) u) = x.2) ∧
                (∀ u ∈ s, (d - Finsupp.single i (a i - x.1)) u ≤ a u)
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
            have hdi_eq : a i - x.1 = d i := by
              have h0 := hcond.1 i his
              simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at h0
              omega
            have hx1_eq : x.1 = a i - d i := by omega
            have hdi_le : d i ≤ a i := by omega
            have hsum_s : ∑ u ∈ s, (a u - d u) = x.2 := by
              rw [← hcond.2.1]
              apply Finset.sum_congr rfl
              intro u hu
              have hui : u ≠ i := fun h ↦ his (h ▸ hu)
              simp [hui]
            have hfull :
                x.1 = a i - d i ∧ x.2 = ∑ u ∈ s, (a u - d u) ∧
                  (∀ u ∉ insert i s, d u = 0) ∧ (∀ u ∈ insert i s, d u ≤ a u) := by
              refine ⟨hx1_eq, hsum_s.symm, ?_, ?_⟩
              · intro u hu
                rw [Finset.mem_insert, not_or] at hu
                simpa [hu.1] using hcond.1 u hu.2
              · intro u hu
                rcases Finset.mem_insert.mp hu with rfl | hus
                · exact hdi_le
                · have hui : u ≠ i := fun h ↦ his (h ▸ hus)
                  simpa [hui] using hcond.2.2 u hus
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hfull h, Finset.prod_insert his, hdi_eq,
              smul_eq_mul]
            congr 1
            apply Finset.prod_congr rfl
            intro u hu
            have hui : u ≠ i := fun h ↦ his (h ▸ hu)
            simp [hui]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, smul_zero]
            symm
            refine ite_eq_right_iff.mpr fun hfull ↦ False.elim (hcond ⟨?_, ?_, ?_⟩)
            · intro u hu
              by_cases hui : u = i
              · subst hui
                have hdu := hfull.2.2.2 u (Finset.mem_insert_self u s)
                simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same, hfull.1]
                omega
              · simp [hui, hfull.2.2.1 u (by simp [hui, hu])]
            · have hsum_eq :
                  ∑ u ∈ s, (a u - (d - Finsupp.single i (a i - x.1)) u) =
                    ∑ u ∈ s, (a u - d u) := by
                apply Finset.sum_congr rfl
                intro u hu
                have hui : u ≠ i := fun h ↦ his (h ▸ hu)
                simp [hui]
              rw [hsum_eq, ← hfull.2.1]
            · intro u hu
              have hui : u ≠ i := fun h ↦ his (h ▸ hu)
              simp [hui, hfull.2.2.2 u (Finset.mem_insert_of_mem hu)]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, smul_zero]
          symm
          refine ite_eq_right_iff.mpr fun hfull ↦ False.elim (hr ?_)
          have hdi_le := hfull.2.2.2 i (Finset.mem_insert_self i s)
          omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1, zero_mul,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        symm
        refine ite_eq_right_iff.mpr fun hfull ↦ False.elim (hx1 ?_)
        rw [hfull.1]
        exact Nat.sub_le _ _
    rw [Finset.sum_congr rfl hterm]
    by_cases hmain :
        (∀ u ∉ insert i s, d u = 0) ∧
          (∑ u ∈ insert i s, (a u - d u) = k) ∧
          (∀ u ∈ insert i s, d u ≤ a u)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmain h]
      have hsum_ins : ∑ u ∈ insert i s, (a u - d u) = (a i - d i) + ∑ u ∈ s, (a u - d u) :=
        Finset.sum_insert his
      let p0 : ℕ × ℕ := (a i - d i, ∑ u ∈ s, (a u - d u))
      have hp0_mem : p0 ∈ Finset.antidiagonal k := by
        rw [Finset.mem_antidiagonal]
        dsimp only [p0]
        omega
      have huniq : ∀ x ∈ Finset.antidiagonal k,
          (if x.1 = a i - d i ∧ x.2 = ∑ u ∈ s, (a u - d u) ∧
              (∀ u ∉ insert i s, d u = 0) ∧ (∀ u ∈ insert i s, d u ≤ a u) then
            ∏ u ∈ insert i s, (Nat.choose (a u) (d u) : ZMod p) * (-1 : ZMod p) ^ d u
          else 0) =
          if x = p0 then
            ∏ u ∈ insert i s, (Nat.choose (a u) (d u) : ZMod p) * (-1 : ZMod p) ^ d u
          else 0 := by
        intro x _
        by_cases hxp : x = p0
        · subst hxp
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl, hmain.1, hmain.2.2⟩ h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxp,
            ite_eq_right_iff.mpr fun hc ↦ absurd (Prod.ext hc.1 hc.2.1) hxp]
      rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' _ p0,
        ite_eq_left_iff.mpr fun h ↦ absurd hp0_mem h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmain]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      refine ite_eq_right_iff.mpr fun hc ↦ False.elim (hmain ⟨hc.2.2.1, ?_, hc.2.2.2⟩)
      rw [Finset.sum_insert his, ← hc.1, ← hc.2.1, hx]

private theorem integrandPoly_eq_linProd {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ) (j : Fin n) :
    integrandPoly p q m j =
      linProd p n Finset.univ (Function.update (exponentM p q m) j (exponentM p q m j - 1)) := by
  dsimp only [linProd]
  rw [integrandPoly_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem hypergeomSol_coeff_raw {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q)
    {l : ℕ} (hl : 1 ≤ l) (j : Fin n) (d : Fin n →₀ ℕ) :
    (hypergeomSol p q m l j).coeff d =
      if (∑ i : Fin n, d i) + l * p = ∑ i : Fin n, exponentM p q m i then
        (-1 : ZMod p) ^ (∑ i : Fin n, d i) *
          ∏ i : Fin n,
            (Nat.choose (Function.update (exponentM p q m) j (exponentM p q m j - 1) i) (d i) :
              ZMod p)
      else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hjpos : 1 ≤ exponentM p q m j := exponentM_pos hq hqp (hm₀ j) (hmq j)
  let a : Fin n → ℕ := Function.update (exponentM p q m) j (exponentM p q m j - 1)
  have hasum : (∑ i : Fin n, a i) + 1 = ∑ i : Fin n, exponentM p q m i := by
    rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (exponentM p q m) (Finset.mem_univ j)]
    have ha_j : a j = exponentM p q m j - 1 := Function.update_self _ _ _
    have ha_er : ∑ i ∈ Finset.univ.erase j, a i =
        ∑ i ∈ Finset.univ.erase j, exponentM p q m i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [ha_j, ha_er]
    omega
  rw [hypergeomSol_eq, fpIntegral_of_one_le hl, integrandPoly_eq_linProd, coeff_coeff_linProd]
  simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, forall_true_left]
  change (if (∀ _ : Fin n, True) ∧
      (∑ i : Fin n, (a i - d i) = l * p - 1) ∧ ∀ i : Fin n, d i ≤ a i then
      ∏ i : Fin n, (Nat.choose (a i) (d i) : ZMod p) * (-1 : ZMod p) ^ d i
    else 0) = _
  by_cases hsum : (∑ i : Fin n, d i) + l * p = ∑ i : Fin n, exponentM p q m i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h]
    by_cases hle : ∀ i : Fin n, d i ≤ a i
    · have hsub_eq : ∑ i : Fin n, (a i - d i) = l * p - 1 := by
        have h1 : (∑ i : Fin n, (a i - d i)) + ∑ i : Fin n, d i = ∑ i : Fin n, a i := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          exact Nat.sub_add_cancel (hle i)
        have hlp : 1 ≤ l * p := Nat.mul_pos hl hp
        omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨fun _ ↦ trivial, hsub_eq, hle⟩ h,
        Finset.prod_mul_distrib, mul_comm, ← Finset.prod_pow_eq_pow_sum]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hle]
      push Not at hle
      rcases hle with ⟨i₀, hi₀⟩
      symm
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
      rw [Nat.choose_eq_zero_of_lt hi₀, Nat.cast_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum]
    refine ite_eq_right_iff.mpr fun hc ↦ False.elim (hsum ?_)
    have h1 : (∑ i : Fin n, (a i - d i)) + ∑ i : Fin n, d i = ∑ i : Fin n, a i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.sub_add_cancel (hc.2.2 i)
    have hlp : 1 ≤ l * p := Nat.mul_pos hl hp
    have h2 := hc.2.1
    omega

private theorem nat_choose_sub_one_cast {p M d : ℕ} [Fact p.Prime] (hM1 : 1 ≤ M) (hMp : M < p) :
    (Nat.choose (M - 1) d : ZMod p) =
      (Nat.choose M d : ZMod p) * (1 - (d : ZMod p) / (M : ZMod p)) := by
  have hM0 : (M : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hMp
  have hnat : M * Nat.choose (M - 1) d = (M - d) * Nat.choose M d := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM1
    simp only [Nat.add_sub_cancel_left]
    by_cases hdk : d ≤ k
    · have h1 := Nat.choose_succ_right_eq (1 + k) d
      have h2 := Nat.choose_succ_succ k d
      have h3 := Nat.choose_succ_right_eq k d
      have hadd : (d + 1) + (k - d) = 1 + k := by omega
      have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
      rw [h1k] at h1 ⊢
      nlinarith
    · by_cases hd1 : d = 1 + k
      · subst hd1
        rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : k < 1 + k),
          mul_zero, Nat.sub_self, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < d),
          Nat.choose_eq_zero_of_lt (by omega : 1 + k < d), mul_zero, mul_zero]
  have hcast := congr_arg (Nat.cast : ℕ → ZMod p) hnat
  push_cast at hcast
  by_cases hdM : d ≤ M
  · rw [Nat.cast_sub hdM] at hcast
    field_simp [hM0]
    linear_combination hcast
  · have hlt : M < d := by omega
    rw [Nat.choose_eq_zero_of_lt (by omega : M - 1 < d),
      Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]

/-- If $r < l$, then $I^{[l]}(z) = 0$. -/
theorem hypergeomSol_eq_zero_of_rank_lt {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q)
    {l : ℕ} (hl : hypergeomRank p q m < l) :
    hypergeomSol p q m l = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hl1 : 1 ≤ l := by omega
  have hlt : ∑ i : Fin n, exponentM p q m i < l * p := by
    rw [hypergeomRank_eq] at hl
    exact (Nat.div_lt_iff_lt_mul hp).mp hl
  funext j
  ext d
  rw [Pi.zero_apply, hypergeomSol_coeff_raw hq hqp hm₀ hmq hl1 j d,
    ite_eq_right_iff.mpr fun h ↦ by omega, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- For $1 \le l \le r$, each coordinate $I^{[l]}_j(z)$ is a homogeneous polynomial of degree
$\delta_l = \sum_{i=1}^n M_i - l p$. -/
theorem hypergeomSol_isHomogeneous {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m) (j : Fin n) :
    MvPolynomial.IsHomogeneous (hypergeomSol p q m l j) (hypergeomSolDeg p q m l) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hle : l * p ≤ ∑ i : Fin n, exponentM p q m i := by
    rw [hypergeomRank_eq] at hl₂
    exact (Nat.le_div_iff_mul_le hp).mp hl₂
  intro d hd
  rw [hypergeomSol_coeff_raw hq hqp hm₀ hmq hl₁ j d] at hd
  split_ifs at hd with hsum
  · dsimp only [hypergeomSolDeg]
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    omega
  · exact absurd rfl hd

/-- For $1 \le l \le r$ and $\sum_{i=1}^n d_i = \delta_l$, the coefficient of
$z_1^{d_1} \cdots z_n^{d_n}$ in $I^{[l]}_j(z)$ equals
$(-1)^{\delta_l} \prod_{i=1}^n \binom{M_i}{d_i} (1 - d_j / M_j)$. -/
theorem hypergeomSol_coeff_eq {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m)
    {d : Fin n →₀ ℕ} (hd : ∑ i : Fin n, d i = hypergeomSolDeg p q m l) (j : Fin n) :
    (hypergeomSol p q m l j).coeff d =
      (-1 : ZMod p) ^ hypergeomSolDeg p q m l *
        (∏ i : Fin n, (Nat.choose (exponentM p q m i) (d i) : ZMod p)) *
        (1 - (d j : ZMod p) / (exponentM p q m j : ZMod p)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hle : l * p ≤ ∑ i : Fin n, exponentM p q m i := by
    rw [hypergeomRank_eq] at hl₂
    exact (Nat.le_div_iff_mul_le hp).mp hl₂
  have hsum : (∑ i : Fin n, d i) + l * p = ∑ i : Fin n, exponentM p q m i := by
    dsimp only [hypergeomSolDeg] at hd
    omega
  rw [hypergeomSol_coeff_raw hq hqp hm₀ hmq hl₁ j d,
    ite_eq_left_iff.mpr fun h ↦ absurd hsum h, hd,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ
      (fun i ↦ (Nat.choose (exponentM p q m i) (d i) : ZMod p)) (Finset.mem_univ j),
    Function.update_self,
    nat_choose_sub_one_cast (exponentM_pos hq hqp (hm₀ j) (hmq j)) (exponentM_lt m j)]
  have her :
      ∏ i ∈ Finset.univ.erase j,
          (Nat.choose (Function.update (exponentM p q m) j (exponentM p q m j - 1) i) (d i) :
            ZMod p) =
        ∏ i ∈ Finset.univ.erase j, (Nat.choose (exponentM p q m i) (d i) : ZMod p) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [her]
  ring

private theorem not_dvd_factorial_of_lt {p : ℕ} [Fact p.Prime] :
    ∀ {k : ℕ}, k < p → ¬ p ∣ k.factorial
  | 0, _, hdvd => (Fact.out : p.Prime).not_dvd_one hdvd
  | k + 1, hkp, hdvd => by
    rw [Nat.factorial_succ] at hdvd
    rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with hk1 | hk
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hkp hk1
    · exact not_dvd_factorial_of_lt (by omega) hk

/-- For $1 \le l \le r$, the coefficient vector $I^{[l]}_{d_1, \dots, d_n} \in \mathbb{F}_p^n$
is nonzero if and only if $\sum_{i=1}^n d_i = \delta_l$ and $d_i \le M_i$ for all $i$. -/
theorem hypergeomSol_coeff_ne_zero_iff {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q)
    {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ hypergeomRank p q m)
    (d : Fin n →₀ ℕ) :
    (fun j : Fin n ↦ (hypergeomSol p q m l j).coeff d) ≠ 0 ↔
      (∑ i : Fin n, d i = hypergeomSolDeg p q m l) ∧
        ∀ i : Fin n, d i ≤ exponentM p q m i := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hle : l * p ≤ ∑ i : Fin n, exponentM p q m i := by
    rw [hypergeomRank_eq] at hl₂
    exact (Nat.le_div_iff_mul_le hp).mp hl₂
  constructor
  · intro hne
    have hex : ∃ j : Fin n, (hypergeomSol p q m l j).coeff d ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨j, hj⟩
    by_cases hsum : ∑ i : Fin n, d i = hypergeomSolDeg p q m l
    · refine ⟨hsum, fun i ↦ ?_⟩
      rw [hypergeomSol_coeff_eq hq hqp hm₀ hmq hl₁ hl₂ hsum j] at hj
      have hprod_ne :
          ∏ k : Fin n, (Nat.choose (exponentM p q m k) (d k) : ZMod p) ≠ 0 := by
        intro h0
        apply hj
        rw [h0, mul_zero, zero_mul]
      have hch_ne : (Nat.choose (exponentM p q m i) (d i) : ZMod p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)
      by_contra hgt
      push Not at hgt
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero] at hch_ne
      exact hch_ne rfl
    · exfalso
      apply hj
      rw [hypergeomSol_coeff_raw hq hqp hm₀ hmq hl₁ j d, ite_eq_right_iff.mpr]
      dsimp only [hypergeomSolDeg] at hsum
      omega
  · rintro ⟨hsum, hdi⟩ hzero
    have hsign_ne : (-1 : ZMod p) ^ hypergeomSolDeg p q m l ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hprod_ne :
        ∏ i : Fin n, (Nat.choose (exponentM p q m i) (d i) : ZMod p) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hfac := Nat.choose_mul_factorial_mul_factorial (hdi i)
      have hdvd_fac : p ∣ (exponentM p q m i).factorial := by
        rw [← hfac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      exact not_dvd_factorial_of_lt (exponentM_lt m i) hdvd_fac
    have hall_eq : ∀ j : Fin n, d j = exponentM p q m j := by
      intro j
      have hj0 := congr_fun hzero j
      rw [Pi.zero_apply, hypergeomSol_coeff_eq hq hqp hm₀ hmq hl₁ hl₂ hsum j,
        mul_eq_zero, mul_eq_zero] at hj0
      have hsub0 : 1 - (d j : ZMod p) / (exponentM p q m j : ZMod p) = 0 :=
        hj0.resolve_left (by tauto)
      have hMj0 : (exponentM p q m j : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (exponentM_pos hq hqp (hm₀ j) (hmq j)) (exponentM_lt m j)
      have hcast_eq : (d j : ZMod p) = (exponentM p q m j : ZMod p) := by
        have h1 : (d j : ZMod p) / (exponentM p q m j : ZMod p) = 1 :=
          (sub_eq_zero.mp hsub0).symm
        exact (div_eq_one_iff_eq hMj0).mp h1
      have hval := congr_arg ZMod.val hcast_eq
      rw [ZMod.val_natCast_of_lt ((hdi j).trans_lt (exponentM_lt m j)),
        ZMod.val_natCast_of_lt (exponentM_lt m j)] at hval
      exact hval
    have hsum_M : ∑ i : Fin n, d i = ∑ i : Fin n, exponentM p q m i := by
      simp_rw [hall_eq]
    dsimp only [hypergeomSolDeg] at hsum
    have hlp : 0 < l * p := Nat.mul_pos (by omega) hp
    omega

/-- Every coefficient vector $I^{[l]}_{d_1, \dots, d_n}$ ($l \ge 1$) satisfies
$\sum_{i=1}^n m_i I^{[l]}_{d_1, \dots, d_n; i} = 0$ and
$\sum_{i=1}^n M_i I^{[l]}_{d_1, \dots, d_n; i} = 0$. -/
theorem hypergeomSol_coeff_weight_eq {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q)
    {l : ℕ} (hl : 1 ≤ l) (d : Fin n →₀ ℕ) :
    (∑ i : Fin n, (m i : ZMod p) * (hypergeomSol p q m l i).coeff d = 0) ∧
      (∑ i : Fin n, (exponentM p q m i : ZMod p) * (hypergeomSol p q m l i).coeff d = 0) := by
  have hw := (hypergeomSol_isKZSolution hq hqp hm₀ hmq hl).2
  have hm_sum : ∑ i : Fin n, (m i : ZMod p) * (hypergeomSol p q m l i).coeff d = 0 := by
    have h1 := congr_arg (fun f : MvPolynomial (Fin n) (ZMod p) ↦ f.coeff d) hw
    change (∑ i : Fin n, C (m i : ZMod p) * hypergeomSol p q m l i).coeff d =
      (0 : MvPolynomial (Fin n) (ZMod p)).coeff d at h1
    rw [mv_coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    simp_rw [MvPolynomial.coeff_C_mul] at h1
    exact h1
  refine ⟨hm_sum, ?_⟩
  have hM_term : ∀ i : Fin n,
      (exponentM p q m i : ZMod p) * (hypergeomSol p q m l i).coeff d =
        -((q : ZMod p)⁻¹ * ((m i : ZMod p) * (hypergeomSol p q m l i).coeff d)) := by
    intro i
    rw [exponentM_cast]
    ring
  simp_rw [hM_term, Finset.sum_neg_distrib, ← Finset.mul_sum, hm_sum, mul_zero, neg_zero]

end Papers.arxiv_2010_11275
end
