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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Core Definitions for $\mathbb{F}_p$-Hypergeometric Solutions of KZ Equations

This module defines the Knizhnik–Zamolodchikov (KZ) system over $\mathbb{F}_p$, the
$\mathbb{F}_p$-integral operation and its Stokes property, the exponents $M_i$, the
$\mathbb{F}_p$-master polynomial $\Phi_p(x, z, M)$, the $\mathbb{F}_p$-hypergeometric
solutions $I^{[l]}(z)$, the rank $r$, ample reduction, and the $\mathbb{F}_p[z^p]$-module
$\mathcal{M}$ from Section 2 of Alexander Varchenko, *Determinant of $\mathbb{F}_p$-hypergeometric
solutions under ample reduction* (`main.tex`, `arXiv:2010.11275v1`).

## Main declarations

- `Papers.arxiv_2010_11275.omegaMat`: the reduced $\mathfrak{sl}_2$ Casimir matrices
  $\Omega_{ij}$ of Eq. (2.2).
- `Papers.arxiv_2010_11275.IsFracKZDiffEq`, `Papers.arxiv_2010_11275.IsPolyKZDiffEq`,
  `Papers.arxiv_2010_11275.IsKZWeightEq`, `Papers.arxiv_2010_11275.IsKZSolution`: the KZ
  system Eq. (2.1) in fraction-field and cleared-denominator polynomial forms Eq. (5.2).
- `Papers.arxiv_2010_11275.fpIntegral`, `Papers.arxiv_2010_11275.mvFpIntegral`: univariate and
  multivariate $\mathbb{F}_p$-integrals and their Stokes theorems.
- `Papers.arxiv_2010_11275.exponentM`: the least positive integer $M_i \equiv -m_i/q \pmod p$
  from Eq. (2.6).
- `Papers.arxiv_2010_11275.masterPoly`, `Papers.arxiv_2010_11275.integrandPoly`,
  `Papers.arxiv_2010_11275.hypergeomSol`: the master function $\Phi_p(x, z, M)$
  (Eq. (2.7)), integrand $P(x, z)$ (Eq. (2.8)), and $\mathbb{F}_p$-hypergeometric
  solutions $I^{[l]}(z)$ (Eq. (2.9)).
- `Papers.arxiv_2010_11275.hypergeomRank`, `Papers.arxiv_2010_11275.HasAmpleReduction`,
  `Papers.arxiv_2010_11275.frobeniusSubring`, `Papers.arxiv_2010_11275.hypergeomModule`: the
  rank $r$ (Eq. (2.11)), ample reduction (Eq. (2.12)), and module $\mathcal{M}$
  (Eq. (2.10)).

## Source correspondence

- `main.tex` (Section 2.1, Eq. (2.1), Eq. (2.2)):
  `omegaMat`, `IsFracKZDiffEq`, `IsPolyKZDiffEq`, `IsKZWeightEq`, `IsKZSolution`.
- `main.tex` (Section 2.3): `fpIntegral`, `mvFpIntegral`,
  `fpIntegral_derivative`, `mvFpIntegral_pderiv`.
- `main.tex` (Sections 2.4–2.5, Eq. (2.6), Eq. (2.7),
  Eq. (2.8), Eq. (2.9), Eq. (2.10), Eq. (2.11), Eq. (2.12)): `exponentM`,
  `masterPoly`, `integrandPoly`, `hypergeomSol`, `hypergeomRank`, `HasAmpleReduction`,
  `frobeniusSubring`, `hypergeomModule`.

-/

@[expose] public section

namespace Papers.arxiv_2010_11275

open MvPolynomial Finset Matrix

/-! ### Reduced KZ Matrices $\Omega_{ij}$ -/

/-- The $n \times n$ matrix $\Omega_{ij}$ over $\mathbb{F}_p$ from Eq. (2.2), with
$(i,i)$-entry $-m_j$, $(i,j)$-entry $m_j$, $(j,i)$-entry $m_i$, $(j,j)$-entry $-m_i$, and all
other entries zero (and identically zero when $i = j$). -/
def omegaMat (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun a b ↦
    if i = j then 0
    else if a = i ∧ b = i then -(m j : ZMod p)
    else if a = i ∧ b = j then (m j : ZMod p)
    else if a = j ∧ b = i then (m i : ZMod p)
    else if a = j ∧ b = j then -(m i : ZMod p)
    else 0

theorem omegaMat_apply (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (i j a b : Fin n) :
    omegaMat p m i j a b =
      if i = j then 0
      else if a = i ∧ b = i then -(m j : ZMod p)
      else if a = i ∧ b = j then (m j : ZMod p)
      else if a = j ∧ b = i then (m i : ZMod p)
      else if a = j ∧ b = j then -(m i : ZMod p)
      else 0 :=
  rfl

@[simp]
theorem omegaMat_self (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    omegaMat p m i i = 0 := by
  ext a b
  simp [omegaMat_apply]

theorem omegaMat_apply_left_left {p n : ℕ} {m : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) :
    omegaMat p m i j i i = -(m j : ZMod p) := by
  simp [omegaMat_apply, hij]

theorem omegaMat_apply_left_right {p n : ℕ} {m : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) :
    omegaMat p m i j i j = (m j : ZMod p) := by
  simp [omegaMat_apply, hij, Ne.symm hij]

theorem omegaMat_apply_right_left {p n : ℕ} {m : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) :
    omegaMat p m i j j i = (m i : ZMod p) := by
  simp [omegaMat_apply, hij, Ne.symm hij]

theorem omegaMat_apply_right_right {p n : ℕ} {m : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j) :
    omegaMat p m i j j j = -(m i : ZMod p) := by
  simp [omegaMat_apply, hij, Ne.symm hij]

theorem omegaMat_apply_of_ne {p n : ℕ} (m : Fin n → ℕ) {i j a b : Fin n}
    (ha : a ≠ i ∧ a ≠ j) : omegaMat p m i j a b = 0 := by
  simp [omegaMat_apply, ha.1, ha.2]

theorem omegaMat_apply_of_col_ne {p n : ℕ} (m : Fin n → ℕ) {i j a b : Fin n}
    (hb : b ≠ i ∧ b ≠ j) : omegaMat p m i j a b = 0 := by
  simp [omegaMat_apply, hb.1, hb.2]

theorem omegaMat_symm (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (i j : Fin n) :
    omegaMat p m j i = omegaMat p m i j := by
  ext a b
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp_all [omegaMat_apply, Ne.symm hij]

theorem omegaMat_mulVec_left {p n : ℕ} (m : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j)
    (v : Fin n → ZMod p) :
    (omegaMat p m i j *ᵥ v) i = (m j : ZMod p) * (v j - v i) := by
  simp only [mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase i).erase j, omegaMat p m i j i x * v x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    rw [omegaMat_apply_of_col_ne m ⟨hx.2.1, hx.1⟩, zero_mul]
  rw [hrest, omegaMat_apply_left_left hij, omegaMat_apply_left_right hij]
  ring

theorem omegaMat_mulVec_right {p n : ℕ} (m : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j)
    (v : Fin n → ZMod p) :
    (omegaMat p m i j *ᵥ v) j = (m i : ZMod p) * (v i - v j) := by
  rw [← omegaMat_symm]
  exact omegaMat_mulVec_left m (Ne.symm hij) v

theorem omegaMat_mulVec_of_ne {p n : ℕ} (m : Fin n → ℕ) {i j a : Fin n}
    (hai : a ≠ i) (haj : a ≠ j) (v : Fin n → ZMod p) :
    (omegaMat p m i j *ᵥ v) a = 0 := by
  simp only [mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro b _
  rw [omegaMat_apply_of_ne m ⟨hai, haj⟩, zero_mul]

/-- Every $\Omega_{ij}$ maps into the hyperplane $\sum_{a} m_a w_a = 0$. -/
theorem sum_m_mul_omegaMat_mulVec (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (i j : Fin n)
    (v : Fin n → ZMod p) :
    ∑ a : Fin n, (m a : ZMod p) * (omegaMat p m i j *ᵥ v) a = 0 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest :
        ∑ a ∈ (Finset.univ.erase i).erase j, (m a : ZMod p) * (omegaMat p m i j *ᵥ v) a = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mem_erase, Finset.mem_erase] at ha
      rw [omegaMat_mulVec_of_ne m ha.2.1 ha.1 v, mul_zero]
    rw [hrest, omegaMat_mulVec_left m hij v, omegaMat_mulVec_right m hij v]
    ring

/-! ### The KZ System Over $\mathbb{F}_p$ -/

/-- The KZ differential equations Eq. (2.1) in the fraction field
$\mathrm{Frac}(\mathbb{F}_p[z_1, \dots, z_n])$. -/
def IsFracKZDiffEq (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (I : Fin n → MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∀ i a : Fin n,
    algebraMap (MvPolynomial (Fin n) (ZMod p)) (FractionRing (MvPolynomial (Fin n) (ZMod p)))
        (pderiv i (I a)) =
      (q : FractionRing (MvPolynomial (Fin n) (ZMod p)))⁻¹ *
        ∑ j ∈ Finset.univ.erase i,
          (algebraMap (MvPolynomial (Fin n) (ZMod p))
            (FractionRing (MvPolynomial (Fin n) (ZMod p))) (X i - X j))⁻¹ *
            ∑ b : Fin n, algebraMap (MvPolynomial (Fin n) (ZMod p))
              (FractionRing (MvPolynomial (Fin n) (ZMod p)))
              (C (omegaMat p m i j a b) * I b)

/-- The cleared-denominator polynomial form Eq. (5.2) of the KZ differential equations. -/
def IsPolyKZDiffEq (p q : ℕ) {n : ℕ} (m : Fin n → ℕ)
    (I : Fin n → MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∀ i a : Fin n,
    (q : ZMod p) • ((∏ k ∈ Finset.univ.erase i, (X i - X k)) * pderiv i (I a)) =
      ∑ j ∈ Finset.univ.erase i,
        (∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k)) *
          ∑ b : Fin n, C (omegaMat p m i j a b) * I b

/-- The algebraic weight-singularity equation $m_1 I_1(z) + \dots + m_n I_n(z) = 0$
of Eq. (2.1). -/
def IsKZWeightEq (p : ℕ) {n : ℕ} (m : Fin n → ℕ)
    (I : Fin n → MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∑ a : Fin n, C (m a : ZMod p) * I a = 0

/-- A polynomial vector $I(z) = (I_1(z), \dots, I_n(z)) \in (\mathbb{F}_p[z])^n$ is a solution of
the KZ system Eq. (2.1) if it satisfies both the differential equations and the algebraic
equation $\sum_{a=1}^n m_a I_a(z) = 0$. -/
def IsKZSolution (p q : ℕ) {n : ℕ} (m : Fin n → ℕ)
    (I : Fin n → MvPolynomial (Fin n) (ZMod p)) : Prop :=
  IsPolyKZDiffEq p q m I ∧ IsKZWeightEq p m I

theorem isFracKZDiffEq_iff_isPolyKZDiffEq {p q n : ℕ} [Fact p.Prime]
    (hq : (q : ZMod p) ≠ 0) (m : Fin n → ℕ)
    (I : Fin n → MvPolynomial (Fin n) (ZMod p)) :
    IsFracKZDiffEq p q m I ↔ IsPolyKZDiffEq p q m I := by
  let R := MvPolynomial (Fin n) (ZMod p)
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hqK : (q : K) ≠ 0 := by
    have hqR : (algebraMap (ZMod p) R (q : ZMod p)) ≠ 0 := by
      simpa [MvPolynomial.algebraMap_eq] using (C_ne_zero.mpr hq)
    intro h0
    apply hqR
    apply hinj
    simpa [map_natCast] using h0
  have hlin_ne : ∀ i j : Fin n, i ≠ j → algebraMap R K (X i - X j) ≠ 0 := by
    intro i j hij h0
    have hX : (X i - X j : R) = 0 := hinj (h0.trans (map_zero _).symm)
    have hX' : (X i : R) = X j := sub_eq_zero.mp hX
    have hcoeff := congr_arg (eval (Pi.single i (1 : ZMod p))) hX'
    simp [hij] at hcoeff
  have hLHS_eq : ∀ i a : Fin n,
      (q : K) * algebraMap R K (∏ k ∈ Finset.univ.erase i, (X i - X k)) *
          algebraMap R K (pderiv i (I a)) =
        algebraMap R K
          ((q : ZMod p) • ((∏ k ∈ Finset.univ.erase i, (X i - X k)) * pderiv i (I a))) := by
    intro i a
    rw [Algebra.smul_def, map_mul, map_mul]
    have hqmap : algebraMap (ZMod p) R (q : ZMod p) = (q : R) := by simp
    rw [hqmap, map_natCast]
    ring
  have hRHS_eq : ∀ i a : Fin n,
      (q : K) * algebraMap R K (∏ k ∈ Finset.univ.erase i, (X i - X k)) *
          ((q : K)⁻¹ * ∑ j ∈ Finset.univ.erase i,
            (algebraMap R K (X i - X j))⁻¹ *
              ∑ b : Fin n, algebraMap R K (C (omegaMat p m i j a b) * I b)) =
        algebraMap R K (∑ j ∈ Finset.univ.erase i,
          (∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k)) *
            ∑ b : Fin n, C (omegaMat p m i j a b) * I b) := by
    intro i a
    set P : K := algebraMap R K (∏ k ∈ Finset.univ.erase i, (X i - X k))
    set S : K := ∑ j ∈ Finset.univ.erase i,
      (algebraMap R K (X i - X j))⁻¹ *
        ∑ b : Fin n, algebraMap R K (C (omegaMat p m i j a b) * I b)
    have hcancel_q : (q : K) * P * ((q : K)⁻¹ * S) = P * S := by
      calc
        (q : K) * P * ((q : K)⁻¹ * S) = ((q : K) * (q : K)⁻¹) * (P * S) := by ring
        _ = P * S := by rw [mul_inv_cancel₀ hqK, one_mul]
    rw [hcancel_q]
    dsimp only [P, S]
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    have hsplit :
        ∏ k ∈ Finset.univ.erase i, (X i - X k : R) =
          (X i - X j) * ∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k) :=
      (Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ X i - X k) hj).symm
    rw [hsplit, map_mul, map_mul, map_sum]
    have hinv : algebraMap R K (X i - X j) * (algebraMap R K (X i - X j))⁻¹ = 1 :=
      mul_inv_cancel₀ (hlin_ne i j hij)
    calc
      (algebraMap R K (X i - X j) *
          algebraMap R K (∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k))) *
          ((algebraMap R K (X i - X j))⁻¹ *
            ∑ b : Fin n, algebraMap R K (C (omegaMat p m i j a b) * I b))
        = (algebraMap R K (X i - X j) * (algebraMap R K (X i - X j))⁻¹) *
            (algebraMap R K (∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k)) *
              ∑ b : Fin n, algebraMap R K (C (omegaMat p m i j a b) * I b)) := by ring
      _ = _ := by rw [hinv, one_mul]
  constructor
  · intro hfrac i a
    apply hinj
    have hq_mul := congr_arg
      (fun x : K ↦ (q : K) * algebraMap R K (∏ k ∈ Finset.univ.erase i, (X i - X k)) * x)
      (hfrac i a)
    change (q : K) * algebraMap R K (∏ k ∈ Finset.univ.erase i, (X i - X k)) *
        algebraMap R K (pderiv i (I a)) =
      (q : K) * algebraMap R K (∏ k ∈ Finset.univ.erase i, (X i - X k)) *
        ((q : K)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          (algebraMap R K (X i - X j))⁻¹ *
            ∑ b : Fin n, algebraMap R K (C (omegaMat p m i j a b) * I b)) at hq_mul
    rw [hLHS_eq i a, hRHS_eq i a] at hq_mul
    exact hq_mul
  · intro hpoly i a
    have hprod_ne : algebraMap R K (∏ k ∈ Finset.univ.erase i, (X i - X k)) ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff]
      intro k hk
      exact hlin_ne i k (Ne.symm (Finset.ne_of_mem_erase hk))
    change algebraMap R K (pderiv i (I a)) =
      (q : K)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        (algebraMap R K (X i - X j))⁻¹ *
          ∑ b : Fin n, algebraMap R K (C (omegaMat p m i j a b) * I b)
    apply mul_left_cancel₀ (mul_ne_zero hqK hprod_ne)
    rw [hLHS_eq i a, hRHS_eq i a, hpoly i a]

/-! ### $\mathbb{F}_p$-Integrals and Stokes' Theorem -/

/-- The univariate $\mathbb{F}_p$-integral $\int_{[l]_p} P(x)\,dx$, defined as the coefficient
of $x^{lp - 1}$ in $P(x)$ for $l \ge 1$ (and $0$ for $l = 0$). -/
def fpIntegral (p l : ℕ) {R : Type*} [Semiring R] (P : Polynomial R) : R :=
  if 1 ≤ l then P.coeff (l * p - 1) else 0

theorem fpIntegral_of_one_le {p l : ℕ} (hl : 1 ≤ l) {R : Type*} [Semiring R]
    (P : Polynomial R) :
    fpIntegral p l P = P.coeff (l * p - 1) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hl h

@[simp]
theorem fpIntegral_zero (p l : ℕ) {R : Type*} [Semiring R] :
    fpIntegral p l (0 : Polynomial R) = 0 := by
  by_cases hl : 1 ≤ l <;> simp [fpIntegral, hl]

theorem fpIntegral_add (p l : ℕ) {R : Type*} [Semiring R] (P Q : Polynomial R) :
    fpIntegral p l (P + Q) = fpIntegral p l P + fpIntegral p l Q := by
  by_cases hl : 1 ≤ l <;> simp [fpIntegral, hl]

theorem fpIntegral_sub (p l : ℕ) {R : Type*} [Ring R] (P Q : Polynomial R) :
    fpIntegral p l (P - Q) = fpIntegral p l P - fpIntegral p l Q := by
  by_cases hl : 1 ≤ l <;> simp [fpIntegral, hl]

theorem fpIntegral_C_mul {R : Type*} [Semiring R] (p l : ℕ) (c : R) (P : Polynomial R) :
    fpIntegral p l (Polynomial.C c * P) = c * fpIntegral p l P := by
  by_cases hl : 1 ≤ l <;> simp [fpIntegral, hl]

theorem fpIntegral_monomial (p l d : ℕ) {R : Type*} [Semiring R] (c : R) :
    fpIntegral p l (Polynomial.monomial d c) =
      if 1 ≤ l ∧ d = l * p - 1 then c else 0 := by
  by_cases hl : 1 ≤ l
  · simp [fpIntegral, hl, Polynomial.coeff_monomial, Finsupp.single_apply]
  · simp [fpIntegral, hl]

/-- Univariate Stokes' theorem for $\mathbb{F}_p$-integrals (Section 2.3):
$\int_{[l]_p} \frac{dP}{dx}\,dx = 0$ in positive characteristic $p$. -/
theorem fpIntegral_derivative {p : ℕ} (hp : 0 < p) (l : ℕ) {R : Type*} [CommRing R] [CharP R p]
    (P : Polynomial R) :
    fpIntegral p l P.derivative = 0 := by
  by_cases hl : 1 ≤ l
  · rw [fpIntegral_of_one_le hl, Polynomial.coeff_derivative]
    have hsub : l * p - 1 + 1 = l * p := Nat.sub_add_cancel (Nat.mul_pos hl hp)
    rw [← Nat.cast_add_one, hsub, Nat.cast_mul, CharP.cast_eq_zero R p]
    simp
  · simp [fpIntegral, hl]

/-- The multivariate $\mathbb{F}_p$-integral
$\int_{[l_1, \dots, l_k]_p} P(x_1, \dots, x_k)\,dx_1 \dots dx_k$ from Section 2.3, defined as the
coefficient of $x_1^{l_1 p - 1} \cdots x_k^{l_k p - 1}$. -/
noncomputable def mvFpIntegral (p : ℕ) {k : ℕ} {R : Type*} [CommSemiring R]
    (l : Fin k → ℕ) (P : MvPolynomial (Fin k) R) : R :=
  if ∀ a, 1 ≤ l a then P.coeff (Finsupp.equivFunOnFinite.symm fun a ↦ l a * p - 1) else 0

/-- Multivariate Stokes' theorem for $\mathbb{F}_p$-integrals (Section 2.3):
$\int_{[l_1, \dots, l_k]_p} \frac{\partial P}{\partial x_i}\,dx_1\dots dx_k = 0$. -/
theorem mvFpIntegral_pderiv {p : ℕ} (hp : 0 < p) {k : ℕ} {R : Type*} [CommRing R] [CharP R p]
    (l : Fin k → ℕ) (i : Fin k) (P : MvPolynomial (Fin k) R) :
    mvFpIntegral p l (pderiv i P) = 0 := by
  by_cases hl : ∀ a, 1 ≤ l a
  · dsimp only [mvFpIntegral]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h, coeff_pderiv, ← Nat.cast_add_one]
    have hval :
        (Finsupp.equivFunOnFinite.symm (fun a ↦ l a * p - 1)) i + 1 = l i * p := by
      simp [Nat.sub_add_cancel (Nat.mul_pos (hl i) hp)]
    rw [hval, Nat.cast_mul, CharP.cast_eq_zero R p]
    simp
  · dsimp only [mvFpIntegral]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]

/-! ### Exponents $M_i$, Master Polynomial, and $\mathbb{F}_p$-Hypergeometric Solutions -/

/-- The least positive integer $M_i$ satisfying $M_i \equiv -m_i/q \pmod p$ (Eq. (2.6)). -/
def exponentM (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) (i : Fin n) : ℕ :=
  (-((m i : ZMod p) / (q : ZMod p))).val

theorem exponentM_cast (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    (exponentM p q m i : ZMod p) = -((m i : ZMod p) / (q : ZMod p)) :=
  ZMod.natCast_zmod_val _

theorem exponentM_mul_q_add_m {p q n : ℕ} [Fact p.Prime] (hq : 0 < q) (hqp : q < p)
    (m : Fin n → ℕ) (i : Fin n) :
    ((exponentM p q m i * q + m i : ℕ) : ZMod p) = 0 := by
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq hqp
  push_cast
  rw [exponentM_cast]
  field_simp [hq0]
  ring

theorem exponentM_pos {p q n : ℕ} [Fact p.Prime] (hq : 0 < q) (hqp : q < p)
    {m : Fin n → ℕ} {i : Fin n} (hm₀ : 0 < m i) (hmq : m i < q) :
    0 < exponentM p q m i := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hcast : (exponentM p q m i : ZMod p) = 0 := by simp [h0]
  have hm0 : (m i : ZMod p) = 0 := by
    have hmul := exponentM_mul_q_add_m hq hqp m i
    push_cast at hmul
    rw [hcast, zero_mul, zero_add] at hmul
    exact hmul
  rw [ZMod.natCast_eq_zero_iff] at hm0
  exact Nat.not_dvd_of_pos_of_lt hm₀ (hmq.trans hqp) hm0

theorem exponentM_lt {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ) (i : Fin n) :
    exponentM p q m i < p :=
  ZMod.val_lt _

theorem exponentM_unique {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ) (i : Fin n)
    {M' : ℕ} (hM' : M' < p)
    (hcong : (M' : ZMod p) = -((m i : ZMod p) / (q : ZMod p))) :
    M' = exponentM p q m i := by
  rw [← exponentM_cast] at hcong
  have hval := congr_arg ZMod.val hcong
  simpa [ZMod.val_natCast_of_lt hM', ZMod.val_natCast_of_lt (exponentM_lt m i)] using hval

/-- The $\mathbb{F}_p$-master polynomial $\Phi_p(x, z, M) = \prod_{i=1}^n (x - z_i)^{M_i}$
from Eq. (2.7), viewed as a univariate polynomial in $x$ over
$\mathbb{F}_p[z_1, \dots, z_n]$. -/
noncomputable def masterPoly (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) :
    Polynomial (MvPolynomial (Fin n) (ZMod p)) :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (X i)) ^ exponentM p q m i

/-- The $j$-th component $\Phi_p(x, z, M) / (x - z_j)$ of the integrand vector $P(x, z)$ from
Eq. (2.8). -/
noncomputable def integrandPoly (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) (j : Fin n) :
    Polynomial (MvPolynomial (Fin n) (ZMod p)) :=
  (Polynomial.X - Polynomial.C (X j)) ^ (exponentM p q m j - 1) *
    ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (X i)) ^ exponentM p q m i

theorem X_sub_C_mul_integrandPoly {p q n : ℕ} [Fact p.Prime] (hq : 0 < q) (hqp : q < p)
    {m : Fin n → ℕ} (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q) (j : Fin n) :
    (Polynomial.X - Polynomial.C (X j)) * integrandPoly p q m j = masterPoly p q m := by
  have hpos : 1 ≤ exponentM p q m j := exponentM_pos hq hqp (hm₀ j) (hmq j)
  dsimp only [integrandPoly, masterPoly]
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]
  exact Finset.mul_prod_erase Finset.univ
    (fun i ↦ (Polynomial.X - Polynomial.C (X i)) ^ exponentM p q m i) (Finset.mem_univ j)

/-- The $j$-th coordinate $I^{[l]}_j(z) = \int_{[l]_p} \frac{\Phi_p(x,z)}{x - z_j}\,dx$ of the
$l$-th $\mathbb{F}_p$-hypergeometric solution (Eq. (2.9)). -/
noncomputable def hypergeomSol (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (l : ℕ) (j : Fin n) :
    MvPolynomial (Fin n) (ZMod p) :=
  fpIntegral p l (integrandPoly p q m j)

/-- The rank $r := \lfloor \sum_{i=1}^n M_i / p \rfloor$ from Eq. (2.11). -/
def hypergeomRank (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) : ℕ :=
  (∑ i : Fin n, exponentM p q m i) / p

/-- System Eq. (2.1) has ample reduction for $p$ when $r = \lfloor \sum_{i=1}^n M_i / p \rfloor
= n - 1$ (Eq. (2.12)). -/
def HasAmpleReduction (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) : Prop :=
  hypergeomRank p q m = n - 1

/-- The Frobenius subring $\mathbb{F}_p[z^p] = \mathbb{F}_p[z_1^p, \dots, z_n^p] \subset
\mathbb{F}_p[z_1, \dots, z_n]$ from Section 2.4. -/
noncomputable def frobeniusSubring (p n : ℕ) : Subring (MvPolynomial (Fin n) (ZMod p)) :=
  Subring.closure
    (Set.range C ∪ Set.range (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) (ZMod p)) ^ p))

/-- Every element of $\mathbb{F}_p[z^p]$ has zero partial derivatives $\partial / \partial z_i$. -/
theorem pderiv_eq_zero_of_mem_frobeniusSubring {p n : ℕ}
    {f : MvPolynomial (Fin n) (ZMod p)} (hf : f ∈ frobeniusSubring p n) (i : Fin n) :
    pderiv i f = 0 := by
  induction hf using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨j, rfl⟩
    · simp
    · have hp0 : (p : MvPolynomial (Fin n) (ZMod p)) = 0 := by
        rw [← map_natCast C, CharP.cast_eq_zero (ZMod p) p, map_zero]
      rw [pderiv_pow, pderiv_X, hp0]
      simp
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]

/-- The $\mathbb{F}_p[z^p]$-module $\mathcal{M}$ spanned by the $\mathbb{F}_p$-hypergeometric
solutions $I^{[1]}(z), \dots, I^{[r]}(z)$ (Eq. (2.10)). -/
noncomputable def hypergeomModule (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) :
    Submodule (frobeniusSubring p n) (Fin n → MvPolynomial (Fin n) (ZMod p)) :=
  Submodule.span (frobeniusSubring p n)
    (Set.range fun l : Fin (hypergeomRank p q m) ↦ hypergeomSol p q m (l.1 + 1))

/-! ### Linearity and $\mathbb{F}_p[z^p]$-Module Structure of KZ Solutions -/

theorem isKZSolution_zero (p q n : ℕ) (m : Fin n → ℕ) :
    IsKZSolution p q m 0 := by
  constructor
  · intro i a; simp
  · simp [IsKZWeightEq]

theorem isKZSolution_add {p q n : ℕ} {m : Fin n → ℕ}
    {I J : Fin n → MvPolynomial (Fin n) (ZMod p)}
    (hI : IsKZSolution p q m I) (hJ : IsKZSolution p q m J) :
    IsKZSolution p q m (I + J) := by
  constructor
  · intro i a
    simp only [Pi.add_apply, map_add, mul_add, smul_add, Finset.sum_add_distrib]
    rw [hI.1 i a, hJ.1 i a]
  · simp only [IsKZWeightEq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hI.2, hJ.2, add_zero]

theorem isKZSolution_neg {p q n : ℕ} {m : Fin n → ℕ}
    {I : Fin n → MvPolynomial (Fin n) (ZMod p)}
    (hI : IsKZSolution p q m I) :
    IsKZSolution p q m (-I) := by
  constructor
  · intro i a
    simp only [Pi.neg_apply, map_neg, mul_neg, smul_neg, Finset.sum_neg_distrib]
    rw [hI.1 i a]
  · simp only [IsKZWeightEq, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [hI.2, neg_zero]

theorem isKZSolution_sub {p q n : ℕ} {m : Fin n → ℕ}
    {I J : Fin n → MvPolynomial (Fin n) (ZMod p)}
    (hI : IsKZSolution p q m I) (hJ : IsKZSolution p q m J) :
    IsKZSolution p q m (I - J) := by
  rw [sub_eq_add_neg]
  exact isKZSolution_add hI (isKZSolution_neg hJ)

theorem isKZSolution_smul_frobenius {p q n : ℕ} {m : Fin n → ℕ}
    (c : frobeniusSubring p n) {I : Fin n → MvPolynomial (Fin n) (ZMod p)}
    (hI : IsKZSolution p q m I) :
    IsKZSolution p q m (c • I) := by
  constructor
  · intro i a
    have hc : pderiv i c.1 = 0 := pderiv_eq_zero_of_mem_frobeniusSubring c.2 i
    have hpd : pderiv i ((c • I) a) = c.1 * pderiv i (I a) := by
      change pderiv i (c.1 * I a) = _
      rw [pderiv_mul, hc, zero_mul, zero_add]
    rw [hpd]
    have hLHS :
        (q : ZMod p) • ((∏ k ∈ Finset.univ.erase i, (X i - X k)) * (c.1 * pderiv i (I a))) =
          c.1 * ((q : ZMod p) • ((∏ k ∈ Finset.univ.erase i, (X i - X k)) * pderiv i (I a))) := by
      rw [Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hLHS, hI.1 i a, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    change c.1 * (C (omegaMat p m i j a b) * I b) = C (omegaMat p m i j a b) * (c.1 * I b)
    ring
  · simp only [IsKZWeightEq]
    have hsum :
        ∑ a : Fin n, C (m a : ZMod p) * (c • I) a =
          c.1 * ∑ a : Fin n, C (m a : ZMod p) * I a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change C (m a : ZMod p) * (c.1 * I a) = c.1 * (C (m a : ZMod p) * I a)
      ring
    rw [hsum, hI.2, mul_zero]

end Papers.arxiv_2010_11275
end
