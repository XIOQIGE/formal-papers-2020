module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Guo Liu, "Kronecker theta function and
   a decomposition theorem for theta functions I", arXiv:2012.01670,
   https://arxiv.org/abs/2012.01670v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Integer-Indexed $q$-Shifted Factorials and Ramanujan's ${}_1\psi_1$ Summation

This module formalizes in Lean with standard axioms the preliminary $q$-series machinery from
Section 1 of Zhi-Guo Liu, *Kronecker theta function and a decomposition theorem for theta
functions I* (`arXiv:2012.01670`):

1. **Integer-indexed $q$-shifted factorials and multi-parameter products**:
   `qShiftedFactorial`, its infinite-product quotient identity
   $(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$, the compact multi-parameter notations
   `multiQShiftedFactorial` and `multiQPochhammerInf`, and the shift quotient
   $(a; q)_k / (a q; q)_k = (1 - a) / (1 - a q^k)$.
2. **Ramanujan's bilateral ${}_1\psi_1$ summation formula**:
   `hasSum_ramanujan_onePsiOne` and `tsum_ramanujan_onePsiOne`, proved unconditionally in Lean with
   standard axioms via Ismail's analytic continuation argument from the Cauchy--Heine $q$-binomial
   theorem across a punctured open disk in $\mathbb{C}$.
3. **Bilateral Lambert-type specialization at $b = a q$**:
   `hasSum_pow_div_one_sub_mul_zpow` and `tsum_pow_div_one_sub_mul_zpow`, establishing
   $\sum_{k \in \mathbb{Z}} \frac{z^k}{1 - a q^k} =
   \frac{(q; q)_\infty^2 (a z; q)_\infty (q / (a z); q)_\infty}
   {(a; q)_\infty (q / a; q)_\infty (z; q)_\infty (q / z; q)_\infty}$
   for $\lVert q \rVert < \lVert z \rVert < 1$, together with concrete non-vacuity and
   nonvanishing witnesses.

## Main declarations

* `Papers.arxiv_2012_01670.qShiftedFactorial`,
  `Papers.arxiv_2012_01670.qShiftedFactorial_def`,
  `Papers.arxiv_2012_01670.qShiftedFactorial_zero`,
  `Papers.arxiv_2012_01670.qShiftedFactorial_natCast`,
  `Papers.arxiv_2012_01670.qShiftedFactorial_negSucc`,
  `Papers.arxiv_2012_01670.qShiftedFactorial_neg_natCast`,
  `Papers.arxiv_2012_01670.qShiftedFactorial_add_one`.
* `Papers.arxiv_2012_01670.qPochhammerInf_eq_tprod`,
  `Papers.arxiv_2012_01670.qShiftedFactorial_eq_div_qPochhammerInf`,
  `Papers.arxiv_2012_01670.qShiftedFactorial_eq_div_qPochhammerInf_of_ne_zpow`,
  `Papers.arxiv_2012_01670.qShiftedFactorial_div_mul_q`.
* `Papers.arxiv_2012_01670.multiQShiftedFactorial`,
  `Papers.arxiv_2012_01670.multiQPochhammerInf`.
* `Papers.arxiv_2012_01670.hasSum_ramanujan_onePsiOne`,
  `Papers.arxiv_2012_01670.tsum_ramanujan_onePsiOne`,
  `Papers.arxiv_2012_01670.tsum_ramanujan_onePsiOne_eq_multiQPochhammerInf`.
* `Papers.arxiv_2012_01670.hasSum_pow_div_one_sub_mul_zpow`,
  `Papers.arxiv_2012_01670.tsum_pow_div_one_sub_mul_zpow`,
  `Papers.arxiv_2012_01670.tsum_pow_div_one_sub_mul_zpow_eq_multiQPochhammerInf`,
  `Papers.arxiv_2012_01670.tsum_pow_div_one_sub_mul_zpow_witness_ne_zero`.

## Source correspondence

* `main.tex`, Section 1:
  -  (lines 73--79): `qShiftedFactorial`, `qPochhammerInf_eq_tprod`,
    `qShiftedFactorial_eq_div_qPochhammerInf`,
    `qShiftedFactorial_eq_div_qPochhammerInf_of_ne_zpow`.
  -  (lines 80--83): `multiQShiftedFactorial`, `multiQPochhammerInf`.
  -  (lines 162--167): `hasSum_ramanujan_onePsiOne`,
    `tsum_ramanujan_onePsiOne`, `tsum_ramanujan_onePsiOne_eq_multiQPochhammerInf`.
  - Line 171: `qShiftedFactorial_div_mul_q`.
  -  (lines 169--176): `hasSum_pow_div_one_sub_mul_zpow`,
    `tsum_pow_div_one_sub_mul_zpow`, `tsum_pow_div_one_sub_mul_zpow_eq_multiQPochhammerInf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_01670

/-! ### Integer-indexed $q$-shifted factorials and multi-parameter products -/

/-- The integer-indexed $q$-shifted factorial $(a; q)_n$ over $\mathbb{C}$, agreeing with the
finite $q$-Pochhammer product $\prod_{k=0}^{m-1} (1 - a q^k)$ for $n = m \ge 0$ and with
$(\prod_{k=0}^m (1 - a q^{-(k+1)}))^{-1}$ for $n = -(m + 1) < 0$. -/
noncomputable def qShiftedFactorial (a q : ℂ) : ℤ → ℂ
  | Int.ofNat m => TauCeti.qPochhammer a q m
  | Int.negSucc m => (∏ k ∈ Finset.range (m + 1), (1 - a * (q ^ (k + 1))⁻¹))⁻¹

/-- Explicit piecewise formula for `qShiftedFactorial`. -/
theorem qShiftedFactorial_def (a q : ℂ) (n : ℤ) :
    qShiftedFactorial a q n = match n with
      | Int.ofNat m => TauCeti.qPochhammer a q m
      | Int.negSucc m => (∏ k ∈ Finset.range (m + 1), (1 - a * (q ^ (k + 1))⁻¹))⁻¹ := by
  rfl

/-- At integer index `0`, the $q$-shifted factorial $(a; q)_0$ equals `1`. -/
@[simp, grind =]
theorem qShiftedFactorial_zero (a q : ℂ) : qShiftedFactorial a q 0 = 1 :=
  TauCeti.qPochhammer_zero a q

/-- At a nonnegative integer `(n : ℤ)`, `qShiftedFactorial a q n` agrees with
`TauCeti.qPochhammer a q n`. -/
@[simp, grind =]
theorem qShiftedFactorial_natCast (a q : ℂ) (n : ℕ) :
    qShiftedFactorial a q (n : ℤ) = TauCeti.qPochhammer a q n := by
  rfl

/-- At a negative integer `Int.negSucc m = -(m + 1)`, `qShiftedFactorial` is the inverse of the
finite product $\prod_{k=0}^m (1 - a q^{-(k+1)})$. -/
@[simp, grind =]
theorem qShiftedFactorial_negSucc (a q : ℂ) (m : ℕ) :
    qShiftedFactorial a q (Int.negSucc m) =
      (∏ k ∈ Finset.range (m + 1), (1 - a * (q ^ (k + 1))⁻¹))⁻¹ := by
  rfl

/-- At a negated natural number `-(n : ℤ)`, `qShiftedFactorial a q (-n)` equals
$(\prod_{k=0}^{n-1} (1 - a q^{-(k+1)}))^{-1}$. -/
theorem qShiftedFactorial_neg_natCast (a q : ℂ) (n : ℕ) :
    qShiftedFactorial a q (-(n : ℤ)) =
      (∏ k ∈ Finset.range n, (1 - a * (q ^ (k + 1))⁻¹))⁻¹ := by
  cases n with
  | zero => simp
  | succ m => rfl

private lemma prod_one_sub_mul_inv_pow_eq_qPochhammer {a q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    (∏ k ∈ Finset.range n, (1 - a * (q ^ (k + 1))⁻¹)) =
      TauCeti.qPochhammer (a * (q ^ n)⁻¹) q n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hshift : a * (q ^ (m + 1))⁻¹ * q = a * (q ^ m)⁻¹ := by
      rw [pow_succ, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hq0, mul_one]
    rw [Finset.prod_range_succ, ih, TauCeti.qPochhammer_succ_left, hshift, mul_comm]

/-- Rightward one-step recurrence $(a; q)_{k+1} = (a; q)_k (1 - a q^k)$ whenever the factor
$1 - a q^k$ is nonzero. -/
theorem qShiftedFactorial_add_one {a q : ℂ} {k : ℤ} (hk : 1 - a * q ^ k ≠ 0) :
    qShiftedFactorial a q (k + 1) = qShiftedFactorial a q k * (1 - a * q ^ k) := by
  cases k with
  | ofNat m =>
    change TauCeti.qPochhammer a q (m + 1) = TauCeti.qPochhammer a q m * (1 - a * q ^ (m : ℤ))
    rw [zpow_natCast, TauCeti.qPochhammer_succ]
  | negSucc m =>
    cases m with
    | zero =>
      change qShiftedFactorial a q 0 =
        qShiftedFactorial a q (Int.negSucc 0) * (1 - a * q ^ (Int.negSucc 0))
      rw [qShiftedFactorial_zero, qShiftedFactorial_negSucc, Finset.prod_range_one, zpow_negSucc]
      exact (inv_mul_cancel₀ (zpow_negSucc q 0 ▸ hk)).symm
    | succ m' =>
      have hstep : Int.negSucc (m' + 1) + 1 = Int.negSucc m' := rfl
      rw [hstep, qShiftedFactorial_negSucc, qShiftedFactorial_negSucc,
        Finset.prod_range_succ _ (m' + 1), mul_inv, zpow_negSucc, mul_assoc,
        inv_mul_cancel₀ (zpow_negSucc q (m' + 1) ▸ hk), mul_one]

/-- Infinite-product representation $(a; q)_\infty = \prod_{k=0}^\infty (1 - a q^k)$ on
$\mathbb{C}$ for $\lVert q \rVert < 1$. -/
theorem qPochhammerInf_eq_tprod {a q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q = ∏' k : ℕ, (1 - a * q ^ k) :=
  QSeries.qPochhammerInf_eq_tprod a hq

/-- Quotient representation $(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$ of the integer-indexed
$q$-shifted factorial for $q \ne 0$, $\lVert q \rVert < 1$, and $(a q^n; q)_\infty \ne 0$. -/
theorem qShiftedFactorial_eq_div_qPochhammerInf {a q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (n : ℤ) (hden : TauCeti.qPochhammerInf (a * q ^ n) q ≠ 0) :
    qShiftedFactorial a q n =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ n) q := by
  cases n with
  | ofNat m =>
    change TauCeti.qPochhammer a q m =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ (m : ℤ)) q
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hden
    rw [zpow_natCast, TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a m,
      mul_div_cancel_right₀ _ hden]
  | negSucc m =>
    rw [zpow_negSucc] at hden ⊢
    rw [qShiftedFactorial_negSucc, prod_one_sub_mul_inv_pow_eq_qPochhammer hq0 (m + 1)]
    have hfac : TauCeti.qPochhammerInf (a * (q ^ (m + 1))⁻¹) q =
        TauCeti.qPochhammer (a * (q ^ (m + 1))⁻¹) q (m + 1) * TauCeti.qPochhammerInf a q := by
      have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * (q ^ (m + 1))⁻¹) (m + 1)
      rwa [mul_assoc, inv_mul_cancel₀ (pow_ne_zero (m + 1) hq0), mul_one] at h
    have ha_ne : TauCeti.qPochhammerInf a q ≠ 0 :=
      right_ne_zero_of_mul (hfac ▸ hden)
    rw [hfac, mul_comm _ (TauCeti.qPochhammerInf a q), div_mul_eq_div_div, div_self ha_ne,
      inv_eq_one_div]

private lemma one_sub_mul_zpow_ne_zero {a q : ℂ} (ha : ∀ k : ℤ, a ≠ q ^ k)
    (n : ℤ) : 1 - a * q ^ n ≠ 0 := by
  intro h
  have h1 : a * q ^ n = 1 := (sub_eq_zero.mp h).symm
  have ha_eq : a = q ^ (-n) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left h1
  exact ha (-n) ha_eq

private lemma qPochhammerInf_mul_zpow_ne_zero {a q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha : ∀ k : ℤ, a ≠ q ^ k) (n : ℤ) :
    TauCeti.qPochhammerInf (a * q ^ n) q ≠ 0 := by
  refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
  have hk' : 1 - a * q ^ (n + (k : ℤ)) = 0 := by
    rw [zpow_add₀ hq0, zpow_natCast, ← mul_assoc, hk, sub_self]
  exact one_sub_mul_zpow_ne_zero ha (n + (k : ℤ)) hk'

/-- Quotient representation $(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$ whenever $q \ne 0$,
$\lVert q \rVert < 1$, and $a$ is not an integer power of $q$. -/
theorem qShiftedFactorial_eq_div_qPochhammerInf_of_ne_zpow {a q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (ha : ∀ k : ℤ, a ≠ q ^ k) (n : ℤ) :
    qShiftedFactorial a q n =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ n) q :=
  qShiftedFactorial_eq_div_qPochhammerInf hq0 hq n (qPochhammerInf_mul_zpow_ne_zero hq0 hq ha n)

/-- Compact multi-parameter $q$-shifted factorial
$(a_1, \dots, a_m; q)_n = \prod_{i=1}^m (a_i; q)_n$ over $\mathbb{C}$. -/
noncomputable def multiQShiftedFactorial (as : List ℂ) (q : ℂ) (n : ℤ) : ℂ :=
  (as.map fun a ↦ qShiftedFactorial a q n).prod

/-- Defining list-product formula for `multiQShiftedFactorial`. -/
theorem multiQShiftedFactorial_def (as : List ℂ) (q : ℂ) (n : ℤ) :
    multiQShiftedFactorial as q n = (as.map fun a ↦ qShiftedFactorial a q n).prod := by
  rfl

/-- Empty-list base case for `multiQShiftedFactorial`. -/
@[simp, grind =]
theorem multiQShiftedFactorial_nil (q : ℂ) (n : ℤ) :
    multiQShiftedFactorial [] q n = 1 := by
  rfl

/-- Cons-step expansion for `multiQShiftedFactorial`. -/
@[simp, grind =]
theorem multiQShiftedFactorial_cons (a : ℂ) (as : List ℂ) (q : ℂ) (n : ℤ) :
    multiQShiftedFactorial (a :: as) q n =
      qShiftedFactorial a q n * multiQShiftedFactorial as q n := by
  simp [multiQShiftedFactorial_def]

/-- Append law for `multiQShiftedFactorial`. -/
@[simp, grind =]
theorem multiQShiftedFactorial_append (as bs : List ℂ) (q : ℂ) (n : ℤ) :
    multiQShiftedFactorial (as ++ bs) q n =
      multiQShiftedFactorial as q n * multiQShiftedFactorial bs q n := by
  simp [multiQShiftedFactorial_def]

/-- Compact multi-parameter infinite $q$-Pochhammer symbol
$(a_1, \dots, a_m; q)_\infty = \prod_{i=1}^m (a_i; q)_\infty$ over $\mathbb{C}$. -/
noncomputable def multiQPochhammerInf (as : List ℂ) (q : ℂ) : ℂ :=
  (as.map fun a ↦ TauCeti.qPochhammerInf a q).prod

/-- Defining list-product formula for `multiQPochhammerInf`. -/
theorem multiQPochhammerInf_def (as : List ℂ) (q : ℂ) :
    multiQPochhammerInf as q = (as.map fun a ↦ TauCeti.qPochhammerInf a q).prod := by
  rfl

/-- Empty-list base case for `multiQPochhammerInf`. -/
@[simp, grind =]
theorem multiQPochhammerInf_nil (q : ℂ) :
    multiQPochhammerInf [] q = 1 := by
  rfl

/-- Cons-step expansion for `multiQPochhammerInf`. -/
@[simp, grind =]
theorem multiQPochhammerInf_cons (a : ℂ) (as : List ℂ) (q : ℂ) :
    multiQPochhammerInf (a :: as) q =
      TauCeti.qPochhammerInf a q * multiQPochhammerInf as q := by
  simp [multiQPochhammerInf_def]

/-- Append law for `multiQPochhammerInf`. -/
@[simp, grind =]
theorem multiQPochhammerInf_append (as bs : List ℂ) (q : ℂ) :
    multiQPochhammerInf (as ++ bs) q =
      multiQPochhammerInf as q * multiQPochhammerInf bs q := by
  simp [multiQPochhammerInf_def]

/-- Shift-quotient identity $(a; q)_k / (a q; q)_k = (1 - a) / (1 - a q^k)$ for all $k \in
\mathbb{Z}$ whenever $q \ne 0$ and $a$ is not an integer power of $q$. -/
theorem qShiftedFactorial_div_mul_q {a q : ℂ} (hq0 : q ≠ 0) (ha : ∀ k : ℤ, a ≠ q ^ k)
    (k : ℤ) :
    qShiftedFactorial a q k / qShiftedFactorial (a * q) q k = (1 - a) / (1 - a * q ^ k) := by
  have hk_ne : 1 - a * q ^ k ≠ 0 := one_sub_mul_zpow_ne_zero ha k
  cases k with
  | ofNat m =>
    change TauCeti.qPochhammer a q m / TauCeti.qPochhammer (a * q) q m =
      (1 - a) / (1 - a * q ^ (m : ℤ))
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hk_ne
    rw [zpow_natCast]
    have hq_ne : TauCeti.qPochhammer (a * q) q m ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      have hj' : 1 - a * q ^ ((j + 1 : ℕ) : ℤ) = 0 := by
        rw [zpow_natCast, pow_succ', ← mul_assoc, hj, sub_self]
      exact one_sub_mul_zpow_ne_zero ha ((j + 1 : ℕ) : ℤ) hj'
    have hrel : TauCeti.qPochhammer a q m * (1 - a * q ^ m) =
        (1 - a) * TauCeti.qPochhammer (a * q) q m := by
      rw [← TauCeti.qPochhammer_succ, ← TauCeti.qPochhammer_succ_left]
    exact div_eq_div_iff hq_ne hk_ne |>.mpr hrel
  | negSucc m =>
    rw [qShiftedFactorial_negSucc, qShiftedFactorial_negSucc, inv_div_inv, zpow_negSucc]
    rw [zpow_negSucc] at hk_ne
    have hprod_aq : (∏ j ∈ Finset.range (m + 1), (1 - a * q * (q ^ (j + 1))⁻¹)) =
        (1 - a) * ∏ j ∈ Finset.range m, (1 - a * (q ^ (j + 1))⁻¹) := by
      rw [Finset.prod_range_succ']
      simp only [zero_add, pow_one, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hqj : q ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hq0
      rw [pow_succ _ (j + 1)]
      field_simp [hq0, hqj]
    have hprod_a : (∏ j ∈ Finset.range (m + 1), (1 - a * (q ^ (j + 1))⁻¹)) =
        (∏ j ∈ Finset.range m, (1 - a * (q ^ (j + 1))⁻¹)) * (1 - a * (q ^ (m + 1))⁻¹) :=
      Finset.prod_range_succ _ m
    have hmid_ne : (∏ j ∈ Finset.range m, (1 - a * (q ^ (j + 1))⁻¹)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      simpa [zpow_negSucc] using one_sub_mul_zpow_ne_zero ha (Int.negSucc j)
    rw [hprod_aq, hprod_a, mul_comm (∏ j ∈ Finset.range m, _) (1 - a * (q ^ (m + 1))⁻¹),
      mul_div_mul_right _ _ hmid_ne]

/-! ### Ismail's analytic continuation proof of Ramanujan's ${}_1\psi_1$ summation -/

section RamanujanPsiProof

private noncomputable def psiPosTerm (a q z w : ℂ) (n : ℕ) : ℂ :=
  TauCeti.qPochhammer a q n / TauCeti.qPochhammer w q n * z ^ n

private noncomputable def psiNegCoeff (a q w : ℂ) (m : ℕ) : ℂ :=
  (∏ j ∈ Finset.range (m + 1), (1 - w * (q ^ (j + 1))⁻¹)) /
    (∏ j ∈ Finset.range (m + 1), (1 - a * (q ^ (j + 1))⁻¹))

private noncomputable def psiNegTerm (a q z w : ℂ) (m : ℕ) : ℂ :=
  psiNegCoeff a q w m * z ^ (Int.negSucc m)

private noncomputable def psiLHS (a q z w : ℂ) : ℂ :=
  (∑' n : ℕ, psiPosTerm a q z w n) + (∑' m : ℕ, psiNegTerm a q z w m)

private noncomputable def psiRHS (a q z w : ℂ) : ℂ :=
  TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (w / a) q *
      TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q /
    (TauCeti.qPochhammerInf w q * TauCeti.qPochhammerInf (q / a) q *
      TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (w / (a * z)) q)

private noncomputable def psiDomain (a q z : ℂ) : Set ℂ :=
  Metric.ball 0 ‖a * z‖ \ Set.range (fun n : ℕ ↦ (q ^ n)⁻¹)

private lemma isOpen_psiDomain {a q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    IsOpen (psiDomain a q z) := by
  let u : ℕ → ℂ := fun n ↦ (q ^ n)⁻¹
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hinv_gt : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hq_pos).mpr hq
  have htend : Filter.Tendsto (fun n : ℕ ↦ (‖q‖⁻¹) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hinv_gt
  have hev : ∀ᶠ n : ℕ in Filter.cofinite, ¬ (‖u n‖ < ‖a * z‖) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [htend.eventually (Filter.mem_atTop ‖a * z‖)] with n hn
    rw [not_lt, norm_inv, norm_pow, ← inv_pow]
    exact hn
  have hfin : {n : ℕ | ‖u n‖ < ‖a * z‖}.Finite :=
    (Filter.eventually_cofinite.mp hev).subset fun _ hn ↦ not_not.mpr hn
  have heq : psiDomain a q z = Metric.ball 0 ‖a * z‖ \ (u '' {n : ℕ | ‖u n‖ < ‖a * z‖}) := by
    ext w
    simp only [psiDomain, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, Set.mem_range,
      Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hw, hne⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hne⟩ ↦ ⟨hw, ?_⟩⟩
    · rintro ⟨n, _, rfl⟩; exact hne ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact hne ⟨n, hw, rfl⟩
  rw [heq]
  exact Metric.isOpen_ball.sdiff (hfin.image u).isClosed

private lemma isPreconnected_ball_sdiff_countable {R : ℝ} (hR : 0 < R) {s : Set ℂ}
    (hs : s.Countable) : IsPreconnected (Metric.ball (0 : ℂ) R \ s) := by
  let f : ℂ → ℂ := fun y ↦ (R / (1 + ‖y‖)) • y
  let g : ℂ → ℂ := fun w ↦ (R - ‖w‖)⁻¹ • w
  have hf_cont : Continuous f :=
    (continuous_const.div (continuous_const.add continuous_norm)
      fun y ↦ by dsimp; positivity).smul continuous_id
  have hf_norm : ∀ y : ℂ, ‖f y‖ = R * ‖y‖ / (1 + ‖y‖) := fun y ↦ by
    have hpos : 0 < R / (1 + ‖y‖) := by positivity
    rw [norm_smul, Real.norm_of_nonneg hpos.le, div_mul_eq_mul_div]
  have hf_ball : ∀ y : ℂ, f y ∈ Metric.ball (0 : ℂ) R := fun y ↦ by
    rw [Metric.mem_ball, dist_zero_right, hf_norm y, div_lt_iff₀ (by positivity)]
    linarith
  have hgf : ∀ y : ℂ, g (f y) = y := fun y ↦ by
    have h1 : 1 + ‖y‖ ≠ 0 := by positivity
    have hsub : R - ‖f y‖ = R / (1 + ‖y‖) := by
      rw [hf_norm y]; field_simp [h1]; ring
    dsimp only [f, g]
    rw [hsub, smul_smul, inv_mul_cancel₀ (div_ne_zero hR.ne' h1), one_smul]
  have hfg : ∀ w ∈ Metric.ball (0 : ℂ) R, f (g w) = w := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hpos : 0 < R - ‖w‖ := sub_pos.mpr hw
    have hgn : ‖g w‖ = ‖w‖ / (R - ‖w‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div]
    have hdiv : R / (1 + ‖g w‖) = R - ‖w‖ := by
      rw [hgn]; field_simp [hpos.ne', hR.ne']; ring
    dsimp only [f]
    rw [hdiv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hf_inj : Function.Injective f := Function.LeftInverse.injective hgf
  have hconn : IsConnected (f ⁻¹' s)ᶜ :=
    (hs.preimage hf_inj).isConnected_compl_of_one_lt_rank (by simp)
  have himg : f '' (f ⁻¹' s)ᶜ = Metric.ball (0 : ℂ) R \ s := by
    ext w
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff]
    refine ⟨?_, fun ⟨hw, hws⟩ ↦ ⟨g w, fun hg ↦ hws (hfg w hw ▸ hg), hfg w hw⟩⟩
    rintro ⟨y, hys, rfl⟩
    exact ⟨hf_ball y, hys⟩
  rw [← himg]
  exact hconn.isPreconnected.image f hf_cont.continuousOn

private lemma isPreconnected_psiDomain {a q z : ℂ} (ha0 : a ≠ 0) (hz0 : z ≠ 0) :
    IsPreconnected (psiDomain a q z) :=
  isPreconnected_ball_sdiff_countable (norm_pos_iff.mpr (mul_ne_zero ha0 hz0))
    (Set.countable_range _)

private lemma differentiableOn_prod_range {s : Set ℂ} {F : ℕ → ℂ → ℂ} (n : ℕ)
    (hF : ∀ k < n, DifferentiableOn ℂ (F k) s) :
    DifferentiableOn ℂ (fun w ↦ ∏ k ∈ Finset.range n, F k w) s := by
  induction n with
  | zero => simp [differentiableOn_const]
  | succ m ih =>
    simp_rw [Finset.prod_range_succ]
    exact (ih fun k hk ↦ hF k (Nat.lt_succ_of_lt hk)).fun_mul (hF m (Nat.lt_succ_self m))

private lemma qPochhammerInf_q_div_ne_zero {a q : ℂ} (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ n : ℕ, a ≠ q ^ (n + 1)) :
    TauCeti.qPochhammerInf (q / a) q ≠ 0 := by
  refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
  have heq : q ^ (k + 1) = a := by
    rw [div_mul_eq_mul_div, div_eq_iff ha0, one_mul] at hk
    rw [pow_succ']
    exact hk
  exact ha k heq.symm

private lemma qPochhammer_q_div_ne_zero {a q : ℂ} (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ n : ℕ, a ≠ q ^ (n + 1)) (n : ℕ) :
    TauCeti.qPochhammer (q / a) q n ≠ 0 := by
  have hinf := qPochhammerInf_q_div_ne_zero hq ha0 ha
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q / a) n] at hinf
  exact left_ne_zero_of_mul hinf

private lemma exists_lower_bound_norm_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) {K : Set ℂ}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_noz : ∀ w ∈ K, TauCeti.qPochhammerInf w q ≠ 0) :
    ∃ c > (0 : ℝ), ∀ w ∈ K, ∀ n : ℕ, c ≤ ‖TauCeti.qPochhammer w q n‖ := by
  have hcont : ContinuousOn (fun w : ℂ ↦ ‖TauCeti.qPochhammerInf w q‖) K :=
    (TauCeti.continuous_qPochhammerInf_left hq).norm.continuousOn
  obtain ⟨w_min, hw_min, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
  have hc₀ : 0 < ‖TauCeti.qPochhammerInf w_min q‖ := norm_pos_iff.mpr (hK_noz w_min hw_min)
  obtain ⟨R₀, hR₀_bound⟩ : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ w ∈ K, ‖w‖ ≤ R₀ := by
    obtain ⟨w_max, hw_max, hmax⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
    exact ⟨‖w_max‖, norm_nonneg _, fun w hw ↦ hmax hw⟩
  rcases hR₀_bound with ⟨_, hR₀⟩
  let M : ℝ := (1 + R₀) * Real.exp (‖q‖ * R₀ / (1 - ‖q‖))
  have hM_pos : 0 < M := by positivity
  refine ⟨‖TauCeti.qPochhammerInf w_min q‖ / M, div_pos hc₀ hM_pos, fun w hw n ↦ ?_⟩
  have hwn : ‖w * q ^ n‖ ≤ R₀ := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg w)
      (pow_le_one₀ (norm_nonneg q) hq.le)).trans (hR₀ w hw)
  have hrem : ‖TauCeti.qPochhammerInf (w * q ^ n) q‖ ≤ M := by
    have h1 := TauCeti.norm_qPochhammerInf_le hq (w * q ^ n)
    have h2 : ‖1 - w * q ^ n‖ ≤ 1 + R₀ :=
      (norm_sub_le 1 (w * q ^ n)).trans (by rw [norm_one]; linarith)
    have h3 : Real.exp (‖q‖ * ‖w * q ^ n‖ / (1 - ‖q‖)) ≤
        Real.exp (‖q‖ * R₀ / (1 - ‖q‖)) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwn (norm_nonneg q)) (sub_nonneg.mpr hq.le)
    exact h1.trans (mul_le_mul h2 h3 (Real.exp_nonneg _) (by positivity))
  have hfac : ‖TauCeti.qPochhammerInf w_min q‖ ≤ ‖TauCeti.qPochhammer w q n‖ * M :=
    calc ‖TauCeti.qPochhammerInf w_min q‖
        ≤ ‖TauCeti.qPochhammerInf w q‖ := hmin hw
      _ = ‖TauCeti.qPochhammer w q n‖ * ‖TauCeti.qPochhammerInf (w * q ^ n) q‖ := by
          rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq w n, norm_mul]
      _ ≤ ‖TauCeti.qPochhammer w q n‖ * M :=
          mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
  exact (div_le_iff₀ hM_pos).mpr hfac

private lemma summable_and_differentiableOn_psiPos {a q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hz1 : ‖z‖ < 1) :
    (∀ w ∈ psiDomain a q z, Summable (psiPosTerm a q z w)) ∧
      DifferentiableOn ℂ (fun w ↦ ∑' n : ℕ, psiPosTerm a q z w n) (psiDomain a q z) := by
  have hU_open := isOpen_psiDomain (a := a) (z := z) hq0 hq
  have hlocal : ∀ w₀ ∈ psiDomain a q z, ∃ δ > (0 : ℝ),
      Metric.ball w₀ δ ⊆ psiDomain a q z ∧
        Summable (psiPosTerm a q z w₀) ∧
        DifferentiableOn ℂ (fun w ↦ ∑' n : ℕ, psiPosTerm a q z w n) (Metric.ball w₀ δ) := by
    intro w₀ hw₀
    obtain ⟨δ, hδ, hK_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds hw₀)
    have hK_noz : ∀ w ∈ Metric.closedBall w₀ δ, TauCeti.qPochhammerInf w q ≠ 0 := by
      intro w hw
      have hwU := hK_sub hw
      refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ hwU.2 ⟨k, ?_⟩
      exact (eq_inv_of_mul_eq_one_left hk).symm
    obtain ⟨c, hc_pos, hc_le⟩ := exists_lower_bound_norm_qPochhammer hq
      (isCompact_closedBall w₀ δ) ⟨w₀, Metric.mem_closedBall_self hδ.le⟩ hK_noz
    let C : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) / c
    have hu_sum : Summable (fun n : ℕ ↦ C * ‖z‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left C
    have hbound : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball w₀ δ → ‖psiPosTerm a q z w n‖ ≤ C * ‖z‖ ^ n :=
      fun n w hw ↦ by
        have hwK : w ∈ Metric.closedBall w₀ δ := Metric.ball_subset_closedBall hw
        rw [psiPosTerm, norm_mul, norm_div, norm_pow]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) n)
        exact div_le_div₀ (Real.exp_nonneg _) (QCalculus.norm_qPochhammer_le_exp a hq n)
          hc_pos (hc_le w hwK n)
    have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun w ↦ psiPosTerm a q z w n)
        (Metric.ball w₀ δ) := fun n ↦ by
      have hden : DifferentiableOn ℂ (fun w ↦ TauCeti.qPochhammer w q n) (Metric.ball w₀ δ) := by
        simp only [TauCeti.qPochhammer_def]
        exact differentiableOn_prod_range n fun k _ ↦
          (differentiableOn_const (1 : ℂ)).fun_sub (differentiableOn_id.mul_const (q ^ k))
      have hden_ne : ∀ w ∈ Metric.ball w₀ δ, TauCeti.qPochhammer w q n ≠ 0 := fun w hw ↦
        norm_ne_zero_iff.mp (hc_pos.trans_le (hc_le w (Metric.ball_subset_closedBall hw) n)).ne'
      exact ((differentiableOn_const _).div hden hden_ne).mul_const (z ^ n)
    have hw₀_ball : w₀ ∈ Metric.ball w₀ δ := Metric.mem_ball_self hδ
    have hw₀_sum : Summable (psiPosTerm a q z w₀) :=
      Summable.of_norm_bounded hu_sum (fun n ↦ hbound n w₀ hw₀_ball)
    refine ⟨δ, hδ, Metric.ball_subset_closedBall.trans hK_sub, hw₀_sum,
      Complex.differentiableOn_tsum_of_summable_norm hu_sum hterm_diff Metric.isOpen_ball hbound⟩
  refine ⟨fun w₀ hw₀ ↦ (hlocal w₀ hw₀).choose_spec.2.2.1, fun w₀ hw₀ ↦ ?_⟩
  obtain ⟨δ, hδ, _, _, hdiff⟩ := hlocal w₀ hw₀
  exact (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)))
    |>.differentiableWithinAt

private lemma psiNegTerm_eq_prod_div_qPochhammer {a q z : ℂ} (hq0 : q ≠ 0) (ha0 : a ≠ 0)
    (hz0 : z ≠ 0) (w : ℂ) (m : ℕ) :
    psiNegTerm a q z w m =
      (∏ j ∈ Finset.range (m + 1), (w / (a * z) - (q / (a * z)) * q ^ j)) /
        TauCeti.qPochhammer (q / a) q (m + 1) := by
  have hnum : (∏ j ∈ Finset.range (m + 1), (1 - w * (q ^ (j + 1))⁻¹)) * z ^ (Int.negSucc m) =
      (∏ j ∈ Finset.range (m + 1), (-a * (q ^ (j + 1))⁻¹)) *
        (∏ j ∈ Finset.range (m + 1), (w / (a * z) - (q / (a * z)) * q ^ j)) := by
    have hz_prod : z⁻¹ ^ (m + 1) = ∏ _j ∈ Finset.range (m + 1), z⁻¹ := by simp
    rw [zpow_negSucc, ← inv_pow, hz_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hqj : q ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hq0
    rw [pow_succ' q j] at hqj ⊢
    field_simp [hq0, ha0, hz0, pow_ne_zero j hq0]
    ring
  have hden : (∏ j ∈ Finset.range (m + 1), (1 - a * (q ^ (j + 1))⁻¹)) =
      (∏ j ∈ Finset.range (m + 1), (-a * (q ^ (j + 1))⁻¹)) *
        TauCeti.qPochhammer (q / a) q (m + 1) := by
    rw [TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [pow_succ' q j]
    field_simp [hq0, ha0, pow_ne_zero j hq0]
    ring
  have hcf_ne : (∏ j ∈ Finset.range (m + 1), (-a * (q ^ (j + 1))⁻¹)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact mul_ne_zero (neg_ne_zero.mpr ha0) (inv_ne_zero (pow_ne_zero (j + 1) hq0))
  rw [psiNegTerm, psiNegCoeff, div_mul_eq_mul_div, hnum, hden, mul_div_mul_left _ _ hcf_ne]

private lemma summable_and_differentiableOn_psiNeg {a q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ n : ℕ, a ≠ q ^ (n + 1)) (hz0 : z ≠ 0) :
    (∀ w ∈ psiDomain a q z, Summable (psiNegTerm a q z w)) ∧
      DifferentiableOn ℂ (fun w ↦ ∑' m : ℕ, psiNegTerm a q z w m) (psiDomain a q z) := by
  have haz_pos : 0 < ‖a * z‖ := norm_pos_iff.mpr (mul_ne_zero ha0 hz0)
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := exists_lower_bound_norm_qPochhammer hq
    (isCompact_singleton (x := q / a)) (Set.singleton_nonempty _)
    (fun w hw ↦ hw ▸ qPochhammerInf_q_div_ne_zero hq ha0 ha)
  have hlocal : ∀ w₀ ∈ psiDomain a q z, ∃ δ > (0 : ℝ),
      Summable (psiNegTerm a q z w₀) ∧
        DifferentiableOn ℂ (fun w ↦ ∑' m : ℕ, psiNegTerm a q z w m) (Metric.ball w₀ δ) := by
    intro w₀ hw₀
    have hw₀_lt : ‖w₀‖ < ‖a * z‖ := by simpa [psiDomain] using hw₀.1
    let r : ℝ := (‖w₀‖ + ‖a * z‖) / 2
    have hδ : 0 < r - ‖w₀‖ := by dsimp [r]; linarith
    have hr_nn : 0 ≤ r := by dsimp [r]; linarith [norm_nonneg w₀]
    have hr_lt : r < ‖a * z‖ := by dsimp [r]; linarith
    let ρ : ℝ := r / ‖a * z‖
    have hρ_nn : 0 ≤ ρ := div_nonneg hr_nn haz_pos.le
    have hρ_lt : ρ < 1 := (div_lt_one haz_pos).mpr hr_lt
    let ρ' : ℝ := (ρ + 1) / 2
    have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith
    have hρ'_lt : ρ' < 1 := by dsimp [ρ']; linarith
    have hρ_le : ρ ≤ ρ' := by dsimp [ρ']; linarith
    let C₀ : ℝ := ‖q / (a * z)‖ / ρ'
    let C : ℝ := Real.exp (C₀ / (1 - ‖q‖)) / c₁
    have hu_sum : Summable (fun m : ℕ ↦ C * ρ' ^ (m + 1)) :=
      ((summable_geometric_of_lt_one hρ'_pos.le hρ'_lt).mul_right ρ').mul_left C
    have hbound : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball w₀ (r - ‖w₀‖) →
        ‖psiNegTerm a q z w m‖ ≤ C * ρ' ^ (m + 1) := fun m w hw ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_r : ‖w‖ ≤ r := by linarith [norm_sub_norm_le w w₀]
      have hw_ρ : ‖w / (a * z)‖ ≤ ρ := by
        rw [norm_div]; exact div_le_div_of_nonneg_right hw_r haz_pos.le
      rw [psiNegTerm_eq_prod_div_qPochhammer hq0 ha0 hz0 w m, norm_div, norm_prod]
      have hnum_le : (∏ j ∈ Finset.range (m + 1), ‖w / (a * z) - (q / (a * z)) * q ^ j‖) ≤
          Real.exp (C₀ / (1 - ‖q‖)) * ρ' ^ (m + 1) := by
        calc (∏ j ∈ Finset.range (m + 1), ‖w / (a * z) - (q / (a * z)) * q ^ j‖)
            ≤ ∏ j ∈ Finset.range (m + 1), (ρ' * Real.exp (C₀ * ‖q‖ ^ j)) := by
              gcongr with j
              have h1 : ‖w / (a * z) - (q / (a * z)) * q ^ j‖ ≤
                  ρ' + ‖q / (a * z)‖ * ‖q‖ ^ j := by
                have ht := norm_sub_le (w / (a * z)) ((q / (a * z)) * q ^ j)
                rw [norm_mul, norm_pow] at ht
                linarith
              have h2 : ρ' + ‖q / (a * z)‖ * ‖q‖ ^ j = ρ' * (1 + C₀ * ‖q‖ ^ j) := by
                dsimp [C₀]; field_simp [hρ'_pos.ne']
              have h3 : 1 + C₀ * ‖q‖ ^ j ≤ Real.exp (C₀ * ‖q‖ ^ j) :=
                (add_comm (1 : ℝ) _).trans_le (Real.add_one_le_exp _)
              exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left h3 hρ'_pos.le))
          _ = ρ' ^ (m + 1) * Real.exp (∑ j ∈ Finset.range (m + 1), C₀ * ‖q‖ ^ j) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Real.exp_sum]
          _ ≤ Real.exp (C₀ / (1 - ‖q‖)) * ρ' ^ (m + 1) := by
              rw [mul_comm]
              refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
              have hgeom : (∑ j ∈ Finset.range (m + 1), ‖q‖ ^ j) ≤ (1 - ‖q‖)⁻¹ :=
                tsum_geometric_of_lt_one (norm_nonneg q) hq ▸
                  (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum
                    (Finset.range (m + 1)) fun j _ ↦ pow_nonneg (norm_nonneg q) j
              have hC₀_nn : 0 ≤ C₀ := div_nonneg (norm_nonneg _) hρ'_pos.le
              rw [← Finset.mul_sum, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left hgeom hC₀_nn
      have hden_ge : c₁ ≤ ‖TauCeti.qPochhammer (q / a) q (m + 1)‖ :=
        hc₁_le (q / a) (Set.mem_singleton _) (m + 1)
      have hdiv := div_le_div₀ (by positivity) hnum_le hc₁_pos hden_ge
      rwa [mul_div_right_comm] at hdiv
    have hterm_diff : ∀ m : ℕ, DifferentiableOn ℂ (fun w ↦ psiNegTerm a q z w m)
        (Metric.ball w₀ (r - ‖w₀‖)) := fun m ↦ by
      unfold psiNegTerm psiNegCoeff
      refine ((differentiableOn_prod_range (m + 1) fun j _ ↦ ?_).div_const _).mul_const _
      exact (differentiableOn_const (1 : ℂ)).fun_sub
        (differentiableOn_id.mul_const ((q ^ (j + 1))⁻¹))
    have hw₀_ball : w₀ ∈ Metric.ball w₀ (r - ‖w₀‖) := Metric.mem_ball_self hδ
    refine ⟨r - ‖w₀‖, hδ, Summable.of_norm_bounded hu_sum (fun m ↦ hbound m w₀ hw₀_ball),
      Complex.differentiableOn_tsum_of_summable_norm hu_sum hterm_diff Metric.isOpen_ball hbound⟩
  refine ⟨fun w₀ hw₀ ↦ (hlocal w₀ hw₀).choose_spec.2.1, fun w₀ hw₀ ↦ ?_⟩
  obtain ⟨δ, hδ, _, hdiff⟩ := hlocal w₀ hw₀
  exact (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)))
    |>.differentiableWithinAt

private lemma analyticOnNhd_psiRHS {a q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ n : ℕ, a ≠ q ^ (n + 1)) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    AnalyticOnNhd ℂ (psiRHS a q z) (psiDomain a q z) := by
  have hU_open := isOpen_psiDomain (a := a) (z := z) hq0 hq
  refine DifferentiableOn.analyticOnNhd ?_ hU_open
  have hent := TauCeti.differentiable_qPochhammerInf_left hq
  have hnum : Differentiable ℂ (fun w : ℂ ↦
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (w / a) q *
        TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q) :=
    (((differentiable_const _).mul (hent.comp (differentiable_id.div_const a))).mul
      (differentiable_const _)).mul (differentiable_const _)
  have hden : Differentiable ℂ (fun w : ℂ ↦
      TauCeti.qPochhammerInf w q * TauCeti.qPochhammerInf (q / a) q *
        TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (w / (a * z)) q) :=
    (((hent.mul (differentiable_const _)).mul (differentiable_const _)).mul
      (hent.comp (differentiable_id.div_const (a * z))))
  refine hnum.differentiableOn.div hden.differentiableOn fun w hw ↦ ?_
  have hw_ne : TauCeti.qPochhammerInf w q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦
      hw.2 ⟨k, (eq_inv_of_mul_eq_one_left hk).symm⟩
  have hqa_ne : TauCeti.qPochhammerInf (q / a) q ≠ 0 := qPochhammerInf_q_div_ne_zero hq ha0 ha
  have hz_ne : TauCeti.qPochhammerInf z q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz1
  have hwaz_ne : TauCeti.qPochhammerInf (w / (a * z)) q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ?_
    have hw_lt : ‖w‖ < ‖a * z‖ := by simpa [psiDomain] using hw.1
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (mul_ne_zero ha0 hz0))).mpr hw_lt
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hw_ne hqa_ne) hz_ne) hwaz_ne

private lemma psiLHS_eq_psiRHS_pow_succ {a q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (ha : ∀ n : ℕ, a ≠ q ^ (n + 1)) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) {N : ℕ}
    (hN : ‖q ^ (N + 1)‖ < ‖a * z‖) :
    psiLHS a q z (q ^ (N + 1)) = psiRHS a q z (q ^ (N + 1)) := by
  have haz0 : a * z ≠ 0 := mul_ne_zero ha0 hz0
  set A : ℂ := TauCeti.qPochhammer (a * (q ^ N)⁻¹) q N
  have haN_ne : A ≠ 0 := by
    dsimp only [A]
    rw [← prod_one_sub_mul_inv_pow_eq_qPochhammer hq0 N, Finset.prod_ne_zero_iff]
    intro j _ hj
    exact ha j (eq_of_mul_inv_eq_one (sub_eq_zero.mp hj).symm)
  have hqqN_ne : TauCeti.qPochhammer q q N ≠ 0 := by
    have hinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q N] at hinf
    exact left_ne_zero_of_mul hinf
  set P : ℂ := TauCeti.qPochhammer q q N / A * (z ^ N)⁻¹
  let f : ℕ → ℂ := fun n ↦
    TauCeti.qPochhammer (a * (q ^ N)⁻¹) q n / TauCeti.qPochhammer q q n * z ^ n
  have hneg_zero : ∀ m : ℕ, N ≤ m → psiNegTerm a q z (q ^ (N + 1)) m = 0 := fun m hm ↦ by
    unfold psiNegTerm psiNegCoeff
    have hp0 : (∏ j ∈ Finset.range (m + 1), (1 - q ^ (N + 1) * (q ^ (j + 1))⁻¹)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : N < m + 1)) ?_
      rw [mul_inv_cancel₀ (pow_ne_zero (N + 1) hq0), sub_self]
    rw [hp0, zero_div, zero_mul]
  have hneg_sum : (∑' m : ℕ, psiNegTerm a q z (q ^ (N + 1)) m) =
      ∑ n ∈ Finset.range N, P * f n := by
    rw [tsum_eq_sum (s := Finset.range N) fun m hm ↦ hneg_zero m (by simpa using hm)]
    refine Finset.sum_nbij' (fun m ↦ N - 1 - m) (fun n ↦ N - 1 - n) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
    · intro n hn; simp only [Finset.mem_range] at hn ⊢; omega
    · intro m hm; simp only [Finset.mem_range] at hm; omega
    · intro n hn; simp only [Finset.mem_range] at hn; omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      set n := N - 1 - m
      have hN_eq : n + (m + 1) = N := by omega
      have hnum_fac : TauCeti.qPochhammer q q n *
          (∏ j ∈ Finset.range (m + 1), (1 - q ^ (N + 1) * (q ^ (j + 1))⁻¹)) =
          TauCeti.qPochhammer q q N := by
        rw [prod_one_sub_mul_inv_pow_eq_qPochhammer hq0 (m + 1), ← hN_eq,
          TauCeti.qPochhammer_add q q n (m + 1)]
        congr 2
        rw [show n + (m + 1) + 1 = (n + 1) + (m + 1) by omega, pow_add, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero (m + 1) hq0), mul_one, pow_succ']
      have hden_fac : TauCeti.qPochhammer (a * (q ^ N)⁻¹) q n *
          (∏ j ∈ Finset.range (m + 1), (1 - a * (q ^ (j + 1))⁻¹)) = A := by
        dsimp only [A]
        rw [prod_one_sub_mul_inv_pow_eq_qPochhammer hq0 (m + 1),
          ← hN_eq, TauCeti.qPochhammer_add (a * (q ^ (n + (m + 1)))⁻¹) q n (m + 1)]
        congr 2
        rw [pow_add q n (m + 1)]
        field_simp [pow_ne_zero n hq0, pow_ne_zero (m + 1) hq0]
      have hqqn_ne : TauCeti.qPochhammer q q n ≠ 0 := left_ne_zero_of_mul (hnum_fac ▸ hqqN_ne)
      have hden_m_ne : (∏ j ∈ Finset.range (m + 1), (1 - a * (q ^ (j + 1))⁻¹)) ≠ 0 :=
        right_ne_zero_of_mul (hden_fac ▸ haN_ne)
      have hz_fac : (z ^ N)⁻¹ * z ^ n = z ^ (Int.negSucc m) := by
        rw [zpow_negSucc, ← hN_eq, pow_add z n (m + 1)]
        field_simp [pow_ne_zero n hz0, pow_ne_zero (m + 1) hz0]
      dsimp only [psiNegTerm, psiNegCoeff, P, f]
      have hnum_eq : (∏ j ∈ Finset.range (m + 1), (1 - q ^ (N + 1) * (q ^ (j + 1))⁻¹)) =
          TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q n :=
        eq_div_of_mul_eq hqqn_ne (by rw [mul_comm]; exact hnum_fac)
      have haqn_eq : TauCeti.qPochhammer (a * (q ^ N)⁻¹) q n =
          A / (∏ j ∈ Finset.range (m + 1), (1 - a * (q ^ (j + 1))⁻¹)) :=
        eq_div_of_mul_eq hden_m_ne hden_fac
      rw [hnum_eq, haqn_eq, ← hz_fac]
      field_simp [haN_ne, hqqn_ne, hden_m_ne, pow_ne_zero N hz0]
  have hpos_term : ∀ k : ℕ, psiPosTerm a q z (q ^ (N + 1)) k = P * f (k + N) := fun k ↦ by
    dsimp only [psiPosTerm, P, f]
    have ha_add : TauCeti.qPochhammer (a * (q ^ N)⁻¹) q (k + N) =
        A * TauCeti.qPochhammer a q k := by
      rw [add_comm k N, TauCeti.qPochhammer_add (a * (q ^ N)⁻¹) q N k,
        mul_assoc a (q ^ N)⁻¹ (q ^ N), inv_mul_cancel₀ (pow_ne_zero N hq0), mul_one]
    rw [ha_add, add_comm k N, TauCeti.qPochhammer_add q q N k, ← pow_succ' q N, pow_add z N k]
    have hqNk_ne : TauCeti.qPochhammer (q ^ (N + 1)) q k ≠ 0 := by
      have hinf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero N) :
          ‖q ^ (N + 1)‖ < 1)
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ (N + 1)) k] at hinf
      exact left_ne_zero_of_mul hinf
    field_simp [haN_ne, hqqN_ne, hqNk_ne, pow_ne_zero N hz0]
  have hf_sum : Summable f := QCalculus.summable_qBinomial_term (a * (q ^ N)⁻¹) hq hz1
  have hLHS : psiLHS a q z (q ^ (N + 1)) =
      P * (TauCeti.qPochhammerInf (a * z * (q ^ N)⁻¹) q / TauCeti.qPochhammerInf z q) := by
    rw [psiLHS, add_comm, hneg_sum, tsum_congr hpos_term, ← Finset.mul_sum, tsum_mul_left,
      ← mul_add, hf_sum.sum_add_tsum_nat_add N, QCalculus.tsum_qBinomial (a * (q ^ N)⁻¹) hq hz1,
      show a * (q ^ N)⁻¹ * z = a * z * (q ^ N)⁻¹ by ring]
  rw [hLHS, psiRHS]
  have hp_qq : TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammer q q N * TauCeti.qPochhammerInf (q ^ (N + 1)) q := by
    simpa [pow_succ'] using TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q N
  have hp_qa : TauCeti.qPochhammerInf (q / a) q =
      TauCeti.qPochhammer (q / a) q N * TauCeti.qPochhammerInf (q ^ (N + 1) / a) q := by
    simpa [pow_succ', div_mul_eq_mul_div] using
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q / a) N
  have hp_qaz : TauCeti.qPochhammerInf (q / (a * z)) q =
      TauCeti.qPochhammer (q / (a * z)) q N *
        TauCeti.qPochhammerInf (q ^ (N + 1) / (a * z)) q := by
    simpa [pow_succ', div_mul_eq_mul_div] using
      TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q / (a * z)) N
  have hp_az : TauCeti.qPochhammerInf (a * z * (q ^ N)⁻¹) q =
      TauCeti.qPochhammer (a * z * (q ^ N)⁻¹) q N * TauCeti.qPochhammerInf (a * z) q := by
    have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * z * (q ^ N)⁻¹) N
    rwa [mul_assoc (a * z), inv_mul_cancel₀ (pow_ne_zero N hq0), mul_one] at h
  have hqN1_ne : TauCeti.qPochhammerInf (q ^ (N + 1)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero N))
  have hqaN_ne : TauCeti.qPochhammer (q / a) q N ≠ 0 := qPochhammer_q_div_ne_zero hq ha0 ha N
  have hqN1_a_ne : TauCeti.qPochhammerInf (q ^ (N + 1) / a) q ≠ 0 :=
    right_ne_zero_of_mul (hp_qa ▸ qPochhammerInf_q_div_ne_zero hq ha0 ha)
  have hz_inf_ne : TauCeti.qPochhammerInf z q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz1
  have hqN1_az_ne : TauCeti.qPochhammerInf (q ^ (N + 1) / (a * z)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      (by rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr haz0)).mpr hN)
  have hrev_a := QCalculus.qPochhammer_mul_inv_pow_eq hq0 ha0 N
  have hrev_az := QCalculus.qPochhammer_mul_inv_pow_eq hq0 haz0 N
  dsimp only [P, A]
  rw [hp_az, hp_qq, hp_qa, hp_qaz, hrev_a, hrev_az, mul_pow a z N]
  have hch_ne : (q ^ ((N + 1).choose 2))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hq0)
  have hsign_ne : (-1 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  field_simp [hqN1_ne, hqaN_ne, hqN1_a_ne, hz_inf_ne, hqN1_az_ne, pow_ne_zero N ha0,
    pow_ne_zero N hz0, hch_ne, hsign_ne]

end RamanujanPsiProof

/-! ### Ramanujan's ${}_1\psi_1$ summation formula and its $b = a q$ specialization -/

/-- **Ramanujan's ${}_1\psi_1$ summation formula** (`HasSum` form): for $q \ne 0$ with
$\lVert q \rVert < 1$, $a \ne 0$ with $a \ne q^{n+1}$ for all $n \in \mathbb{N}$, $b \ne q^k$ for
all $k \in \mathbb{Z}$, and $\lVert b / a \rVert < \lVert z \rVert < 1$,
$$\sum_{k = -\infty}^{\infty} \frac{(a; q)_k}{(b; q)_k} z^k =
  \frac{(q; q)_\infty (b / a; q)_\infty (a z; q)_\infty (q / (a z); q)_\infty}
       {(b; q)_\infty (q / a; q)_\infty (z; q)_\infty (b / (a z); q)_\infty}.$$ -/
theorem hasSum_ramanujan_onePsiOne {a b q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ n : ℕ, a ≠ q ^ (n + 1)) (hb : ∀ k : ℤ, b ≠ q ^ k)
    (hbz : ‖b / a‖ < ‖z‖) (hz1 : ‖z‖ < 1) :
    HasSum (fun k : ℤ ↦ qShiftedFactorial a q k / qShiftedFactorial b q k * z ^ k)
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (b / a) q *
          TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q /
        (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (q / a) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (b / (a * z)) q)) := by
  have hz0 : z ≠ 0 := by
    intro hz0
    rw [hz0, norm_zero] at hbz
    exact not_lt_of_ge (norm_nonneg _) hbz
  have haz_pos : 0 < ‖a * z‖ := norm_pos_iff.mpr (mul_ne_zero ha0 hz0)
  have hbU : b ∈ psiDomain a q z := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      rw [norm_div, div_lt_iff₀ ha_pos] at hbz
      rwa [norm_mul, mul_comm ‖a‖ ‖z‖]
    · rintro ⟨n, hn⟩
      exact hb (-(n : ℤ)) (by simpa [zpow_neg, zpow_natCast] using hn.symm)
  have h0U : (0 : ℂ) ∈ psiDomain a q z := by
    refine ⟨by simpa using haz_pos, ?_⟩
    rintro ⟨n, hn⟩
    exact inv_ne_zero (pow_ne_zero n hq0) hn
  have hU_open := isOpen_psiDomain (a := a) (z := z) hq0 hq
  have hU_conn := isPreconnected_psiDomain (q := q) ha0 hz0
  obtain ⟨hpos_sum, hpos_diff⟩ := summable_and_differentiableOn_psiPos (a := a) hq0 hq hz1
  obtain ⟨hneg_sum, hneg_diff⟩ := summable_and_differentiableOn_psiNeg hq0 hq ha0 ha hz0
  have hL_ana : AnalyticOnNhd ℂ (psiLHS a q z) (psiDomain a q z) :=
    (hpos_diff.add hneg_diff).analyticOnNhd hU_open
  have hR_ana : AnalyticOnNhd ℂ (psiRHS a q z) (psiDomain a q z) :=
    analyticOnNhd_psiRHS hq0 hq ha0 ha hz0 hz1
  have hq_tend : Filter.Tendsto (fun N : ℕ ↦ q ^ (N + 1)) Filter.atTop (nhdsWithin 0 {(0 : ℂ)}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (Filter.tendsto_add_atTop_nat 1),
      Filter.Eventually.of_forall fun N ↦ pow_ne_zero (N + 1) hq0⟩
  have hev_eq : ∀ᶠ N : ℕ in Filter.atTop,
      psiLHS a q z (q ^ (N + 1)) = psiRHS a q z (q ^ (N + 1)) := by
    have hnorm_tend : Filter.Tendsto (fun N : ℕ ↦ ‖q ^ (N + 1)‖) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
        (Filter.tendsto_add_atTop_nat 1)).norm
    filter_upwards [hnorm_tend.eventually (gt_mem_nhds haz_pos)] with N hN
    exact psiLHS_eq_psiRHS_pow_succ hq0 hq ha0 ha hz0 hz1 hN
  have hfreq : ∃ᶠ w in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, psiLHS a q z w = psiRHS a q z w :=
    hq_tend.frequently hev_eq.frequently
  have heq_b : psiLHS a q z b = psiRHS a q z b :=
    hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana hU_conn h0U hfreq hbU
  rw [← psiRHS, ← heq_b, psiLHS]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · exact (hpos_sum b hbU).hasSum
  · refine (hneg_sum b hbU).hasSum.congr_fun fun m ↦ ?_
    have hneg_idx : -((m : ℤ) + 1) = Int.negSucc m := Int.negSucc_eq m |>.symm
    rw [hneg_idx, qShiftedFactorial_negSucc, qShiftedFactorial_negSucc, inv_div_inv]
    rfl

/-- **Ramanujan's ${}_1\psi_1$ summation formula** (`tsum` form): for $q \ne 0$ with
$\lVert q \rVert < 1$, $a \ne 0$ with $a \ne q^{n+1}$ for all $n \in \mathbb{N}$, $b \ne q^k$ for
all $k \in \mathbb{Z}$, and $\lVert b / a \rVert < \lVert z \rVert < 1$,
$$\sum_{k = -\infty}^{\infty} \frac{(a; q)_k}{(b; q)_k} z^k =
  \frac{(q; q)_\infty (b / a; q)_\infty (a z; q)_\infty (q / (a z); q)_\infty}
       {(b; q)_\infty (q / a; q)_\infty (z; q)_\infty (b / (a z); q)_\infty}.$$ -/
theorem tsum_ramanujan_onePsiOne {a b q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ n : ℕ, a ≠ q ^ (n + 1)) (hb : ∀ k : ℤ, b ≠ q ^ k)
    (hbz : ‖b / a‖ < ‖z‖) (hz1 : ‖z‖ < 1) :
    (∑' k : ℤ, qShiftedFactorial a q k / qShiftedFactorial b q k * z ^ k) =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (b / a) q *
          TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q /
        (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (q / a) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (b / (a * z)) q) :=
  (hasSum_ramanujan_onePsiOne hq0 hq ha0 ha hb hbz hz1).tsum_eq

/-- Multi-parameter infinite-product form of Ramanujan's ${}_1\psi_1$ summation formula:
$\sum_{k \in \mathbb{Z}} \frac{(a; q)_k}{(b; q)_k} z^k =
\frac{(q, b / a, a z, q / (a z); q)_\infty}{(b, q / a, z, b / (a z); q)_\infty}$. -/
theorem tsum_ramanujan_onePsiOne_eq_multiQPochhammerInf {a b q z : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (ha0 : a ≠ 0) (ha : ∀ n : ℕ, a ≠ q ^ (n + 1)) (hb : ∀ k : ℤ, b ≠ q ^ k)
    (hbz : ‖b / a‖ < ‖z‖) (hz1 : ‖z‖ < 1) :
    (∑' k : ℤ, qShiftedFactorial a q k / qShiftedFactorial b q k * z ^ k) =
      multiQPochhammerInf [q, b / a, a * z, q / (a * z)] q /
        multiQPochhammerInf [b, q / a, z, b / (a * z)] q := by
  rw [tsum_ramanujan_onePsiOne hq0 hq ha0 ha hb hbz hz1]
  simp [mul_assoc]

/-- Bilateral Lambert-type series identity obtained by specializing $b = a q$ in Ramanujan's
${}_1\psi_1$ summation (`HasSum` form): for $q \ne 0$ with $\lVert q \rVert < 1$, $a \ne 0$ with
$a \ne q^k$ for all $k \in \mathbb{Z}$, and $\lVert q \rVert < \lVert z \rVert < 1$,
$$\sum_{k = -\infty}^{\infty} \frac{z^k}{1 - a q^k} =
  \frac{(q; q)_\infty^2 (a z; q)_\infty (q / (a z); q)_\infty}
       {(a; q)_\infty (q / a; q)_\infty (z; q)_\infty (q / z; q)_\infty}.$$ -/
theorem hasSum_pow_div_one_sub_mul_zpow {a q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℤ, a ≠ q ^ k) (hqz : ‖q‖ < ‖z‖) (hz1 : ‖z‖ < 1) :
    HasSum (fun k : ℤ ↦ z ^ k / (1 - a * q ^ k))
      (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (a * z) q *
          TauCeti.qPochhammerInf (q / (a * z)) q /
        (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (q / a) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q)) := by
  have ha' : ∀ n : ℕ, a ≠ q ^ (n + 1) := fun n hn ↦
    ha ((n + 1 : ℕ) : ℤ) (by rw [zpow_natCast]; exact hn)
  have haq : ∀ k : ℤ, a * q ≠ q ^ k := fun k hk ↦ by
    have ha_eq : a = q ^ (k - 1) := by
      calc a = a * q * q⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hq0, mul_one]
        _ = q ^ k * q⁻¹ := by rw [hk]
        _ = q ^ (k - 1) := by rw [zpow_sub₀ hq0, zpow_one, div_eq_mul_inv]
    exact ha (k - 1) ha_eq
  have hbz : ‖a * q / a‖ < ‖z‖ := by
    rwa [mul_div_cancel_left₀ q ha0]
  have hpsi := hasSum_ramanujan_onePsiOne hq0 hq ha0 ha' haq hbz hz1
  have h1a : 1 - a ≠ 0 := by simpa using one_sub_mul_zpow_ne_zero ha 0
  have hmul := hpsi.mul_left (1 - a)⁻¹
  have hrhs : (1 - a)⁻¹ *
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (a * q / a) q *
          TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q /
        (TauCeti.qPochhammerInf (a * q) q * TauCeti.qPochhammerInf (q / a) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (a * q / (a * z)) q)) =
      TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (a * z) q *
          TauCeti.qPochhammerInf (q / (a * z)) q /
        (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (q / a) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q) := by
    rw [mul_div_cancel_left₀ q ha0, mul_div_mul_left q z ha0, ← sq,
      TauCeti.qPochhammerInf_eq_mul_shift hq a, inv_mul_eq_div, div_div]
    congr 1
    ring
  rw [hrhs] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [qShiftedFactorial_div_mul_q hq0 ha k, div_mul_eq_mul_div, ← mul_div_assoc,
    inv_mul_cancel_left₀ h1a]

/-- Bilateral Lambert-type series identity obtained by specializing $b = a q$ in Ramanujan's
${}_1\psi_1$ summation (`tsum` form): for $q \ne 0$ with $\lVert q \rVert < 1$, $a \ne 0$ with
$a \ne q^k$ for all $k \in \mathbb{Z}$, and $\lVert q \rVert < \lVert z \rVert < 1$,
$$\sum_{k = -\infty}^{\infty} \frac{z^k}{1 - a q^k} =
  \frac{(q; q)_\infty^2 (a z; q)_\infty (q / (a z); q)_\infty}
       {(a; q)_\infty (q / a; q)_\infty (z; q)_\infty (q / z; q)_\infty}.$$ -/
theorem tsum_pow_div_one_sub_mul_zpow {a q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha0 : a ≠ 0) (ha : ∀ k : ℤ, a ≠ q ^ k) (hqz : ‖q‖ < ‖z‖) (hz1 : ‖z‖ < 1) :
    (∑' k : ℤ, z ^ k / (1 - a * q ^ k)) =
      TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (a * z) q *
          TauCeti.qPochhammerInf (q / (a * z)) q /
        (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (q / a) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q) :=
  (hasSum_pow_div_one_sub_mul_zpow hq0 hq ha0 ha hqz hz1).tsum_eq

/-- Multi-parameter infinite-product form of the $b = a q$ bilateral series identity:
$\sum_{k \in \mathbb{Z}} \frac{z^k}{1 - a q^k} =
\frac{(q; q)_\infty^2 (a z, q / (a z); q)_\infty}{(a, q / a, z, q / z; q)_\infty}$. -/
theorem tsum_pow_div_one_sub_mul_zpow_eq_multiQPochhammerInf {a q z : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (ha0 : a ≠ 0) (ha : ∀ k : ℤ, a ≠ q ^ k) (hqz : ‖q‖ < ‖z‖) (hz1 : ‖z‖ < 1) :
    (∑' k : ℤ, z ^ k / (1 - a * q ^ k)) =
      TauCeti.qPochhammerInf q q ^ 2 * multiQPochhammerInf [a * z, q / (a * z)] q /
        multiQPochhammerInf [a, q / a, z, q / z] q := by
  rw [tsum_pow_div_one_sub_mul_zpow hq0 hq ha0 ha hqz hz1]
  simp [mul_assoc]

/-- Concrete non-vacuity and nonvanishing witness at $(q, a, z) = (1 / 4, -1, 1 / 2)$, verifying
that all hypotheses of `tsum_pow_div_one_sub_mul_zpow` are jointly satisfied and that the bilateral
sum evaluates to a nonzero infinite-product quotient. -/
theorem tsum_pow_div_one_sub_mul_zpow_witness_ne_zero :
    (∑' k : ℤ, (1 / 2 : ℂ) ^ k / (1 - (-1 : ℂ) * (1 / 4 : ℂ) ^ k)) =
        TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4) ^ 2 *
            TauCeti.qPochhammerInf ((-1 : ℂ) * (1 / 2)) (1 / 4) *
            TauCeti.qPochhammerInf ((1 / 4 : ℂ) / ((-1 : ℂ) * (1 / 2))) (1 / 4) /
          (TauCeti.qPochhammerInf (-1 : ℂ) (1 / 4) *
            TauCeti.qPochhammerInf ((1 / 4 : ℂ) / (-1)) (1 / 4) *
            TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 4) *
            TauCeti.qPochhammerInf ((1 / 4 : ℂ) / (1 / 2)) (1 / 4)) ∧
      (∑' k : ℤ, (1 / 2 : ℂ) ^ k / (1 - (-1 : ℂ) * (1 / 4 : ℂ) ^ k)) ≠ 0 := by
  have hq0 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have ha0 : (-1 : ℂ) ≠ 0 := by norm_num
  have ha : ∀ k : ℤ, (-1 : ℂ) ≠ (1 / 4 : ℂ) ^ k := fun k hk ↦ by
    have hcast : (1 / 4 : ℂ) ^ k = (((1 / 4 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
    have hre := congrArg Complex.re (hk.trans hcast)
    simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 1 / 4) k]
  have hqz : ‖(1 / 4 : ℂ)‖ < ‖(1 / 2 : ℂ)‖ := by norm_num
  have hz1 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have heq := tsum_pow_div_one_sub_mul_zpow hq0 hq ha0 ha hqz hz1
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlt : ∀ w : ℂ, ‖w‖ < 1 → TauCeti.qPochhammerInf w (1 / 4 : ℂ) ≠ 0 :=
    fun _ hw ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hw
  have h_qq : TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (hlt _ (by norm_num))
  have h_az : TauCeti.qPochhammerInf ((-1 : ℂ) * (1 / 2)) (1 / 4) ≠ 0 := hlt _ (by norm_num)
  have h_qaz : TauCeti.qPochhammerInf ((1 / 4 : ℂ) / ((-1 : ℂ) * (1 / 2))) (1 / 4) ≠ 0 :=
    hlt _ (by norm_num)
  have h_a : TauCeti.qPochhammerInf (-1 : ℂ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_le_one hq (by norm_num) (by norm_num)
  have h_qa : TauCeti.qPochhammerInf ((1 / 4 : ℂ) / (-1)) (1 / 4) ≠ 0 := hlt _ (by norm_num)
  have h_z : TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 4) ≠ 0 := hlt _ (by norm_num)
  have h_qz : TauCeti.qPochhammerInf ((1 / 4 : ℂ) / (1 / 2)) (1 / 4) ≠ 0 := hlt _ (by norm_num)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h_qq h_az) h_qaz)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h_a h_qa) h_z) h_qz)

end Papers.arxiv_2012_01670
