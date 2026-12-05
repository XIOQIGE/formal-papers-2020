module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry I. Khomovsky, "On natural densities
   of sets of some type integers", arXiv:2011.13617, https://arxiv.org/abs/2011.13617. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13617.Defs

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ZetaValues

/-!
# Section 1: Introduction — The Rényi–Turán Theorem and Euler Product Identity

This module formalizes Section 1 (`main.tex:70-92`) of Dmitry I. Khomovsky,
*On natural densities of sets of some type integers* (`arXiv:2011.13617v1`):

- **Theorem 2 (`main.tex:84-87`, Eq. (2))**: for any multiplicative arithmetic function
  $f : \mathbb{N} \to \mathbb{C}$ such that $\sum_{n=1}^\infty f(n)$ is absolutely convergent,
  $$\sum_{n=1}^\infty f(n) = \prod_p \left(1 + \sum_{i=1}^\infty f(p^i)\right).$$
- **Corollary 1 (`main.tex:88-91`, Eq. (3))**: for any additive prime-exponent function
  $g(u) = \sum_{i=1}^r h(\alpha_i)$ with $g(1) = 0$ and any $z, s \in \mathbb{C}$ for which
  $\sum_{n=1}^\infty z^{g(n)} / n^s$ is absolutely convergent,
  $$\sum_{n=1}^\infty \frac{z^{g(n)}}{n^s} =
    \prod_p \left(1 + \sum_{i=1}^\infty \frac{z^{h(i)}}{(p^s)^i}\right).$$
- **Theorem 1 (Rényi–Turán Theorem, `main.tex:72-80`, Eq. (1))**: for the prime-exponent excess
  function $\Delta(u) = \sum_{i=1}^r (\alpha_i - 1)$ with $\Delta(1) = 0$, every level set
  $\{y \ge 1 \mid \Delta(y) = k\}$ ($k \ge 0$) has a natural asymptotic density $d_k$, and for
  all $z \in \mathbb{C}$ with $|z| < 2$,
  $$\sum_{k=0}^\infty d_k z^k =
    \prod_p \left(1 - \frac{1}{p}\right)\left(1 + \frac{1}{p - z}\right).$$
- **Squarefree density remark (`main.tex:80`)**: setting $z = 0$ yields the asymptotic density
  $d_0 = \prod_p (1 - 1/p^2) = 6 / \pi^2$ of squarefree integers.
-/

public section

open Filter Finset
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Papers.arxiv_2011_13617

/-! ### Theorem 2: Classical Euler Product Identity (`main.tex:84-87`, Eq. (2)) -/

/-- **Theorem 2 (`HasProd` form, `main.tex:84-87`, Eq. (2))**:
If $f : \text{ArithmeticFunction } \mathbb{C}$ is multiplicative and $\sum_{n=1}^\infty f(n)$ is
absolutely convergent, then the infinite product
$\prod_p (1 + \sum_{i=1}^\infty f(p^i))$ converges unconditionally to $\sum_{n=1}^\infty f(n)$. -/
theorem hasProd_one_add_tsum_prime_pow {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) (hsum : Summable fun n : ℕ ↦ ‖f n‖) :
    HasProd (fun p : Nat.Primes ↦ 1 + ∑' i : ℕ, f (p ^ (i + 1))) (∑' n : ℕ, f n) := by
  refine (hf.eulerProduct_hasProd hsum).congr_fun fun p ↦ ?_
  have hp_sum : Summable fun e : ℕ ↦ f (p ^ e) :=
    hsum.of_norm.comp_injective (Nat.pow_right_injective p.prop.one_lt)
  rw [hp_sum.tsum_eq_zero_add, pow_zero, hf.map_one]

/-- **Theorem 2 (`tprod` form, `main.tex:84-87`, Eq. (2))**:
If $f : \text{ArithmeticFunction } \mathbb{C}$ is multiplicative and $\sum_{n=1}^\infty f(n)$ is
absolutely convergent, then
$$\sum_{n=1}^\infty f(n) = \prod_p \left(1 + \sum_{i=1}^\infty f(p^i)\right).$$ -/
theorem tsum_eq_tprod_one_add_tsum_prime_pow {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) (hsum : Summable fun n : ℕ ↦ ‖f n‖) :
    ∑' n : ℕ, f n = ∏' p : Nat.Primes, (1 + ∑' i : ℕ, f (p ^ (i + 1))) :=
  (hasProd_one_add_tsum_prime_pow hf hsum).tprod_eq.symm

/-! ### Corollary 1: Euler Product for $\sum_{n=1}^\infty z^{g(n)} / n^s$ (`main.tex:88-91`) -/

private lemma eq_exponentSum_of_ne_zero {g h : ℕ → ℕ} (hg1 : g 1 = 0)
    (hg : ∀ u : ℕ, 1 < u → g u = exponentSum h u) {u : ℕ} (hu : u ≠ 0) :
    g u = exponentSum h u := by
  rcases eq_or_ne u 1 with rfl | hu1
  · simp [hg1]
  · exact hg u (by omega)

private lemma natCast_pow_cpow (a k : ℕ) (s : ℂ) :
    ((a ^ k : ℕ) : ℂ) ^ s = ((a : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast (a ^ k), ← Complex.ofReal_natCast a,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) s,
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]

/-- **Corollary 1 (`HasProd` form, `main.tex:88-91`, Eq. (3))**:
Let $g : \mathbb{N} \to \mathbb{N}$ satisfy $g(1) = 0$ and $g(u) = \sum_{p \mid u} h(v_p(u))$
for $u > 1$. Whenever $\sum_{n=1}^\infty z^{g(n)} / n^s$ is absolutely convergent, the Euler
product $\prod_p (1 + \sum_{i=1}^\infty z^{h(i)} / (p^s)^i)$ converges unconditionally to
`dirichletGenSeries g s z`. -/
theorem hasProd_dirichletGenTerm {g h : ℕ → ℕ} (hg1 : g 1 = 0)
    (hg : ∀ u : ℕ, 1 < u → g u = exponentSum h u) {s z : ℂ}
    (hsum : Summable fun n : ℕ ↦ ‖dirichletGenTerm g s z n‖) :
    HasProd (fun p : Nat.Primes ↦ 1 + ∑' i : ℕ, z ^ h (i + 1) / ((p : ℂ) ^ s) ^ (i + 1))
      (dirichletGenSeries g s z) := by
  have hg_add : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → g (m * n) = g m + g n := by
    intro m n hm hn hcop
    rw [eq_exponentSum_of_ne_zero hg1 hg (mul_ne_zero hm hn),
      eq_exponentSum_of_ne_zero hg1 hg hm, eq_exponentSum_of_ne_zero hg1 hg hn]
    exact exponentSum_mul_of_coprime h hm hn hcop
  have hmult : (dirichletGenTerm g s z).IsMultiplicative :=
    isMultiplicative_dirichletGenTerm hg1 hg_add s z
  rw [dirichletGenSeries_def]
  refine (hasProd_one_add_tsum_prime_pow hmult hsum).congr_fun fun p ↦ ?_
  congr 1
  refine tsum_congr fun i ↦ ?_
  have hp_ne : (p : ℕ) ^ (i + 1) ≠ 0 := pow_ne_zero _ p.prop.ne_zero
  rw [dirichletGenTerm_apply hp_ne, eq_exponentSum_of_ne_zero hg1 hg hp_ne,
    exponentSum_prime_pow h p.prop (by omega : 1 ≤ i + 1), natCast_pow_cpow]

/-- **Corollary 1 (`tprod` form for general $h : \mathbb{N} \to \mathbb{N}$, `main.tex:88-91`,
Eq. (3))**:
If $g(1) = 0$, $g(u) = \sum_{p \mid u} h(v_p(u))$ for $u > 1$, and
$\sum_{n=1}^\infty z^{g(n)} / n^s$ is absolutely convergent, then
$$\sum_{n=1}^\infty \frac{z^{g(n)}}{n^s} =
  \prod_p \left(1 + \sum_{i=1}^\infty \frac{z^{h(i)}}{(p^s)^i}\right).$$ -/
theorem dirichletGenSeries_eq_tprod {g h : ℕ → ℕ} (hg1 : g 1 = 0)
    (hg : ∀ u : ℕ, 1 < u → g u = exponentSum h u) {s z : ℂ}
    (hsum : Summable fun n : ℕ ↦ ‖dirichletGenTerm g s z n‖) :
    dirichletGenSeries g s z =
      ∏' p : Nat.Primes, (1 + ∑' i : ℕ, z ^ h (i + 1) / ((p : ℂ) ^ s) ^ (i + 1)) :=
  (hasProd_dirichletGenTerm hg1 hg hsum).tprod_eq.symm

/-- **Corollary 1 (`{0, 1}`-valued specialization, `main.tex:88-91`, Eq. (3))**:
For $h : \mathbb{N} \to \mathbb{N}$ taking values in $\{0, 1\}$ on positive integers,
$\sum_{n=1}^\infty z^{g(n)} / n^s$ equals the Euler product
$\prod_p (1 + \sum_{i=1}^\infty z^{h(i)} / (p^s)^i)$ and its $\{0, 1\}$-evaluated form. -/
theorem corollary1_dirichletGenSeries_eq_tprod {g h : ℕ → ℕ} (hg1 : g 1 = 0)
    (hg : ∀ u : ℕ, 1 < u → g u = exponentSum h u)
    (hh : ∀ α : ℕ, 1 ≤ α → h α = 0 ∨ h α = 1) {s z : ℂ}
    (hsum : Summable fun n : ℕ ↦ ‖dirichletGenTerm g s z n‖) :
    dirichletGenSeries g s z =
        ∏' p : Nat.Primes, (1 + ∑' i : ℕ, z ^ h (i + 1) / ((p : ℂ) ^ s) ^ (i + 1)) ∧
      dirichletGenSeries g s z =
        ∏' p : Nat.Primes,
          (1 + ∑' i : ℕ, (if h (i + 1) = 0 then 1 else z) / ((p : ℂ) ^ s) ^ (i + 1)) := by
  have h1 := dirichletGenSeries_eq_tprod hg1 hg hsum
  refine ⟨h1, h1.trans (tprod_congr fun p ↦ ?_)⟩
  congr 1
  refine tsum_congr fun i ↦ ?_
  rcases hh (i + 1) (by omega) with hi0 | hi1
  · simp [hi0]
  · simp [hi1]

/-! ### Theorem 1: The Rényi–Turán Theorem (`main.tex:72-80`, Eq. (1)) -/

/-- The indicator arithmetic function of the $k$-th Rényi–Turán level set
$\{n \ge 1 \mid \Delta(n) = k\}$ (`main.tex:73-74`). -/
noncomputable def renyiTuranIndicator (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≠ 0 ∧ renyiTuranDelta n = k then 1 else 0, by simp⟩

/-- Definitional expansion of `renyiTuranIndicator`. -/
theorem renyiTuranIndicator_def (k : ℕ) :
    renyiTuranIndicator k =
      ⟨fun n ↦ if n ≠ 0 ∧ renyiTuranDelta n = k then 1 else 0, by simp⟩ := by rfl

@[simp]
theorem renyiTuranIndicator_apply {k n : ℕ} (hn : n ≠ 0) :
    renyiTuranIndicator k n = if renyiTuranDelta n = k then 1 else 0 := by
  simp [renyiTuranIndicator, hn]

/-- The Möbius transform $a_k = F_k * \mu$ of `renyiTuranIndicator k`. -/
noncomputable def renyiTuranMoebiusCoeff (k : ℕ) : ArithmeticFunction ℝ :=
  renyiTuranIndicator k * (μ : ArithmeticFunction ℝ)

/-- Definitional expansion of `renyiTuranMoebiusCoeff`. -/
theorem renyiTuranMoebiusCoeff_def (k : ℕ) :
    renyiTuranMoebiusCoeff k = renyiTuranIndicator k * (μ : ArithmeticFunction ℝ) := by rfl

/-- The natural asymptotic density $d_k = \sum_{n=1}^\infty a_k(n) / n$ of the level set
$\{y \ge 1 \mid \Delta(y) = k\}$ in the Rényi–Turán Theorem (`main.tex:74-77`). -/
noncomputable def renyiTuranDensity (k : ℕ) : ℝ :=
  ∑' n : ℕ, renyiTuranMoebiusCoeff k n / (n : ℝ)

/-- Definitional expansion of `renyiTuranDensity`. -/
theorem renyiTuranDensity_def (k : ℕ) :
    renyiTuranDensity k = ∑' n : ℕ, renyiTuranMoebiusCoeff k n / (n : ℝ) := by rfl

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

private noncomputable def renyiTuranPoly : ArithmeticFunction (Polynomial ℝ) :=
  ⟨fun n ↦ if n = 0 then 0 else Polynomial.monomial (renyiTuranDelta n) 1, by simp⟩

private lemma isMultiplicative_renyiTuranPoly : renyiTuranPoly.IsMultiplicative := by
  refine ⟨by simp [renyiTuranPoly, ← Polynomial.X_pow_eq_monomial], fun {m n} hcop ↦ ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [renyiTuranPoly, ArithmeticFunction.coe_mk, hm, hn, hmn, ↓reduceIte,
    renyiTuranDelta_mul_of_coprime hm hn hcop, Polynomial.monomial_mul_monomial, mul_one]

private noncomputable def renyiTuranMoebiusPoly : ArithmeticFunction (Polynomial ℝ) :=
  renyiTuranPoly * (μ : ArithmeticFunction (Polynomial ℝ))

private lemma isMultiplicative_renyiTuranMoebiusPoly :
    renyiTuranMoebiusPoly.IsMultiplicative :=
  isMultiplicative_renyiTuranPoly.mul ArithmeticFunction.isMultiplicative_moebius.intCast

private lemma coeff_renyiTuranMoebiusPoly (n k : ℕ) :
    (renyiTuranMoebiusPoly n).coeff k = renyiTuranMoebiusCoeff k n := by
  simp only [renyiTuranMoebiusPoly, renyiTuranMoebiusCoeff, ArithmeticFunction.mul_apply,
    ArithmeticFunction.intCoe_apply]
  rw [poly_finset_sum_coeff]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx1 : x.1 ≠ 0 := by
    rintro h0
    have hmul := Nat.mem_divisorsAntidiagonal.mp hx
    rw [h0, zero_mul] at hmul
    exact hmul.2 hmul.1.symm
  rw [renyiTuranIndicator_apply hx1]
  simp only [renyiTuranPoly, ArithmeticFunction.coe_mk, hx1, ↓reduceIte]
  have hint : (μ x.2 : Polynomial ℝ) = Polynomial.C (μ x.2 : ℝ) :=
    (map_intCast (Polynomial.C : ℝ →+* Polynomial ℝ) (μ x.2)).symm
  rw [hint, Polynomial.coeff_mul_C, Polynomial.coeff_monomial, Finsupp.single_apply]

private lemma renyiTuranMoebiusPoly_prime {p : ℕ} (hp : p.Prime) :
    renyiTuranMoebiusPoly p = 0 := by
  simp only [renyiTuranMoebiusPoly, ArithmeticFunction.mul_apply,
    ArithmeticFunction.intCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ renyiTuranPoly x * (μ y : Polynomial ℝ)),
    hp.divisors, Finset.sum_pair hp.one_lt.ne]
  have hp1 : renyiTuranPoly p = 1 := by
    simp [renyiTuranPoly, hp.ne_zero, renyiTuranDelta_prime hp, ← Polynomial.X_pow_eq_monomial]
  simp [isMultiplicative_renyiTuranPoly.map_one, hp1, Nat.div_self hp.pos,
    ArithmeticFunction.moebius_apply_prime hp]

private lemma renyiTuranMoebiusPoly_prime_pow_succ_succ {p j : ℕ} (hp : p.Prime) :
    renyiTuranMoebiusPoly (p ^ (j + 2)) = Polynomial.X ^ (j + 1) - Polynomial.X ^ j := by
  simp only [renyiTuranMoebiusPoly, ArithmeticFunction.mul_apply,
    ArithmeticFunction.intCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦ renyiTuranPoly x * (μ y : Polynomial ℝ)),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hrem : ∑ i ∈ Finset.range (j + 1),
      renyiTuranPoly (p ^ i) * (μ (p ^ (j + 2) / p ^ i) : Polynomial ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hile : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.pow_div (by omega : i ≤ j + 2) hp.pos,
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      simp [show j + 2 - i ≠ 1 by omega]
  have h1 : p ^ (j + 2) / p ^ (j + 1) = p := by
    rw [Nat.pow_div (by omega : j + 1 ≤ j + 2) hp.pos]
    simp
  rw [hrem, zero_add, h1, Nat.div_self (pow_pos hp.pos _),
    ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one]
  have hpow : ∀ m : ℕ, 1 ≤ m → renyiTuranPoly (p ^ m) = Polynomial.X ^ (m - 1) := by
    intro m hm
    have hp_ne : p ^ m ≠ 0 := pow_ne_zero _ hp.ne_zero
    simp only [renyiTuranPoly, ArithmeticFunction.coe_mk, hp_ne, ↓reduceIte,
      renyiTuranDelta_prime_pow hp hm, Polynomial.X_pow_eq_monomial]
  rw [hpow (j + 1) (by omega), hpow (j + 2) (by omega)]
  simp
  ring

private noncomputable def polyWeight (R : ℝ) (P : Polynomial ℝ) : ℝ :=
  ∑' k : ℕ, |P.coeff k| * R ^ k

private lemma summable_polyWeight_term (R : ℝ) (P : Polynomial ℝ) :
    Summable fun k : ℕ ↦ |P.coeff k| * R ^ k := by
  refine summable_of_ne_finset_zero (s := P.support) fun k hk ↦ ?_
  rw [Polynomial.notMem_support_iff.mp hk, abs_zero, zero_mul]

private lemma polyWeight_nonneg {R : ℝ} (hR : 0 ≤ R) (P : Polynomial ℝ) :
    0 ≤ polyWeight R P :=
  tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hR _)

private lemma coeff_mul_pow_le_polyWeight {R : ℝ} (hR : 0 ≤ R) (P : Polynomial ℝ) (k : ℕ) :
    |P.coeff k| * R ^ k ≤ polyWeight R P :=
  (summable_polyWeight_term R P).le_tsum k fun _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hR _)

private lemma polyWeight_zero (R : ℝ) : polyWeight R 0 = 0 := by
  simp [polyWeight]

private lemma polyWeight_one (R : ℝ) : polyWeight R 1 = 1 := by
  rw [polyWeight, (summable_polyWeight_term R 1).tsum_eq_zero_add]
  simp [Polynomial.coeff_one]

private lemma polyWeight_sub_le {R : ℝ} (hR : 0 ≤ R) (A B : Polynomial ℝ) :
    polyWeight R (A - B) ≤ polyWeight R A + polyWeight R B := by
  rw [polyWeight, polyWeight, polyWeight,
    ← (summable_polyWeight_term R A).tsum_add (summable_polyWeight_term R B)]
  refine (summable_polyWeight_term R (A - B)).tsum_le_tsum (fun k ↦ ?_)
    ((summable_polyWeight_term R A).add (summable_polyWeight_term R B))
  rw [Polynomial.coeff_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg hR k)

private lemma polyWeight_mul_X (R : ℝ) (P : Polynomial ℝ) :
    polyWeight R (P * Polynomial.X) = R * polyWeight R P := by
  rw [polyWeight, (summable_polyWeight_term R (P * Polynomial.X)).tsum_eq_zero_add]
  simp only [Polynomial.coeff_mul_X_zero, abs_zero, zero_mul, zero_add,
    Polynomial.coeff_mul_X]
  rw [polyWeight, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [pow_succ']
  ring

private lemma polyWeight_mul_X_pow (R : ℝ) (P : Polynomial ℝ) (m : ℕ) :
    polyWeight R (P * Polynomial.X ^ m) = R ^ m * polyWeight R P := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, polyWeight_mul_X, ih, pow_succ']
    ring

private def primePowBound (R : ℝ) (e : ℕ) : ℝ :=
  if e = 0 then 1 else if e = 1 then 0 else R ^ (e - 2) * (R + 1)

private lemma primePowBound_nonneg {R : ℝ} (hR : 0 ≤ R) (e : ℕ) :
    0 ≤ primePowBound R e := by
  rcases e with _ | _ | j
  · exact zero_le_one
  · exact le_rfl
  · change 0 ≤ R ^ j * (R + 1)
    positivity

private lemma polyWeight_mul_renyiTuranMoebiusPoly_prime_pow_le {R : ℝ} (hR : 0 ≤ R)
    (Q : Polynomial ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    polyWeight R (Q * renyiTuranMoebiusPoly (p ^ e)) ≤
      polyWeight R Q * primePowBound R e := by
  rcases e with _ | _ | j
  · simp [primePowBound, isMultiplicative_renyiTuranMoebiusPoly.map_one]
  · simp [primePowBound, renyiTuranMoebiusPoly_prime hp, polyWeight_zero]
  · change polyWeight R (Q * renyiTuranMoebiusPoly (p ^ (j + 2))) ≤
      polyWeight R Q * (R ^ j * (R + 1))
    rw [renyiTuranMoebiusPoly_prime_pow_succ_succ hp, mul_sub]
    calc polyWeight R (Q * Polynomial.X ^ (j + 1) - Q * Polynomial.X ^ j)
        ≤ polyWeight R (Q * Polynomial.X ^ (j + 1)) + polyWeight R (Q * Polynomial.X ^ j) :=
          polyWeight_sub_le hR _ _
      _ = R ^ (j + 1) * polyWeight R Q + R ^ j * polyWeight R Q := by
          rw [polyWeight_mul_X_pow, polyWeight_mul_X_pow]
      _ = polyWeight R Q * (R ^ j * (R + 1)) := by
          rw [pow_succ]
          ring

private lemma renyiTuranMoebiusPoly_prod_prime_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) :
    renyiTuranMoebiusPoly (∏ p ∈ S, p ^ e p) =
      ∏ p ∈ S, renyiTuranMoebiusPoly (p ^ e p) := by
  induction S using Finset.cons_induction with
  | empty => simp [isMultiplicative_renyiTuranMoebiusPoly.map_one]
  | cons p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_cons.mpr (Or.inr hq))
    have hcop : (p ^ e p).Coprime (∏ q ∈ s, q ^ e q) :=
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp (hs q hq)).mpr (ne_of_mem_of_not_mem hq hps).symm |>.pow _ _
    rw [Finset.prod_cons, Finset.prod_cons,
      isMultiplicative_renyiTuranMoebiusPoly.map_mul_of_coprime hcop, ih hs]

private lemma polyWeight_prod_prime_pow_le {R : ℝ} (hR : 0 ≤ R) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    polyWeight R (∏ p ∈ S, renyiTuranMoebiusPoly (p ^ e p)) ≤
      ∏ p ∈ S, primePowBound R (e p) := by
  induction S using Finset.cons_induction with
  | empty => simp [polyWeight_one]
  | cons p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_cons.mpr (Or.inr hq))
    rw [Finset.prod_cons, Finset.prod_cons, mul_comm (renyiTuranMoebiusPoly _),
      mul_comm (primePowBound _ _)]
    exact (polyWeight_mul_renyiTuranMoebiusPoly_prime_pow_le hR _ hp (e p)).trans
      (mul_le_mul_of_nonneg_right (ih hs) (primePowBound_nonneg hR (e p)))

private noncomputable def renyiTuranMajorant (R : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (∏ p ∈ n.primeFactors, primePowBound R (n.factorization p)) / (n : ℝ)

private lemma renyiTuranMajorant_nonneg {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    0 ≤ renyiTuranMajorant R n := by
  simp only [renyiTuranMajorant]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.prod_nonneg fun _ _ ↦ primePowBound_nonneg hR _) (Nat.cast_nonneg n)

private lemma polyWeight_renyiTuranMoebiusPoly_div_le {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    polyWeight R (renyiTuranMoebiusPoly n) / (n : ℝ) ≤ renyiTuranMajorant R n := by
  by_cases hn : n = 0
  · simp [hn, renyiTuranMajorant, polyWeight_zero]
  · simp only [renyiTuranMajorant, hn, ↓reduceIte]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
      Nat.prod_factorization_pow_eq_self hn
    conv_lhs => rw [← hfac]
    rw [renyiTuranMoebiusPoly_prod_prime_pow n.primeFactors
      (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)]
    exact polyWeight_prod_prime_pow_le hR n.primeFactors
      (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) n.factorization

private lemma renyiTuranMajorant_mul_of_coprime (R : ℝ) {m n : ℕ} (hcop : m.Coprime n) :
    renyiTuranMajorant R (m * n) = renyiTuranMajorant R m * renyiTuranMajorant R n := by
  by_cases hm : m = 0
  · simp [hm, renyiTuranMajorant]
  by_cases hn : n = 0
  · simp [hn, renyiTuranMajorant]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [renyiTuranMajorant, hm, hn, hmn, ↓reduceIte, hcop.primeFactors_mul,
    Nat.factorization_mul hm hn, Nat.cast_mul]
  rw [Finset.prod_union hcop.disjoint_primeFactors, div_mul_div_comm]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ n.primeFactors :=
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have hzero : n.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hn⟩)
    simp [Finsupp.add_apply, hzero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ m.primeFactors :=
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have hzero : m.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hm⟩)
    simp [Finsupp.add_apply, hzero]

private lemma renyiTuranMajorant_prime (R : ℝ) {p : ℕ} (hp : p.Prime) :
    renyiTuranMajorant R p = 0 := by
  simp [renyiTuranMajorant, hp.ne_zero, hp.primeFactors, hp.factorization_self, primePowBound]

private lemma renyiTuranMajorant_prime_pow_succ_succ (R : ℝ) {p j : ℕ} (hp : p.Prime) :
    renyiTuranMajorant R (p ^ (j + 2)) = R ^ j * (R + 1) / (p : ℝ) ^ (j + 2) := by
  have hp_ne : p ^ (j + 2) ≠ 0 := pow_ne_zero _ hp.ne_zero
  simp only [renyiTuranMajorant, hp_ne, ↓reduceIte,
    Nat.primeFactors_prime_pow (by omega : j + 2 ≠ 0) hp, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.cast_pow]
  rfl

private lemma summable_renyiTuranMajorant_prime_pow {R : ℝ} (hR0 : 0 ≤ R) (hR2 : R < 2) :
    Summable fun pk : Nat.Primes × ℕ ↦ renyiTuranMajorant R (pk.1 ^ (pk.2 + 2)) := by
  rw [summable_prod_of_nonneg (fun _ ↦ renyiTuranMajorant_nonneg hR0 _)]
  have hterm : ∀ (p : Nat.Primes) (j : ℕ),
      renyiTuranMajorant R (p.1 ^ (j + 2)) =
        ((R + 1) / (p.1 : ℝ) ^ 2) * (R / (p.1 : ℝ)) ^ j := fun p j ↦ by
    rw [renyiTuranMajorant_prime_pow_succ_succ R p.prop, div_pow, pow_add]
    have hp0 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
    field_simp [hp0]
  refine ⟨fun p ↦ ?_, ?_⟩
  · have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.prop.two_le
    have hlt : R / (p.1 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (hR2.trans_le hp2)
    exact ((summable_geometric_of_lt_one (by positivity) hlt).mul_left
      ((R + 1) / (p.1 : ℝ) ^ 2)).congr fun j ↦ (hterm p j).symm
  · have hC : 0 < 1 - R / 2 := by linarith
    have hzeta : Summable fun p : Nat.Primes ↦ ((R + 1) / (1 - R / 2)) * (1 / (p.1 : ℝ) ^ 2) :=
      ((hasSum_zeta_two.summable.comp_injective Nat.Primes.coe_nat_injective).mul_left
        ((R + 1) / (1 - R / 2))).congr fun p ↦ by simp
    refine Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ renyiTuranMajorant_nonneg hR0 _) (fun p ↦ ?_) hzeta
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.prop.two_le
    have hlt : R / (p.1 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (hR2.trans_le hp2)
    simp_rw [hterm p]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt]
    have hsub : 1 - R / 2 ≤ 1 - R / (p.1 : ℝ) := by
      have : R / (p.1 : ℝ) ≤ R / 2 :=
        div_le_div_of_nonneg_left hR0 zero_lt_two hp2
      linarith
    calc ((R + 1) / (p.1 : ℝ) ^ 2) * (1 - R / (p.1 : ℝ))⁻¹
        ≤ ((R + 1) / (p.1 : ℝ) ^ 2) * (1 - R / 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hC hsub) (by positivity)
      _ = ((R + 1) / (1 - R / 2)) * (1 / (p.1 : ℝ) ^ 2) := by ring

private lemma summable_renyiTuranMajorant {R : ℝ} (hR0 : 0 ≤ R) (hR2 : R < 2) :
    Summable (renyiTuranMajorant R) := by
  let a : ℕ → ℝ := renyiTuranMajorant R
  have ha0 : a 0 = 0 := by simp [a, renyiTuranMajorant]
  have ha1 : a 1 = 1 := by simp [a, renyiTuranMajorant]
  have hamul : ∀ {m n : ℕ}, m.Coprime n → a (m * n) = a m * a n :=
    fun hmn ↦ renyiTuranMajorant_mul_of_coprime R hmn
  have hg_shift : Summable fun pk : Nat.Primes × ℕ ↦ a (pk.1 ^ (pk.2 + 2)) :=
    summable_renyiTuranMajorant_prime_pow hR0 hR2
  have hg_slice : ∀ {p : ℕ}, p.Prime → Summable fun e : ℕ ↦ a (p ^ e) := fun {p} hp ↦
    (summable_nat_add_iff 2).mp (by
      simpa only [Nat.add_assoc] using
        ((summable_prod_of_nonneg (fun _ ↦ renyiTuranMajorant_nonneg hR0 _)).mp hg_shift).1
          (⟨p, hp⟩ : Nat.Primes))
  have hg_slice_norm : ∀ {p : ℕ}, p.Prime → Summable fun e : ℕ ↦ ‖a (p ^ e)‖ := fun {p} hp ↦
    (hg_slice hp).congr fun e ↦ (Real.norm_of_nonneg (renyiTuranMajorant_nonneg hR0 _)).symm
  let b : Nat.Primes → ℝ := fun p ↦ ∑' k : ℕ, a (p ^ (k + 2))
  have hb_sum : Summable b :=
    ((summable_prod_of_nonneg (fun _ ↦ renyiTuranMajorant_nonneg hR0 _)).mp hg_shift).2
  refine summable_of_sum_range_le (c := Real.exp (∑' p : Nat.Primes, b p))
    (fun _ ↦ renyiTuranMajorant_nonneg hR0 _) fun N ↦ ?_
  have hprod := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    ha1 hamul hg_slice_norm N
  have hfac : ∀ p ∈ N.primesBelow, ∑' e : ℕ, a (p ^ e) ≤
      Real.exp (if hp : p.Prime then b (⟨p, hp⟩ : Nat.Primes) else 0) := fun p hp ↦ by
    have hpp := Nat.prime_of_mem_primesBelow hp
    have hap : a p = 0 := renyiTuranMajorant_prime R hpp
    have hsum_e := hg_slice hpp
    have hsum_e1 : Summable fun k : ℕ ↦ a (p ^ (k + 1)) := by
      simpa only [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hsum_e
    rw [hsum_e.tsum_eq_zero_add, pow_zero, ha1, hsum_e1.tsum_eq_zero_add, pow_one,
      hap, zero_add]
    simp only [hpp, ↓reduceDIte]
    simpa only [b, add_comm (1 : ℝ)] using Real.add_one_le_exp (∑' k : ℕ, a (p ^ (k + 2)))
  let embP : {p // p ∈ N.primesBelow} ↪ Nat.Primes :=
    ⟨fun x ↦ ⟨x.1, Nat.prime_of_mem_primesBelow x.2⟩,
      fun x y h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)⟩
  have hsmooth_le : ∑' m : N.smoothNumbers, a m ≤ Real.exp (∑' p : Nat.Primes, b p) := by
    rw [hprod.2.tsum_eq]
    refine (Finset.prod_le_prod₀
      (fun _ _ ↦ tsum_nonneg fun _ ↦ renyiTuranMajorant_nonneg hR0 _) hfac).trans ?_
    rw [← Real.exp_sum]
    gcongr
    calc ∑ p ∈ N.primesBelow, (if hp : p.Prime then b (⟨p, hp⟩ : Nat.Primes) else 0)
        = ∑ x ∈ N.primesBelow.attach, b (embP x) := by
          rw [← Finset.sum_attach]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hx : x.1.Prime := Nat.prime_of_mem_primesBelow x.2
          simp only [hx, ↓reduceDIte]
          rfl
      _ = ∑ p ∈ N.primesBelow.attach.map embP, b p := (Finset.sum_map _ embP b).symm
      _ ≤ ∑' p : Nat.Primes, b p := hb_sum.sum_le_tsum _ fun _ _ ↦
          tsum_nonneg fun _ ↦ renyiTuranMajorant_nonneg hR0 _
  let emb : {m // m ∈ (Finset.range N).erase 0} ↪ N.smoothNumbers :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1, fun p hp ↦
        (Nat.le_of_mem_primeFactorsList hp).trans_lt
          (Finset.mem_range.mp (Finset.mem_erase.mp x.2).2)⟩,
      fun x y h ↦ Subtype.ext (congrArg (fun z : N.smoothNumbers ↦ z.1) h)⟩
  have hsum_erase : ∑ m ∈ Finset.range N, a m = ∑ m ∈ (Finset.range N).erase 0, a m := by
    by_cases h0 : 0 ∈ Finset.range N
    · rw [← Finset.add_sum_erase (Finset.range N) a h0, ha0, zero_add]
    · rw [Finset.erase_eq_of_notMem h0]
  have hsmooth_sum : Summable fun m : N.smoothNumbers ↦ a m :=
    hprod.1.congr fun m ↦ Real.norm_of_nonneg (renyiTuranMajorant_nonneg hR0 _)
  calc ∑ m ∈ Finset.range N, a m = ∑ m ∈ (Finset.range N).erase 0, a m := hsum_erase
    _ = ∑ x ∈ ((Finset.range N).erase 0).attach, (fun z : N.smoothNumbers ↦ a z.1) (emb x) := by
        rw [← Finset.sum_attach]
        rfl
    _ = ∑ y ∈ ((Finset.range N).erase 0).attach.map emb, a y.1 :=
        (Finset.sum_map _ emb (fun z : N.smoothNumbers ↦ a z.1)).symm
    _ ≤ ∑' m : N.smoothNumbers, a m :=
        hsmooth_sum.sum_le_tsum _ (fun _ _ ↦ renyiTuranMajorant_nonneg hR0 _)
    _ ≤ Real.exp (∑' p : Nat.Primes, b p) := hsmooth_le

private lemma summable_polyWeight_renyiTuranMoebiusPoly_div {R : ℝ} (hR0 : 0 ≤ R) (hR2 : R < 2) :
    Summable fun n : ℕ ↦ polyWeight R (renyiTuranMoebiusPoly n) / (n : ℝ) :=
  Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg (polyWeight_nonneg hR0 _) (Nat.cast_nonneg n))
    (polyWeight_renyiTuranMoebiusPoly_div_le hR0)
    (summable_renyiTuranMajorant hR0 hR2)

/-- For every $k \in \mathbb{N}$, the Möbius series $\sum_{n=1}^\infty |a_k(n)| / n$ for the
$k$-th Rényi–Turán level set is absolutely convergent. -/
theorem summable_abs_renyiTuranMoebiusCoeff_div (k : ℕ) :
    Summable fun n : ℕ ↦ |renyiTuranMoebiusCoeff k n| / (n : ℝ) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_polyWeight_renyiTuranMoebiusPoly_div zero_le_one one_lt_two)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  simpa only [coeff_renyiTuranMoebiusPoly, one_pow, mul_one] using
    coeff_mul_pow_le_polyWeight zero_le_one (renyiTuranMoebiusPoly n) k

/-- If an arithmetic function $f : \text{ArithmeticFunction } \mathbb{R}$ has an absolutely
convergent weighted Möbius transform $\sum_{d=1}^\infty |(f * \mu)(d)| / d < \infty$, then
$\lim_{x \to \infty} \frac{1}{x} \sum_{1 \le n \le x} f(n) = \sum_{d=1}^\infty (f * \mu)(d) / d$. -/
theorem tendsto_sum_div_of_summable_moebius_div (f : ArithmeticFunction ℝ)
    (hbound : Summable fun d : ℕ ↦ |(f * (μ : ArithmeticFunction ℝ)) d| / (d : ℝ)) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / x) atTop
      (𝓝 (∑' d : ℕ, (f * (μ : ArithmeticFunction ℝ)) d / (d : ℝ))) := by
  let g : ArithmeticFunction ℝ := f * (μ : ArithmeticFunction ℝ)
  let F : ℝ → ℕ → ℝ := fun x d ↦
    if 1 ≤ d ∧ d ≤ ⌊x⌋₊ then (g d / (d : ℝ)) * (((d * (⌊x⌋₊ / d) : ℕ) : ℝ) / x) else 0
  have hF_lim : ∀ d : ℕ, Tendsto (fun x : ℝ ↦ F x d) atTop (𝓝 (g d / (d : ℝ))) := fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [F]
    · have hweight : Tendsto (fun x : ℝ ↦ ((d * (⌊x⌋₊ / d) : ℕ) : ℝ) / x) atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun x : ℝ ↦ 1 - (d : ℝ) / x) (h := fun _ : ℝ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
        · have hd : Tendsto (fun x : ℝ ↦ (d : ℝ) / x) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop fun _ hs ↦ hs
          simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hdiv : ⌊x⌋₊ = d * (⌊x⌋₊ / d) + ⌊x⌋₊ % d := (Nat.div_add_mod ⌊x⌋₊ d).symm
          have hmod : ⌊x⌋₊ % d ≤ d - 1 :=
            Nat.le_pred_of_lt (Nat.mod_lt ⌊x⌋₊ (Nat.pos_of_ne_zero hd0))
          have hfloor : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
          have h1 : (⌊x⌋₊ : ℝ) ≤ ((d * (⌊x⌋₊ / d) : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : ⌊x⌋₊ ≤ d * (⌊x⌋₊ / d) + (d - 1))
          have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.pos_of_ne_zero hd0), Nat.cast_one]
          rw [le_div_iff₀ hx, sub_mul, one_mul, div_mul_cancel₀ _ hx.ne']
          linarith
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          exact (div_le_one hx).mpr
            ((Nat.cast_le.mpr (Nat.mul_div_le ⌊x⌋₊ d)).trans (Nat.floor_le hx.le))
      have hweightR : Tendsto (fun x : ℝ ↦
          (g d / (d : ℝ)) * (((d * (⌊x⌋₊ / d) : ℕ) : ℝ) / x))
          atTop (𝓝 (g d / (d : ℝ))) := by
        simpa only [mul_one] using hweight.const_mul (g d / (d : ℝ))
      refine hweightR.congr' ((eventually_ge_atTop (max (d : ℝ) 1)).mono fun x hx ↦ ?_)
      simp only [F, Nat.one_le_iff_ne_zero.mpr hd0, Nat.le_floor ((le_max_left _ _).trans hx),
        and_self, ↓reduceIte]
  have hF_bound : ∀ᶠ x in atTop, ∀ d : ℕ, ‖F x d‖ ≤ |g d| / (d : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx d
    simp only [F]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast,
        abs_of_nonneg (by positivity : 0 ≤ ((d * (⌊x⌋₊ / d) : ℕ) : ℝ) / x)]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hx).mpr
        ((Nat.cast_le.mpr (Nat.mul_div_le ⌊x⌋₊ d)).trans (Nat.floor_le hx.le)))
    · rw [norm_zero]
      positivity
  refine (tendsto_tsum_of_dominated_convergence hbound hF_lim hF_bound).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  have htsum : ∑' d : ℕ, F x d = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
      (g d / (d : ℝ)) * (((d * (⌊x⌋₊ / d) : ℕ) : ℝ) / x) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
    · exact Finset.sum_congr rfl fun d hd ↦ by simp [F, Finset.mem_Icc.mp hd]
    · intro d hd
      rw [Finset.mem_Icc] at hd
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hd
  have hIcc : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hconv : f = g * (ζ : ArithmeticFunction ℝ) := by
    dsimp only [g]
    rw [mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  have hdir : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, g d * ((⌊x⌋₊ / d : ℕ) : ℝ) := by
    rw [hIcc]
    conv_lhs => rw [hconv]
    simpa only [ArithmeticFunction.natCoe_apply] using
      ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum g ⌊x⌋₊
  dsimp only
  rw [htsum, hdir, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_ge : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx0 : x ≠ 0 := hx.ne'
  rw [Nat.cast_mul]
  field_simp [hd0, hx0]

/-- **Theorem 1 (part 1: continuous counting limit, `main.tex:72-75`)**:
For every $k \in \mathbb{N}$, the proportion of integers $1 \le y \le x$ with
$\Delta(y) = k$ converges to `renyiTuranDensity k` as $x \to \infty$. -/
theorem tendsto_count_renyiTuranDelta_div (k : ℕ) :
    Tendsto
      (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter fun y ↦ renyiTuranDelta y = k).card : ℝ) / x)
      atTop (𝓝 (renyiTuranDensity k)) := by
  rw [renyiTuranDensity_def]
  refine (tendsto_sum_div_of_summable_moebius_div (renyiTuranIndicator k)
    (summable_abs_renyiTuranMoebiusCoeff_div k)).congr fun x ↦ ?_
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy_ge : 1 ≤ y := (Finset.mem_Icc.mp hy).1
  have hy0 : y ≠ 0 := by omega
  rw [renyiTuranIndicator_apply hy0]
  by_cases hΔ : renyiTuranDelta y = k
  · simp [hΔ]
  · simp [hΔ]

/-- **Theorem 1 (part 1: natural asymptotic density, `main.tex:72-75`)**:
For every $k \in \mathbb{N}$, the level set $\{y \in \mathbb{N} \mid 1 \le y \wedge \Delta(y) = k\}$
has natural asymptotic density `renyiTuranDensity k`. -/
theorem hasAsymptoticDensity_renyiTuranDelta (k : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity
      {y : ℕ | 1 ≤ y ∧ renyiTuranDelta y = k} (renyiTuranDensity k) :=
  hasAsymptoticDensity_of_tendsto_card_Icc_div (fun y ↦ renyiTuranDelta y = k)
    (tendsto_count_renyiTuranDelta_div k)

private noncomputable def renyiTuranZFun (z : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else z ^ renyiTuranDelta n, by simp⟩

private lemma isMultiplicative_renyiTuranZFun (z : ℂ) :
    (renyiTuranZFun z).IsMultiplicative := by
  refine ⟨by simp [renyiTuranZFun], fun {m n} hcop ↦ ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp [renyiTuranZFun, hm, hn, hmn, renyiTuranDelta_mul_of_coprime hm hn hcop, pow_add]

private lemma tsum_renyiTuranMoebiusCoeff_mul_pow (z : ℂ) (n : ℕ) :
    ∑' k : ℕ, (renyiTuranMoebiusCoeff k n : ℂ) * z ^ k =
      (renyiTuranZFun z * (μ : ArithmeticFunction ℂ)) n := by
  let S : Finset ℕ := n.divisorsAntidiagonal.image fun x ↦ renyiTuranDelta x.1
  have hzero : ∀ k ∉ S, (renyiTuranMoebiusCoeff k n : ℂ) * z ^ k = 0 := fun k hk ↦ by
    have hcoeff0 : renyiTuranMoebiusCoeff k n = 0 := by
      simp only [renyiTuranMoebiusCoeff, ArithmeticFunction.mul_apply,
        ArithmeticFunction.intCoe_apply]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : renyiTuranDelta x.1 ≠ k := fun heq ↦
        hk (Finset.mem_image.mpr ⟨x, hx, heq⟩)
      simp [renyiTuranIndicator, hne]
    simp [hcoeff0]
  rw [tsum_eq_sum hzero]
  simp only [renyiTuranMoebiusCoeff, renyiTuranZFun, ArithmeticFunction.mul_apply,
    ArithmeticFunction.intCoe_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx1 : x.1 ≠ 0 := by
    rintro h0
    have hmul := Nat.mem_divisorsAntidiagonal.mp hx
    rw [h0, zero_mul] at hmul
    exact hmul.2 hmul.1.symm
  have hmem : renyiTuranDelta x.1 ∈ S := Finset.mem_image_of_mem _ hx
  have hterm : ∀ k ∈ S,
      (renyiTuranIndicator k x.1 : ℂ) * (μ x.2 : ℂ) * z ^ k =
        if k = renyiTuranDelta x.1 then z ^ renyiTuranDelta x.1 * (μ x.2 : ℂ) else 0 := by
    intro k _
    rw [renyiTuranIndicator_apply hx1]
    by_cases hk : renyiTuranDelta x.1 = k
    · subst hk
      simp [mul_comm]
    · have hk' : k ≠ renyiTuranDelta x.1 := Ne.symm hk
      simp [hk, hk']
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S (renyiTuranDelta x.1)]
  simp [hx1, hmem]

private lemma summable_renyiTuranZFun_prime_pow {z : ℂ} (hz : ‖z‖ < 2) :
    Summable fun pk : Nat.Primes × ℕ ↦
      ‖renyiTuranZFun z (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ⟨p, j⟩ ↦ ?_)
    (summable_renyiTuranMajorant_prime_pow (norm_nonneg z) hz)
  have hp_ne : (p : ℕ) ^ (j + 2) ≠ 0 := pow_ne_zero _ p.prop.ne_zero
  have hj2 : j + 2 - 1 = j + 1 := by omega
  simp only [renyiTuranZFun, ArithmeticFunction.coe_mk, hp_ne, ↓reduceIte,
    renyiTuranDelta_prime_pow p.prop (by omega : 1 ≤ j + 2), hj2, norm_pow,
    renyiTuranMajorant_prime_pow_succ_succ ‖z‖ p.prop]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [pow_succ]
  nlinarith [pow_nonneg (norm_nonneg z) j]

private lemma renyiTuran_eulerFactor_eq {z : ℂ} (hz : ‖z‖ < 2) (p : Nat.Primes) :
    1 + (renyiTuranZFun z p - 1) / (p : ℂ) +
        ∑' j : ℕ,
          (renyiTuranZFun z (p ^ (j + 2)) - renyiTuranZFun z (p ^ (j + 1))) /
            (p : ℂ) ^ (j + 2) =
      (1 - 1 / (p : ℂ)) * (1 + 1 / ((p : ℂ) - z)) := by
  have hp_prime : (p : ℕ).Prime := p.prop
  have hfp : renyiTuranZFun z p = 1 := by
    simp [renyiTuranZFun, hp_prime.ne_zero, renyiTuranDelta_prime hp_prime]
  have hterm : ∀ j : ℕ,
      (renyiTuranZFun z (p ^ (j + 2)) - renyiTuranZFun z (p ^ (j + 1))) /
          (p : ℂ) ^ (j + 2) =
        ((z - 1) / (p : ℂ) ^ 2) * (z / (p : ℂ)) ^ j := fun j ↦ by
    have h1 : (p : ℕ) ^ (j + 1) ≠ 0 := pow_ne_zero _ hp_prime.ne_zero
    have h2 : (p : ℕ) ^ (j + 2) ≠ 0 := pow_ne_zero _ hp_prime.ne_zero
    have hj1 : j + 1 - 1 = j := by omega
    have hj2 : j + 2 - 1 = j + 1 := by omega
    simp only [renyiTuranZFun, ArithmeticFunction.coe_mk, h1, h2, ↓reduceIte,
      renyiTuranDelta_prime_pow hp_prime (by omega : 1 ≤ j + 1),
      renyiTuranDelta_prime_pow hp_prime (by omega : 1 ≤ j + 2), hj1, hj2]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    rw [div_pow, pow_add, pow_succ]
    field_simp [hp0]
    ring
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hnorm_lt : ‖z / (p : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_natCast]
    exact (div_lt_one (by positivity)).mpr (hz.trans_le hp2)
  rw [hfp, sub_self, zero_div, add_zero]
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_lt]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hpz : (p : ℂ) - z ≠ 0 := by
    intro hsub
    have hpeq : (p : ℂ) = z := sub_eq_zero.mp hsub
    have hnorm : (p : ℝ) = ‖z‖ := by
      simpa [Complex.norm_natCast] using congrArg norm hpeq
    linarith
  have h1z : 1 - z / (p : ℂ) ≠ 0 := by
    intro h0
    apply hpz
    have hmul : (1 - z / (p : ℂ)) * (p : ℂ) = 0 * (p : ℂ) := congrArg (· * (p : ℂ)) h0
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hp0, zero_mul] at hmul
    exact hmul
  field_simp [hp0, hpz, h1z]
  ring

/-- For every $z \in \mathbb{C}$ with $\|z\| < 2$, the generating series $\sum_{k=0}^\infty d_k z^k$
of the Rényi–Turán densities is absolutely convergent. -/
theorem summable_norm_renyiTuranDensity_mul_pow {z : ℂ} (hz : ‖z‖ < 2) :
    Summable fun k : ℕ ↦ ‖(renyiTuranDensity k : ℂ) * z ^ k‖ := by
  let H : ℕ × ℕ → ℝ := fun kn ↦
    (|(renyiTuranMoebiusPoly kn.2).coeff kn.1| * ‖z‖ ^ kn.1) / (kn.2 : ℝ)
  have hH_swap : Summable fun nk : ℕ × ℕ ↦ H nk.swap := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun n ↦ ?_, ?_⟩
    · exact (summable_polyWeight_term ‖z‖ (renyiTuranMoebiusPoly n)).div_const (n : ℝ)
    · refine (summable_polyWeight_renyiTuranMoebiusPoly_div (norm_nonneg z) hz).congr fun n ↦ ?_
      dsimp only [H, Prod.swap]
      rw [tsum_div_const, polyWeight]
  have hH : Summable H := by
    simpa only [Function.comp_def, Prod.swap_swap] using
      hH_swap.comp_injective Prod.swap_injective
  have hmajor : Summable fun k : ℕ ↦ ∑' n : ℕ, H (k, n) :=
    ((summable_prod_of_nonneg (fun _ ↦ by positivity)).mp hH).2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmajor
  have h1 : ‖(renyiTuranDensity k : ℂ) * z ^ k‖ = |renyiTuranDensity k| * ‖z‖ ^ k := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  rw [h1, renyiTuranDensity_def]
  have hs := summable_abs_renyiTuranMoebiusCoeff_div k
  have hs_norm : Summable fun n : ℕ ↦ ‖renyiTuranMoebiusCoeff k n / (n : ℝ)‖ :=
    hs.congr fun n ↦ by simp [Real.norm_eq_abs]
  have habs : |∑' n : ℕ, renyiTuranMoebiusCoeff k n / (n : ℝ)| ≤
      ∑' n : ℕ, |renyiTuranMoebiusCoeff k n| / (n : ℝ) := by
    have hnorm_le := norm_tsum_le_tsum_norm hs_norm
    simpa only [Real.norm_eq_abs, abs_div, Nat.abs_cast] using hnorm_le
  calc |∑' n : ℕ, renyiTuranMoebiusCoeff k n / (n : ℝ)| * ‖z‖ ^ k
      ≤ (∑' n : ℕ, |renyiTuranMoebiusCoeff k n| / (n : ℝ)) * ‖z‖ ^ k :=
        mul_le_mul_of_nonneg_right habs (pow_nonneg (norm_nonneg z) k)
    _ = ∑' n : ℕ, H (k, n) := by
        rw [← tsum_mul_right]
        refine tsum_congr fun n ↦ ?_
        dsimp only [H]
        rw [coeff_renyiTuranMoebiusPoly, div_mul_eq_mul_div]

/-- For every $z \in \mathbb{C}$ with $\|z\| < 2$, the Rényi–Turán Euler product
$\prod_p (1 - 1/p)(1 + 1/(p - z))$ is unconditionally multipliable. -/
theorem multipliable_renyiTuran_eulerFactor {z : ℂ} (hz : ‖z‖ < 2) :
    Multipliable fun p : Nat.Primes ↦ (1 - 1 / (p : ℂ)) * (1 + 1 / ((p : ℂ) - z)) := by
  have hp1 : Summable fun p : Nat.Primes ↦ ‖renyiTuranZFun z p - 1‖ / (p : ℝ) :=
    summable_zero.congr fun p ↦ by
      simp [renyiTuranZFun, p.prop.ne_zero, renyiTuranDelta_prime p.prop]
  have hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖renyiTuranZFun z (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2) :=
    summable_renyiTuranZFun_prime_pow hz
  obtain ⟨M, _, hM2⟩ :=
    (isMultiplicative_renyiTuranZFun z).hasMeanValue_eulerProduct_hasProd hp1 hp2
  exact ⟨M, hM2.congr_fun fun p ↦ (renyiTuran_eulerFactor_eq hz p).symm⟩

/-- **Theorem 1 (part 2: Rényi–Turán generating function identity, `main.tex:75-78`, Eq. (1))**:
For every $z \in \mathbb{C}$ with $\|z\| < 2$, the generating series $\sum_{k=0}^\infty d_k z^k$
of the Rényi–Turán natural densities $d_k$ is absolutely convergent and satisfies
$$\sum_{k=0}^\infty d_k z^k =
  \prod_p \left(1 - \frac{1}{p}\right)\left(1 + \frac{1}{p - z}\right).$$ -/
theorem tsum_renyiTuranDensity_mul_pow_eq_tprod {z : ℂ} (hz : ‖z‖ < 2) :
    ∑' k : ℕ, (renyiTuranDensity k : ℂ) * z ^ k =
      ∏' p : Nat.Primes, ((1 - 1 / (p : ℂ)) * (1 + 1 / ((p : ℂ) - z))) := by
  let G : ℕ → ℕ → ℂ := fun n k ↦ (renyiTuranMoebiusCoeff k n : ℂ) * z ^ k / (n : ℂ)
  have hG_norm : ∀ n k : ℕ,
      ‖G n k‖ = (|(renyiTuranMoebiusPoly n).coeff k| * ‖z‖ ^ k) / (n : ℝ) := fun n k ↦ by
    simp [G, coeff_renyiTuranMoebiusPoly]
  have hG_summable_norm : Summable (Function.uncurry G) := by
    refine Summable.of_norm ?_
    change Summable fun nk : ℕ × ℕ ↦ ‖G nk.1 nk.2‖
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun n ↦ ?_, ?_⟩
    · simp_rw [hG_norm]
      exact (summable_polyWeight_term ‖z‖ (renyiTuranMoebiusPoly n)).div_const (n : ℝ)
    · refine (summable_polyWeight_renyiTuranMoebiusPoly_div (norm_nonneg z) hz).congr fun n ↦ ?_
      simp_rw [hG_norm]
      rw [tsum_div_const, polyWeight]
  have hcomm : (∑' k : ℕ, ∑' n : ℕ, G n k) = ∑' n : ℕ, ∑' k : ℕ, G n k :=
    hG_summable_norm.tsum_comm
  have hlhs : (∑' k : ℕ, ∑' n : ℕ, G n k) =
      ∑' k : ℕ, (renyiTuranDensity k : ℂ) * z ^ k := by
    refine tsum_congr fun k ↦ ?_
    rw [renyiTuranDensity_def, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    simp only [G, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  have hrhs : (∑' n : ℕ, ∑' k : ℕ, G n k) =
      ∑' n : ℕ, (renyiTuranZFun z * (μ : ArithmeticFunction ℂ)) n / (n : ℂ) := by
    refine tsum_congr fun n ↦ ?_
    simp_rw [G]
    rw [tsum_div_const, tsum_renyiTuranMoebiusCoeff_mul_pow]
  have hp1 : Summable fun p : Nat.Primes ↦ ‖renyiTuranZFun z p - 1‖ / (p : ℝ) :=
    summable_zero.congr fun p ↦ by
      simp [renyiTuranZFun, p.prop.ne_zero, renyiTuranDelta_prime p.prop]
  have hp2 : Summable fun pk : Nat.Primes × ℕ ↦
      ‖renyiTuranZFun z (pk.1 ^ (pk.2 + 2))‖ / (pk.1 : ℝ) ^ (pk.2 + 2) :=
    summable_renyiTuranZFun_prime_pow hz
  have hmult := isMultiplicative_renyiTuranZFun z
  obtain ⟨M, hM1, hM2⟩ := hmult.hasMeanValue_eulerProduct_hasProd hp1 hp2
  have hM_eq : M = ∑' n : ℕ, (renyiTuranZFun z * (μ : ArithmeticFunction ℂ)) n / (n : ℂ) :=
    hM1.unique (hmult.hasMeanValue_tsum_moebius_div hp1 hp2)
  have hprod : HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℂ)) * (1 + 1 / ((p : ℂ) - z))) M :=
    hM2.congr_fun fun p ↦ (renyiTuran_eulerFactor_eq hz p).symm
  rw [← hlhs, hcomm, hrhs, ← hM_eq, hprod.tprod_eq]

/-- **Theorem 1 (`HasSum` / `HasProd` form, `main.tex:75-78`, Eq. (1))**:
For every $z \in \mathbb{C}$ with $\|z\| < 2$, the generating series $\sum_{k=0}^\infty d_k z^k$
and the Euler product $\prod_p (1 - 1/p)(1 + 1/(p - z))$ both converge unconditionally (`HasSum`
and `HasProd`) to the same complex limit. -/
theorem exists_hasSum_and_hasProd_renyiTuranDensity {z : ℂ} (hz : ‖z‖ < 2) :
    ∃ M : ℂ,
      Summable (fun k : ℕ ↦ ‖(renyiTuranDensity k : ℂ) * z ^ k‖) ∧
      HasSum (fun k : ℕ ↦ (renyiTuranDensity k : ℂ) * z ^ k) M ∧
      HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℂ)) * (1 + 1 / ((p : ℂ) - z))) M := by
  have hsum := summable_norm_renyiTuranDensity_mul_pow hz
  obtain ⟨M, hprod⟩ := multipliable_renyiTuran_eulerFactor hz
  have heq : ∑' k : ℕ, (renyiTuranDensity k : ℂ) * z ^ k = M := by
    rw [tsum_renyiTuranDensity_mul_pow_eq_tprod hz, hprod.tprod_eq]
  refine ⟨M, hsum, ?_, hprod⟩
  rw [← heq]
  exact hsum.of_norm.hasSum

/-- **Theorem 1 (full combined statement with explicit $\Delta : \mathbb{N} \to \mathbb{N}$
binders, `main.tex:72-79`, Eq. (1))**:
Let $\Delta : \mathbb{N} \to \mathbb{N}$ satisfy $\Delta(1) = 0$ and
$\Delta(u) = \sum_{p \mid u} (v_p(u) - 1)$ for every integer $u > 1$. Then for every
$k \in \mathbb{N}$, the level set $\{y \in \mathbb{N} \mid 1 \le y \wedge \Delta(y) = k\}$ has
natural asymptotic density $d_k = \text{renyiTuranDensity } k$, and for all $z \in \mathbb{C}$
with $\|z\| < 2$,
$$\sum_{k=0}^\infty d_k z^k =
  \prod_p \left(1 - \frac{1}{p}\right)\left(1 + \frac{1}{p - z}\right).$$ -/
theorem renyiTuran_theorem {Δ : ℕ → ℕ} (hΔ1 : Δ 1 = 0)
    (hΔ : ∀ u : ℕ, 1 < u → Δ u = renyiTuranDelta u) :
    (∀ k : ℕ,
      ProbabilityTheory.HasAsymptoticDensity
        {y : ℕ | 1 ≤ y ∧ Δ y = k} (renyiTuranDensity k) ∧
      Tendsto
        (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter fun y ↦ Δ y = k).card : ℝ) / x)
        atTop (𝓝 (renyiTuranDensity k))) ∧
    ∀ z : ℂ, ‖z‖ < 2 →
      ∑' k : ℕ, (renyiTuranDensity k : ℂ) * z ^ k =
        ∏' p : Nat.Primes, ((1 - 1 / (p : ℂ)) * (1 + 1 / ((p : ℂ) - z))) := by
  have hΔ_eq : ∀ y : ℕ, 1 ≤ y → Δ y = renyiTuranDelta y := fun y hy ↦ by
    rcases eq_or_ne y 1 with rfl | hy1
    · simp [hΔ1]
    · exact hΔ y (by omega)
  refine ⟨fun k ↦ ?_, fun z hz ↦ tsum_renyiTuranDensity_mul_pow_eq_tprod hz⟩
  have hset : {y : ℕ | 1 ≤ y ∧ Δ y = k} = {y : ℕ | 1 ≤ y ∧ renyiTuranDelta y = k} := by
    ext y
    simp only [Set.mem_ofPred]
    exact and_congr_right fun hy ↦ by rw [hΔ_eq y hy]
  refine ⟨hset ▸ hasAsymptoticDensity_renyiTuranDelta k, ?_⟩
  refine (tendsto_count_renyiTuranDelta_div k).congr fun x ↦ ?_
  congr 3
  refine Finset.filter_congr fun y hy ↦ ?_
  rw [hΔ_eq y (Finset.mem_Icc.mp hy).1]

/-! ### Squarefree Density Remark (`main.tex:80`, $z = 0$ Specialization) -/

/-- **Squarefree remark ($6 / \pi^2$ evaluation, `main.tex:80`)**:
The natural density $d_0$ of the set of positive integers $y$ with $\Delta(y) = 0$ (the
squarefree integers) equals $6 / \pi^2$. -/
theorem renyiTuranDensity_zero_eq_six_div_pi_sq :
    renyiTuranDensity 0 = 6 / Real.pi ^ 2 := by
  have hmean0 : ArithmeticFunction.HasMeanValue
      (fun n : ℕ ↦ if Squarefree n then (1 : ℂ) else 0) (renyiTuranDensity 0 : ℂ) := by
    have h1 := (tendsto_card_filter_Icc_div_iff_hasMeanValue
      (fun y ↦ renyiTuranDelta y = 0) (renyiTuranDensity 0)).mp
      (tendsto_count_renyiTuranDelta_div 0)
    refine h1.congr_of_pos fun n hn ↦ ?_
    simp [renyiTuranDelta_eq_zero_iff_squarefree hn]
  have hd0_pi : (renyiTuranDensity 0 : ℂ) = 6 / (Real.pi : ℂ) ^ 2 :=
    hmean0.unique ArithmeticFunction.hasMeanValue_squarefreeIndicator
  exact_mod_cast hd0_pi

/-- **Squarefree remark (Euler product form, `main.tex:80`)**:
Setting $z = 0$ in the Rényi–Turán Theorem yields the Euler product
$$d_0 = \prod_p \left(1 - \frac{1}{p^2}\right)$$
for the natural density of squarefree integers ($\Delta(y) = 0$). -/
theorem renyiTuranDensity_zero_eq_tprod :
    renyiTuranDensity 0 = ∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ 2) := by
  let hsq : ArithmeticFunction ℝ := ⟨fun n ↦ (μ n : ℝ) / (n : ℝ) ^ 2, by simp⟩
  have hsq_mult : hsq.IsMultiplicative := ⟨by simp [hsq], fun {m n} hmn ↦ by
    simp only [hsq, ArithmeticFunction.coe_mk,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn,
      Int.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]⟩
  have hsq_norm : Summable fun n : ℕ ↦ ‖hsq n‖ :=
    ArithmeticFunction.summable_norm_moebius_div_sq.congr fun n ↦ by simp [hsq]
  have hfactor : ∀ p : Nat.Primes, ∑' e : ℕ, hsq (p ^ e) = 1 - 1 / (p : ℝ) ^ 2 := fun p ↦ by
    have hsum_e : Summable fun e : ℕ ↦ hsq (p ^ e) :=
      hsq_norm.of_norm.comp_injective (Nat.pow_right_injective p.prop.one_lt)
    have hsum_e1 : Summable fun k : ℕ ↦ hsq (p ^ (k + 1)) := by
      simpa only [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hsum_e
    rw [hsum_e.tsum_eq_zero_add, pow_zero, hsq_mult.map_one, hsum_e1.tsum_eq_zero_add, pow_one,
      tsum_congr fun k ↦ show hsq (p ^ (k + 2)) = 0 by
        simp [hsq, ArithmeticFunction.moebius_apply_prime_pow p.prop (by omega : k + 2 ≠ 0),
          show k + 2 ≠ 1 by omega], tsum_zero, add_zero]
    simp [hsq, ArithmeticFunction.moebius_apply_prime p.prop, sub_eq_add_neg, neg_div]
  have hprod_eq : (∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ 2)) = 6 / Real.pi ^ 2 := by
    calc (∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ 2))
        = ∏' p : Nat.Primes, ∑' e : ℕ, hsq (p ^ e) := tprod_congr fun p ↦ (hfactor p).symm
      _ = ∑' n : ℕ, hsq n := hsq_mult.eulerProduct_tprod hsq_norm
      _ = 6 / Real.pi ^ 2 := ArithmeticFunction.tsum_moebius_div_sq
  rw [renyiTuranDensity_zero_eq_six_div_pi_sq, hprod_eq]

end Papers.arxiv_2011_13617
