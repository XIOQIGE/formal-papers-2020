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

public import PaperLib.NumberTheory.ArithmeticFunction.WintnerMeanValue
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Definitions and Basic Properties for `arXiv:2011.13617`

This module formalizes the core arithmetic functions, counting functions, interval-exponent
structures, and Dirichlet generating series from Dmitry I. Khomovsky,
*On natural densities of sets of some type integers* (`arXiv:2011.13617v1`).

## Main declarations

- `Papers.arxiv_2011_13617.renyiTuranDelta`: the Rényi–Turán prime-exponent excess function
  $\Delta(u) = \sum_{i=1}^r (\alpha_i - 1)$ for $u = \prod_{i=1}^r p_i^{\alpha_i} > 1$ with
  $\Delta(1) = 0$ (Theorem 1, `main.tex:72-74`).
- `Papers.arxiv_2011_13617.exponentSum`: the additive prime-exponent function
  $g(u) = \sum_{i=1}^r h(\alpha_i)$ for $u = \prod_{i=1}^r p_i^{\alpha_i} > 1$ with $g(1) = 0$
  (Corollary 1 and Theorem 3, `main.tex:88-90, 103`).
- `Papers.arxiv_2011_13617.primeExponentSum`: the generalized prime-exponent function
  $g(u) = \sum_{i=1}^r h(\alpha_i, p_i)$ for $u = \prod_{i=1}^r p_i^{\alpha_i} > 1$ with
  $g(1) = 0$ (Theorem 4, `main.tex:135-137`).
- `Papers.arxiv_2011_13617.exponentIndicator`: the indicator $h(\alpha) = 0$ if $\alpha \in I$,
  else $1$, for an exponent set $I \subseteq \mathbb{N}$ (`main.tex:103`).
- `Papers.arxiv_2011_13617.countExponentSet`: the counting function $Q(x; I)$ of integers
  $1 \le m \le x$ all of whose prime-factorization exponents lie in $I$ (`main.tex:64, 99`).
- `Papers.arxiv_2011_13617.countZeroPrimeExponentSum`: the counting function $Q(x; h)$ of
  integers $1 \le n \le x$ with `primeExponentSum h n = 0` (`main.tex:137`).
- `Papers.arxiv_2011_13617.intervalUnion`, `Papers.arxiv_2011_13617.IsOrderedIntervalSeq`:
  the union $\bigcup_{j=1}^n [a_j, b_j]$ and ordering hypothesis
  $a_0 = b_0 = 0 < a_1 \le b_1 < a_2 \le b_2 < \dots \le b_n$ (`main.tex:63, 98`).
- `Papers.arxiv_2011_13617.dirichletGenTerm`, `Papers.arxiv_2011_13617.dirichletGenSeries`:
  the multiplicative arithmetic term $z^{g(n)} / n^s$ and Dirichlet series
  $\delta(s, z) = \sum_{n=1}^\infty z^{g(n)} / n^s$ (`main.tex:89-90, 105, 143`).
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2011_13617

/-! ### Section 1 & 2 Additive Prime-Exponent Functions -/

private lemma factorization_eq_zero_of_notMem {n p : ℕ} (hnot : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · by_cases hp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hnot (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩)
    · exact Nat.factorization_eq_zero_of_not_prime n hp

/-- The generalized prime-dependent exponent sum $g(u) = \sum_{p \mid u} h(v_p(u), p)$ with
$g(1) = 0$ (Theorem 4, `main.tex:135-137`). -/
def primeExponentSum (h : ℕ → ℕ → ℕ) (u : ℕ) : ℕ :=
  ∑ p ∈ u.primeFactors, h (u.factorization p) p

/-- Definitional expansion of `primeExponentSum`. -/
theorem primeExponentSum_def (h : ℕ → ℕ → ℕ) (u : ℕ) :
    primeExponentSum h u = ∑ p ∈ u.primeFactors, h (u.factorization p) p := by rfl

@[simp]
theorem primeExponentSum_zero (h : ℕ → ℕ → ℕ) : primeExponentSum h 0 = 0 := by
  simp [primeExponentSum]

@[simp]
theorem primeExponentSum_one (h : ℕ → ℕ → ℕ) : primeExponentSum h 1 = 0 := by
  simp [primeExponentSum]

theorem primeExponentSum_prime (h : ℕ → ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    primeExponentSum h p = h 1 p := by
  simp [primeExponentSum, hp.primeFactors, hp.factorization_self]

theorem primeExponentSum_prime_pow (h : ℕ → ℕ → ℕ) {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    primeExponentSum h (p ^ α) = h α p := by
  have hα0 : α ≠ 0 := by omega
  simp [primeExponentSum, Nat.primeFactors_prime_pow hα0 hp, hp.factorization_pow]

theorem primeExponentSum_mul_of_coprime (h : ℕ → ℕ → ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : m.Coprime n) :
    primeExponentSum h (m * n) = primeExponentSum h m + primeExponentSum h n := by
  simp only [primeExponentSum, hcop.primeFactors_mul]
  rw [Finset.sum_union hcop.disjoint_primeFactors, Nat.factorization_mul hm hn]
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ n.primeFactors :=
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    simp [Finsupp.add_apply, factorization_eq_zero_of_notMem hnot]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hnot : p ∉ m.primeFactors :=
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    simp [Finsupp.add_apply, factorization_eq_zero_of_notMem hnot]

theorem primeExponentSum_eq_zero_iff (h : ℕ → ℕ → ℕ) (u : ℕ) :
    primeExponentSum h u = 0 ↔ ∀ p ∈ u.primeFactors, h (u.factorization p) p = 0 :=
  Finset.sum_eq_zero_iff

/-- The additive prime-exponent function $g(u) = \sum_{p \mid u} h(v_p(u))$ with $g(1) = 0$
(Corollary 1 and Theorem 3, `main.tex:88-90, 103`). -/
def exponentSum (h : ℕ → ℕ) (u : ℕ) : ℕ :=
  ∑ p ∈ u.primeFactors, h (u.factorization p)

/-- Definitional expansion of `exponentSum`. -/
theorem exponentSum_def (h : ℕ → ℕ) (u : ℕ) :
    exponentSum h u = ∑ p ∈ u.primeFactors, h (u.factorization p) := by rfl

@[simp]
theorem primeExponentSum_const_right (h : ℕ → ℕ) (u : ℕ) :
    primeExponentSum (fun α _ ↦ h α) u = exponentSum h u := by rfl

@[simp]
theorem exponentSum_zero (h : ℕ → ℕ) : exponentSum h 0 = 0 := by
  simp [exponentSum]

@[simp]
theorem exponentSum_one (h : ℕ → ℕ) : exponentSum h 1 = 0 := by
  simp [exponentSum]

theorem exponentSum_prime (h : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    exponentSum h p = h 1 :=
  primeExponentSum_prime (fun α _ ↦ h α) hp

theorem exponentSum_prime_pow (h : ℕ → ℕ) {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    exponentSum h (p ^ α) = h α :=
  primeExponentSum_prime_pow (fun α _ ↦ h α) hp hα

theorem exponentSum_mul_of_coprime (h : ℕ → ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : m.Coprime n) :
    exponentSum h (m * n) = exponentSum h m + exponentSum h n :=
  primeExponentSum_mul_of_coprime (fun α _ ↦ h α) hm hn hcop

/-- The Rényi–Turán function $\Delta(u) = \sum_{p \mid u} (v_p(u) - 1)$ with $\Delta(1) = 0$
(Theorem 1, `main.tex:72-74`). -/
def renyiTuranDelta (u : ℕ) : ℕ :=
  ∑ p ∈ u.primeFactors, (u.factorization p - 1)

/-- Definitional expansion of `renyiTuranDelta`. -/
theorem renyiTuranDelta_def (u : ℕ) :
    renyiTuranDelta u = ∑ p ∈ u.primeFactors, (u.factorization p - 1) := by rfl

@[simp]
theorem exponentSum_sub_one_eq_renyiTuranDelta (u : ℕ) :
    exponentSum (fun α ↦ α - 1) u = renyiTuranDelta u := by rfl

@[simp]
theorem renyiTuranDelta_zero : renyiTuranDelta 0 = 0 := by
  simp [renyiTuranDelta]

@[simp]
theorem renyiTuranDelta_one : renyiTuranDelta 1 = 0 := by
  simp [renyiTuranDelta]

theorem renyiTuranDelta_prime {p : ℕ} (hp : p.Prime) : renyiTuranDelta p = 0 :=
  exponentSum_prime (fun α ↦ α - 1) hp

theorem renyiTuranDelta_prime_pow {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    renyiTuranDelta (p ^ α) = α - 1 :=
  exponentSum_prime_pow (fun α ↦ α - 1) hp hα

theorem renyiTuranDelta_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : m.Coprime n) :
    renyiTuranDelta (m * n) = renyiTuranDelta m + renyiTuranDelta n :=
  exponentSum_mul_of_coprime (fun α ↦ α - 1) hm hn hcop

/-- For $u \ge 1$, $\Delta(u) = 0$ if and only if $u$ is squarefree (`main.tex:80`). -/
theorem renyiTuranDelta_eq_zero_iff_squarefree {u : ℕ} (hu : 1 ≤ u) :
    renyiTuranDelta u = 0 ↔ Squarefree u := by
  have hu0 : u ≠ 0 := by omega
  rw [renyiTuranDelta, Finset.sum_eq_zero_iff, Nat.squarefree_iff_factorization_le_one hu0]
  constructor
  · intro h p
    by_cases hp : p ∈ u.primeFactors
    · have := h p hp
      omega
    · rw [factorization_eq_zero_of_notMem hp]
      omega
  · intro h p _
    have := h p
    omega

/-! ### Exponent Indicators, Counting Functions $Q(x; I)$ and $Q(x; h)$, and Interval Unions -/

/-- The indicator function $h_I(\alpha) = 0$ if $\alpha \in I$, else $1$ (`main.tex:103`). -/
noncomputable def exponentIndicator (I : Set ℕ) (α : ℕ) : ℕ := by
  classical exact if α ∈ I then 0 else 1

/-- Definitional expansion of `exponentIndicator`. -/
theorem exponentIndicator_def (I : Set ℕ) (α : ℕ) :
    exponentIndicator I α = by classical exact if α ∈ I then 0 else 1 := by rfl

@[simp]
theorem exponentIndicator_of_mem {I : Set ℕ} {α : ℕ} (h : α ∈ I) :
    exponentIndicator I α = 0 := by
  simp [exponentIndicator, h]

@[simp]
theorem exponentIndicator_of_notMem {I : Set ℕ} {α : ℕ} (h : α ∉ I) :
    exponentIndicator I α = 1 := by
  simp [exponentIndicator, h]

theorem exponentIndicator_mem_zero_one (I : Set ℕ) (α : ℕ) :
    exponentIndicator I α = 0 ∨ exponentIndicator I α = 1 := by
  classical
  by_cases h : α ∈ I
  · left
    exact exponentIndicator_of_mem h
  · right
    exact exponentIndicator_of_notMem h

theorem exponentSum_exponentIndicator_eq_zero_iff (I : Set ℕ) (u : ℕ) :
    exponentSum (exponentIndicator I) u = 0 ↔ ∀ p ∈ u.primeFactors, u.factorization p ∈ I := by
  rw [exponentSum, Finset.sum_eq_zero_iff]
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
  classical
  simp [exponentIndicator]

/-- The counting function $Q(x; I)$: the number of integers $1 \le m \le x$ such that all
exponents in the prime factorization of $m$ lie in $I$ (`main.tex:64, 99`). -/
noncomputable def countExponentSet (I : Set ℕ) (x : ℝ) : ℕ :=
  (@Finset.filter ℕ (fun m ↦ ∀ p ∈ m.primeFactors, m.factorization p ∈ I)
    (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)).card

/-- Definitional expansion of `countExponentSet`. -/
theorem countExponentSet_def (I : Set ℕ) (x : ℝ) :
    countExponentSet I x =
      (@Finset.filter ℕ (fun m ↦ ∀ p ∈ m.primeFactors, m.factorization p ∈ I)
        (Classical.decPred _) (Finset.Icc 1 ⌊x⌋₊)).card := by rfl

/-- The counting function $Q(x; h)$: the number of integers $1 \le n \le x$ such that
`primeExponentSum h n = 0` (Theorem 4, `main.tex:137`). -/
noncomputable def countZeroPrimeExponentSum (h : ℕ → ℕ → ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ primeExponentSum h n = 0).card

/-- Definitional expansion of `countZeroPrimeExponentSum`. -/
theorem countZeroPrimeExponentSum_def (h : ℕ → ℕ → ℕ) (x : ℝ) :
    countZeroPrimeExponentSum h x =
      ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ primeExponentSum h n = 0).card := by rfl

/-- Reduction of $Q(x; I)$ to $Q(x; h)$ via `exponentIndicator` (`main.tex:103, 119`). -/
theorem countExponentSet_eq_countZeroPrimeExponentSum (I : Set ℕ) (x : ℝ) :
    countExponentSet I x =
      countZeroPrimeExponentSum (fun α _ ↦ exponentIndicator I α) x := by
  simp only [countExponentSet, countZeroPrimeExponentSum]
  congr 1
  ext m
  simp [primeExponentSum_const_right, exponentSum_exponentIndicator_eq_zero_iff]

/-- The finite union of integer intervals $\bigcup_{j=1}^n [a_j, b_j] \subseteq \mathbb{N}$
(`main.tex:63-65, 98-100`). -/
def intervalUnion (n : ℕ) (a b : ℕ → ℕ) : Set ℕ :=
  ⋃ j ∈ Finset.Icc 1 n, Set.Icc (a j) (b j)

/-- Definitional expansion of `intervalUnion`. -/
theorem intervalUnion_def (n : ℕ) (a b : ℕ → ℕ) :
    intervalUnion n a b = ⋃ j ∈ Finset.Icc 1 n, Set.Icc (a j) (b j) := by rfl

@[simp]
theorem mem_intervalUnion_iff {n : ℕ} {a b : ℕ → ℕ} {k : ℕ} :
    k ∈ intervalUnion n a b ↔ ∃ j ∈ Finset.Icc 1 n, a j ≤ k ∧ k ≤ b j := by
  simp only [intervalUnion, Set.mem_iUnion, Set.mem_Icc, exists_prop]

/-- The interval-ordering hypothesis of Theorem 3 (`main.tex:63, 98`):
$a_0 = b_0 = 0$ and $0 < a_1 \le b_1 < a_2 \le b_2 < \dots \le b_n$. -/
def IsOrderedIntervalSeq (n : ℕ) (a b : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ b 0 = 0 ∧
    (∀ j ∈ Finset.Icc 1 n, 0 < a j ∧ a j ≤ b j) ∧
    (∀ j : ℕ, 1 ≤ j → j < n → b j < a (j + 1))

/-- Definitional expansion of `IsOrderedIntervalSeq`. -/
theorem isOrderedIntervalSeq_def (n : ℕ) (a b : ℕ → ℕ) :
    IsOrderedIntervalSeq n a b =
      (a 0 = 0 ∧ b 0 = 0 ∧
        (∀ j ∈ Finset.Icc 1 n, 0 < a j ∧ a j ≤ b j) ∧
        (∀ j : ℕ, 1 ≤ j → j < n → b j < a (j + 1))) := by rfl

@[simp]
theorem isOrderedIntervalSeq_iff {n : ℕ} {a b : ℕ → ℕ} :
    IsOrderedIntervalSeq n a b ↔
      a 0 = 0 ∧ b 0 = 0 ∧
        (∀ j ∈ Finset.Icc 1 n, 0 < a j ∧ a j ≤ b j) ∧
        (∀ j : ℕ, 1 ≤ j → j < n → b j < a (j + 1)) := Iff.rfl

/-- Non-vacuity witness: a single interval $[1, k]$ with $k \ge 1$ satisfies
`IsOrderedIntervalSeq 1` (`main.tex:123`). -/
theorem isOrderedIntervalSeq_single {k : ℕ} (hk : 1 ≤ k) :
    IsOrderedIntervalSeq 1 (fun j ↦ if j = 0 then 0 else 1)
      (fun j ↦ if j = 0 then 0 else k) := by
  refine ⟨rfl, rfl, fun j hj ↦ ?_, fun j hj1 hjn ↦ by omega⟩
  have hj1 : j = 1 := by
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    omega
  subst hj1
  simp [hk]

/-- Unconditional concrete witness for `IsOrderedIntervalSeq` on a single interval $[1, 1]$
(squarefree integers, `main.tex:123` with $k = 1$). -/
theorem isOrderedIntervalSeq_one_one :
    IsOrderedIntervalSeq 1 (fun j ↦ if j = 0 then 0 else 1)
      (fun j ↦ if j = 0 then 0 else 1) :=
  isOrderedIntervalSeq_single le_rfl

/-- Unconditional concrete witness for `IsOrderedIntervalSeq` on two disjoint intervals
$[1, 2] \cup [3, 4]$ with strict gap $b_1 = 2 < 3 = a_2$ (`main.tex:63, 98`). -/
theorem isOrderedIntervalSeq_two_intervals :
    IsOrderedIntervalSeq 2
      (fun j ↦ if j = 0 then 0 else if j = 1 then 1 else 3)
      (fun j ↦ if j = 0 then 0 else if j = 1 then 2 else 4) := by
  refine ⟨rfl, rfl, fun j hj ↦ ?_, fun j hj1 hjn ↦ ?_⟩
  · rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    have hj_cases : j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl
    · simp
    · simp
  · have hj1' : j = 1 := by omega
    subst hj1'
    simp

/-! ### Dirichlet Generating Series $\delta(s, z)$ -/

/-- The arithmetic function $n \mapsto z^{g(n)} / n^s$ for $n \ge 1$ (and $0$ at $n = 0$)
from Corollary 1, Eq. (5), and Eq. (16) (`main.tex:89-90, 105, 143`). -/
noncomputable def dirichletGenTerm (g : ℕ → ℕ) (s z : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else z ^ g n / (n : ℂ) ^ s, by simp⟩

/-- Definitional expansion of `dirichletGenTerm`. -/
theorem dirichletGenTerm_def (g : ℕ → ℕ) (s z : ℂ) :
    dirichletGenTerm g s z =
      ⟨fun n ↦ if n = 0 then 0 else z ^ g n / (n : ℂ) ^ s, by simp⟩ := by rfl

@[simp]
theorem dirichletGenTerm_apply {g : ℕ → ℕ} {s z : ℂ} {n : ℕ} (hn : n ≠ 0) :
    dirichletGenTerm g s z n = z ^ g n / (n : ℂ) ^ s := by
  simp [dirichletGenTerm, hn]

/-- The Dirichlet generating series $\delta(s, z) = \sum_{n=1}^\infty z^{g(n)} / n^s$
(`main.tex:105`). -/
noncomputable def dirichletGenSeries (g : ℕ → ℕ) (s z : ℂ) : ℂ :=
  ∑' n : ℕ, dirichletGenTerm g s z n

/-- Definitional expansion of `dirichletGenSeries`. -/
theorem dirichletGenSeries_def (g : ℕ → ℕ) (s z : ℂ) :
    dirichletGenSeries g s z = ∑' n : ℕ, dirichletGenTerm g s z n := by rfl

/-- If $g(1) = 0$ and $g(mn) = g(m) + g(n)$ for coprime positive integers $m, n$, then
`dirichletGenTerm g s z` is a multiplicative arithmetic function. -/
theorem isMultiplicative_dirichletGenTerm {g : ℕ → ℕ} (hg1 : g 1 = 0)
    (hg_add : ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → m.Coprime n → g (m * n) = g m + g n)
    (s z : ℂ) :
    (dirichletGenTerm g s z).IsMultiplicative := by
  refine ⟨by simp [dirichletGenTerm, hg1], fun {m n} hcop ↦ ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [dirichletGenTerm_apply hmn, dirichletGenTerm_apply hm, dirichletGenTerm_apply hn,
    hg_add hm hn hcop, pow_add, Nat.cast_mul]
  have hcpow : ((m : ℂ) * (n : ℂ)) ^ s = (m : ℂ) ^ s * (n : ℂ) ^ s := by
    exact_mod_cast Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) s
  rw [hcpow, div_mul_div_comm]

/-! ### Bridge Between `HasMeanValue`, Counting Limits, and `HasAsymptoticDensity` -/

/-- A subset $S \subseteq \mathbb{N}$ satisfies the continuous counting limit
$\lim_{x \to \infty} |S \cap [1, \lfloor x \rfloor_+]| / x = d$ if and only if its indicator on
positive integers has asymptotic mean value $d$. -/
theorem tendsto_card_filter_Icc_div_iff_hasMeanValue (P : ℕ → Prop) [DecidablePred P] (d : ℝ) :
    Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter P).card : ℝ) / x) atTop (𝓝 d) ↔
      ArithmeticFunction.HasMeanValue (fun n : ℕ ↦ if P n then (1 : ℂ) else 0) (d : ℂ) := by
  have hcard : (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter P).card : ℝ) / x) =
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if P n then (1 : ℝ) else 0) / x) := by
    ext x
    simp [Finset.sum_boole]
  rw [hcard, ← ArithmeticFunction.hasMeanValue_ofReal_iff]
  refine ArithmeticFunction.hasMeanValue_congr_of_pos fun n _ ↦ ?_
  by_cases hPn : P n
  · simp [hPn]
  · simp [hPn]

/-- If $\lim_{x \to \infty} |\{1 \le n \le x \mid P(n)\}| / x = d$, then $\{n \in \mathbb{N} \mid
1 \le n \wedge P(n)\}$ has asymptotic natural density $d$ in the sense of
`ProbabilityTheory.HasAsymptoticDensity`. -/
theorem hasAsymptoticDensity_of_tendsto_card_Icc_div (P : ℕ → Prop) [DecidablePred P] {d : ℝ}
    (h : Tendsto (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter P).card : ℝ) / x) atTop (𝓝 d)) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 1 ≤ n ∧ P n} d := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff]
  have hnat : Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ))
      atTop (𝓝 d) := by
    simpa only [Function.comp_def, Nat.floor_natCast] using h.comp tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun N : ℕ ↦
      (((Finset.Icc 1 N).filter P).card : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 d) := by
    have hratio : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (1 + 1 / (N : ℝ))) atTop (𝓝 (1 / 1)) :=
        tendsto_const_nhds.div h1 one_ne_zero
      rw [div_one] at h2
      refine h2.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hN0, hN1]
    have hmul := hnat.mul hratio
    rw [mul_one] at hmul
    refine hmul.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    rw [div_mul_div_cancel₀ hN0]
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hshift.congr fun N ↦ ?_
  rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter]
  congr 1
  congr 1
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Set.mem_ofPred]
  exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨by omega, h1, hp⟩, fun ⟨h2, h1, hp⟩ ↦ ⟨⟨h1, by omega⟩, hp⟩⟩

end Papers.arxiv_2011_13617
