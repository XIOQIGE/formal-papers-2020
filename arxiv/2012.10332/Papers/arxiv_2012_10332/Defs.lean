module

/- Source paper attribution (adapted work):
Will Boultinghouse, Jane Long, Olena Kozhushkina, and Justin Trulen,
"2-Adic Valuations of Quadratic Sequences", arXiv:2012.10332 (2020-12-18;
Journal of Integer Sequences 24 (2021), 22), https://arxiv.org/abs/2012.10332.
Copyright (c) 2020 The authors. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import PaperLib.NumberTheory.Padics.PadicPolynomial.Basic
public import PaperLib.NumberTheory.Padics.PadicPolynomial.Periodicity
public import PaperLib.NumberTheory.Padics.DigitPeriodicity

/-!
# 2-Adic Valuations of Quadratic Sequences: Core Definitions and Tree Infrastructure

Core definitions and foundational API for 2-adic valuation sequences of integer quadratic
polynomials $f(n) = a n^2 + b n + c$, including even-factor and $4^\ell \Delta$ discriminant
reductions, boundedness and unboundedness predicates, the recursive $2$-adic valuation tree,
infinite branches and their $2$-adic integer limits, finite valuation trees, and the Section 2.1
preliminary lemmas specialized at $p = 2$.

## Main declarations

- Quadratic polynomials, evaluation, and valuation sequences:
  `quadPoly`, `quadPoly_def`, `quadPoly_eval`,
  `quadPoly_aeval_padicInt`, `quadPoly_derivative`,
  `quadPoly_coeff_two`, `quadPoly_coeff_one`,
  `quadPoly_coeff_zero`, `quadPoly_ne_zero`,
  `quadEval`, `quadEval_def`, `quadEval_apply`,
  `quadEval_eq_eval`, `quadEval_completing_square`,
  `quadEval_mul_four_completing_square`,
  `quadValSeq`, `quadValSeq_def`,
  `quadValSeq_apply`, `quadValSeq_eq_enatVal_eval`,
  `quadValSeq_eq_enatVal_aeval`, `enatVal_odd_mul`,
  `quadValSeq_eq_zero_of_odd`, `quadValSeq_completing_square`.
- Reductions and boundedness:
  `exists_factor_two_pow_not_all_even`,
  `mod_eight_of_not_four_dvd`, `existsUnique_four_pow_disc`,
  `IsBoundedValSeq`, `isBoundedValSeq_def`,
  `isBoundedValSeq_iff`, `IsUnboundedValSeq`,
  `isUnboundedValSeq_def`, `isUnboundedValSeq_iff`,
  `IsStrictlyUnboundedValSeq`, `isStrictlyUnboundedValSeq_def`,
  `isStrictlyUnboundedValSeq_iff`,
  `IsStrictlyUnboundedValSeq.isUnboundedValSeq`,
  `IsUnboundedValSeq.not_isBoundedValSeq`,
  `isBoundedValSeq_of_periodic_of_ne_top`.
- $2$-adic valuation trees, infinite branches, and finite trees:
  `isTerminalNode`, `isTerminalNode_def`,
  `isTerminalNode_iff`, `isTerminalNode_of_modEq`,
  `isTerminalNode_iff_modEq`, `isTerminalNode_left_child`,
  `isTerminalNode_right_child`, `isTerminalNode_val_ne_top`,
  `valTreeNodes`, `valTreeNodes_zero`,
  `valTreeNodes_succ`, `lt_two_pow_of_mem_valTreeNodes`,
  `mem_valTreeNodes_iff_ancestors_nonterminal`,
  `terminalTreeNodes`, `terminalTreeNodes_def`,
  `mem_terminalTreeNodes_iff`,
  `nonterminalTreeNodes`, `nonterminalTreeNodes_def`,
  `mem_nonterminalTreeNodes_iff`,
  `mem_nonterminalTreeNodes_iff_all_le`,
  `IsInfiniteBranch`, `isInfiniteBranch_def`,
  `isInfiniteBranch_iff`, `isInfiniteBranch_iff_modEq`,
  `appr_modEq_succ`, `isInfiniteBranch_appr_of_not_isTerminal`,
  `isInfiniteBranch_eq_appr_of_limit`,
  `IsFiniteValTree`, `isFiniteValTree_def`,
  `isFiniteValTree_iff`,
  `isFiniteValTree_iff_nonterminal_empty`,
  `nonterminalTreeNodes_nonempty_of_isFiniteValTree_of_two_le`,
  `periodic_two_pow_of_isFiniteValTree`,
  `isBoundedValSeq_of_isFiniteValTree`.
- Section 2.1 binary digit expansion:
  `padicInt_two_binary_digit_expansion` (multiplicativity, congruential
  Hensel's lemma, dyadic square characterization, and periodicity are imported directly from
  `PaperLib.NumberTheory.PadicPolynomial`: `Padic.ratVal_mul`,
  `PadicInt.existsUnique_root_of_le_enatVal`, `PadicInt.exists_unit_sq_sub_eq_zero_iff`,
  `PadicInt.not_exists_sq_sub_eq_zero_of_modEq_eight`, `Polynomial.medina_moll_rowland`).

## Source correspondence

- `arxiv3.tex` (Sections 1 and 2, lines 119–250):
  - Section 1 (`lines 120–165`): `quadPoly`, `quadEval`, `quadValSeq`,
    `existsUnique_four_pow_disc`, `mod_eight_of_not_four_dvd`, `IsBoundedValSeq`,
    `IsUnboundedValSeq`, `IsStrictlyUnboundedValSeq`.
  - Section 2 parity reduction (`lines 169–173`): `exists_factor_two_pow_not_all_even`.
  - Section 2 valuation trees (`lines 174–207`): `isTerminalNode`, `valTreeNodes`,
    `terminalTreeNodes`, `nonterminalTreeNodes`, `IsInfiniteBranch`,
    `isInfiniteBranch_eq_appr_of_limit`, `IsFiniteValTree`,
    `periodic_two_pow_of_isFiniteValTree`, `isBoundedValSeq_of_isFiniteValTree`.
  - Section 2.1 (`lines 210–249`):
    - `\label{SuppLemm1}` (`lines 214–216`): `Padic.ratVal_mul` (in `PadicPolynomial.Basic`).
    - `\label{SuppLemma3.5}` (`lines 218–227`): `padicInt_two_binary_digit_expansion`.
    - `\label{SuppLemm6}` (`lines 229–231`): `Polynomial.medina_moll_rowland` (in
      `PadicPolynomial.Periodicity`).
    - `\label{Hensel}` (`lines 238–246`): `PadicInt.existsUnique_root_of_le_enatVal` (in
      `PadicPolynomial.Basic`).
    - `\label{roots}` (`lines 247–249`): `PadicInt.exists_unit_sq_sub_eq_zero_iff` and
      `PadicInt.not_exists_sq_sub_eq_zero_of_modEq_eight` (in `PadicPolynomial.Basic`).

## Formalization Notes

- In `\label{Hensel}` (`arxiv3.tex`, line 244), the congruence modulus is written as $p^{n-\phi}$
  rather than $2^{n-\phi}$; `PadicInt.existsUnique_root_of_le_enatVal` states the congruential
  Hensel lemma over $\mathbb{Z}_p$ using `PadicInt.enatVal`.
- In `\label{SuppLemma3.5}` (`arxiv3.tex`, lines 218–227), the Laurent expansion in $\mathbb{Q}_2$
  is paired with the integral characterization $\mathbb{Z}_2 = \{ \sum_{i=0}^\infty \alpha_i 2^i
  \mid \alpha_i \in \{0, 1\} \}$; `padicInt_two_binary_digit_expansion` formalizes this
  $\mathbb{Z}_2$ binary digit representation and uniqueness.
- In `arxiv3.tex` (lines 130–132, 204, 348), the discriminant factorization
  $b^2 - 4ac = 4^\ell \Delta$ is stated under the assumptions $a$ odd, $b$ even, and
  $b^2 - 4ac \neq 0$; `existsUnique_four_pow_disc` assumes only `Even b` and
  `b ^ 2 - 4 * a * c ≠ 0`, since oddness of `a` is not needed to factor out powers of $4$.
- In `arxiv3.tex` (line 204), a finite tree of $\ell$ levels is defined in the context of the five
  nontrivial parity cases via minimal $\ell \ge 1$ such that all level-$\ell$ residue classes are
  terminal. When `quadValSeq a b c` is globally constant, level $0$ is already terminal
  (`nonterminalTreeNodes a b c 0 = ∅`) while $\ell = 1$; accordingly,
  `isFiniteValTree_iff_nonterminal_empty` requires `(nonterminalTreeNodes a b c i).Nonempty` for
  $1 \le i < \ell$ (and for $i = 0$ as well whenever $2 \le \ell$).
-/

public section

open Polynomial PaperLib

namespace Papers.arxiv_2012_10332

section QuadraticCore

/-- The integer quadratic polynomial $a X^2 + b X + c \in \mathbb{Z}[X]$. -/
noncomputable def quadPoly (a b c : ℤ) : ℤ[X] :=
  Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c

/-- Definitional unfolding of `Papers.arxiv_2012_10332.quadPoly`. -/
theorem quadPoly_def (a b c : ℤ) :
    quadPoly a b c =
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
  rw [quadPoly]

/-- Evaluation of `quadPoly a b c` at an integer $n$. -/
@[simp, grind =]
theorem quadPoly_eval (a b c n : ℤ) : (quadPoly a b c).eval n = a * n ^ 2 + b * n + c := by
  simp [quadPoly_def]

/-- Evaluation of `quadPoly a b c` at a $p$-adic integer via `Polynomial.aeval`. -/
theorem quadPoly_aeval_padicInt {p : ℕ} [Fact p.Prime] (a b c : ℤ) (x : ℤ_[p]) :
    (quadPoly a b c).aeval x = (a : ℤ_[p]) * x ^ 2 + (b : ℤ_[p]) * x + (c : ℤ_[p]) := by
  simp [quadPoly_def]

/-- Derivative of `quadPoly a b c`. -/
theorem quadPoly_derivative (a b c : ℤ) :
    (quadPoly a b c).derivative = Polynomial.C (2 * a) * Polynomial.X + Polynomial.C b := by
  rw [quadPoly_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, add_zero, Polynomial.derivative_X_pow, Nat.cast_ofNat,
    Polynomial.derivative_X, mul_one, Polynomial.C_mul]
  norm_num
  ring

/-- Degree-$2$ coefficient of `quadPoly a b c`. -/
theorem quadPoly_coeff_two (a b c : ℤ) : (quadPoly a b c).coeff 2 = a := by
  rw [quadPoly_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Degree-$1$ coefficient of `quadPoly a b c`. -/
theorem quadPoly_coeff_one (a b c : ℤ) : (quadPoly a b c).coeff 1 = b := by
  rw [quadPoly_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Constant coefficient of `quadPoly a b c`. -/
theorem quadPoly_coeff_zero (a b c : ℤ) : (quadPoly a b c).coeff 0 = c := by
  rw [quadPoly_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- If $a \neq 0$, then `quadPoly a b c` is nonzero in $\mathbb{Z}[X]$. -/
theorem quadPoly_ne_zero {a b c : ℤ} (ha : a ≠ 0) : quadPoly a b c ≠ 0 := by
  intro h0
  apply ha
  have hcoeff := congrArg (fun P : ℤ[X] ↦ P.coeff 2) h0
  rw [quadPoly_coeff_two, Polynomial.coeff_zero] at hcoeff
  exact hcoeff

/-- Integer quadratic function $f(n) = a n^2 + b n + c$. -/
def quadEval (a b c n : ℤ) : ℤ := a * n ^ 2 + b * n + c

/-- Definitional unfolding of `Papers.arxiv_2012_10332.quadEval`. -/
theorem quadEval_def (a b c n : ℤ) : quadEval a b c n = a * n ^ 2 + b * n + c := by
  rw [quadEval]

/-- Simplification of `Papers.arxiv_2012_10332.quadEval`. -/
@[simp, grind =]
theorem quadEval_apply (a b c n : ℤ) : quadEval a b c n = a * n ^ 2 + b * n + c := by
  rw [quadEval_def]

/-- `quadEval a b c n` agrees with evaluating `quadPoly a b c` at $n$. -/
theorem quadEval_eq_eval (a b c n : ℤ) : quadEval a b c n = (quadPoly a b c).eval n := by
  simp [quadEval_apply, quadPoly_eval]

/-- Completing the square when $b = 2k$: $a f(n) = (a n + k)^2 - (k^2 - a c)$. -/
theorem quadEval_completing_square {a b c k n : ℤ} (hb : b = 2 * k) :
    a * quadEval a b c n = (a * n + k) ^ 2 - (k ^ 2 - a * c) := by
  rw [quadEval_apply, hb]
  ring

/-- Universal completing the square: $4 a f(n) = (2 a n + b)^2 - (b^2 - 4 a c)$. -/
theorem quadEval_mul_four_completing_square (a b c n : ℤ) :
    4 * a * quadEval a b c n = (2 * a * n + b) ^ 2 - (b ^ 2 - 4 * a * c) := by
  rw [quadEval_apply]
  ring

/-- The $2$-adic valuation sequence $n \mapsto \nu_2(a n^2 + b n + c) \in \mathbb{N}_\infty$. -/
noncomputable def quadValSeq (a b c : ℤ) (n : ℕ) : ℕ∞ :=
  Polynomial.padicValSeq 2 (quadPoly a b c) n

/-- Definitional unfolding of `Papers.arxiv_2012_10332.quadValSeq`. -/
theorem quadValSeq_def (a b c : ℤ) (n : ℕ) :
    quadValSeq a b c n = Polynomial.padicValSeq 2 (quadPoly a b c) n := by
  rw [quadValSeq]

/-- Simplification of `Papers.arxiv_2012_10332.quadValSeq`. -/
@[simp, grind =]
theorem quadValSeq_apply (a b c : ℤ) (n : ℕ) :
    quadValSeq a b c n = Polynomial.padicValSeq 2 (quadPoly a b c) n := by
  rw [quadValSeq_def]

/-- `quadValSeq a b c n` expressed via `PadicInt.enatVal` of `quadEval`. -/
theorem quadValSeq_eq_enatVal_eval (a b c : ℤ) (n : ℕ) :
    quadValSeq a b c n = PadicInt.enatVal ((quadEval a b c (n : ℤ) : ℤ) : ℤ_[2]) := by
  rw [quadValSeq_apply, Polynomial.padicValSeq_apply, quadPoly_eval, quadEval_apply]

/-- `quadValSeq a b c n` expressed via `Polynomial.aeval` in $\mathbb{Z}_2$. -/
theorem quadValSeq_eq_enatVal_aeval (a b c : ℤ) (n : ℕ) :
    quadValSeq a b c n = PadicInt.enatVal ((quadPoly a b c).aeval (n : ℤ_[2])) := by
  rw [quadValSeq_apply, Polynomial.padicValSeq_eq_enatVal_aeval]

/-- Multiplying an integer by an odd integer $u$ preserves its $2$-adic valuation. -/
theorem enatVal_odd_mul {u z : ℤ} (hu : Odd u) :
    PadicInt.enatVal ((u * z : ℤ) : ℤ_[2]) = PadicInt.enatVal (z : ℤ_[2]) := by
  have hndvd : ¬ ((2 : ℤ) ∣ u) := by
    rw [← even_iff_two_dvd, Int.not_even_iff_odd]
    exact hu
  have hu_ne : u ≠ 0 := by
    rintro rfl
    exact hndvd (dvd_zero 2)
  rw [Int.cast_mul, PadicInt.enatVal_mul, PadicInt.enatVal_intCast_eq_padicValInt hu_ne,
    padicValInt.eq_zero_of_not_dvd hndvd, Nat.cast_zero, zero_add]

/-- If $a n^2 + b n + c$ is odd, then `quadValSeq a b c n = 0`. -/
theorem quadValSeq_eq_zero_of_odd {a b c : ℤ} {n : ℕ}
    (h : Odd (quadEval a b c (n : ℤ))) : quadValSeq a b c n = 0 := by
  rw [quadValSeq_eq_enatVal_eval]
  simpa only [mul_one, Int.cast_one, PadicInt.enatVal_one] using enatVal_odd_mul h (z := 1)

/-- Completing the square for `quadValSeq` when $a$ is odd and $b = 2k$. -/
theorem quadValSeq_completing_square {a b c k : ℤ} {n : ℕ} (ha : Odd a) (hb : b = 2 * k) :
    quadValSeq a b c n =
      PadicInt.enatVal (((a * (n : ℤ) + k) ^ 2 - (k ^ 2 - a * c) : ℤ) : ℤ_[2]) := by
  rw [quadValSeq_eq_enatVal_eval, ← enatVal_odd_mul ha (z := quadEval a b c n),
    quadEval_completing_square hb]

private lemma quadValSeq_two_pow_mul (i : ℕ) (a₀ b₀ c₀ : ℤ) (n : ℕ) :
    quadValSeq (2 ^ i * a₀) (2 ^ i * b₀) (2 ^ i * c₀) n =
      (i : ℕ∞) + quadValSeq a₀ b₀ c₀ n := by
  rw [quadValSeq_eq_enatVal_eval, quadValSeq_eq_enatVal_eval]
  have heval : quadEval (2 ^ i * a₀) (2 ^ i * b₀) (2 ^ i * c₀) (n : ℤ) =
      (2 : ℤ) ^ i * quadEval a₀ b₀ c₀ (n : ℤ) := by
    rw [quadEval_apply, quadEval_apply]
    ring
  rw [heval, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, PadicInt.enatVal_mul,
    PadicInt.enatVal_pow]
  have hp2 : PadicInt.enatVal (2 : ℤ_[2]) = 1 := by
    simpa only [Nat.cast_ofNat] using PadicInt.enatVal_p (p := 2)
  rw [hp2, mul_one]

/-- Section 2 parity reduction: if $a \neq 0$, then we may factor out the largest common power
$2^i$ from $a, b, c$ so that $a_0, b_0, c_0$ are not all even and
$\nu_2(f(n)) = i + \nu_2(a_0 n^2 + b_0 n + c_0)$. -/
theorem exists_factor_two_pow_not_all_even (a b c : ℤ) (ha : a ≠ 0) :
    ∃ (i : ℕ) (a₀ b₀ c₀ : ℤ),
      a₀ ≠ 0 ∧ ¬ (Even a₀ ∧ Even b₀ ∧ Even c₀) ∧
      a = 2 ^ i * a₀ ∧ b = 2 ^ i * b₀ ∧ c = 2 ^ i * c₀ ∧
      ∀ n : ℕ, quadValSeq a b c n = (i : ℕ∞) + quadValSeq a₀ b₀ c₀ n := by
  suffices h : ∀ m : ℕ, ∀ a b c : ℤ, a.natAbs = m → a ≠ 0 →
      ∃ (i : ℕ) (a₀ b₀ c₀ : ℤ),
        a₀ ≠ 0 ∧ ¬ (Even a₀ ∧ Even b₀ ∧ Even c₀) ∧
        a = 2 ^ i * a₀ ∧ b = 2 ^ i * b₀ ∧ c = 2 ^ i * c₀ from by
    obtain ⟨i, a₀, b₀, c₀, ha₀, hnot, rfl, rfl, rfl⟩ := h a.natAbs a b c rfl ha
    exact ⟨i, a₀, b₀, c₀, ha₀, hnot, rfl, rfl, rfl,
      fun n ↦ quadValSeq_two_pow_mul i a₀ b₀ c₀ n⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a b c hm ha_ne
    by_cases hall : Even a ∧ Even b ∧ Even c
    · rcases hall with ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩
      have ha'_ne : a' ≠ 0 := by
        intro h0
        apply ha_ne
        omega
      have ha'_lt : a'.natAbs < m := by
        rw [← hm]
        have hpos : 0 < a'.natAbs := Int.natAbs_pos.mpr ha'_ne
        have heq : (a' + a').natAbs = 2 * a'.natAbs := by
          rw [← two_mul, Int.natAbs_mul]
          norm_num
        omega
      obtain ⟨i, a₀, b₀, c₀, ha₀, hnot, ha', hb', hc'⟩ :=
        ih a'.natAbs ha'_lt a' b' c' rfl ha'_ne
      refine ⟨i + 1, a₀, b₀, c₀, ha₀, hnot, ?_, ?_, ?_⟩
      · rw [ha', pow_succ']
        ring
      · rw [hb', pow_succ']
        ring
      · rw [hc', pow_succ']
        ring
    · exact ⟨0, a, b, c, ha_ne, hall, by simp, by simp, by simp⟩

/-- If $4 \nmid \Delta$, then $\Delta \bmod 8 \in \{1, 2, 3, 5, 6, 7\}$. -/
theorem mod_eight_of_not_four_dvd {Δ : ℤ} (h : ¬ ((4 : ℤ) ∣ Δ)) :
    Δ % 8 ∈ ({1, 2, 3, 5, 6, 7} : Set ℤ) := by
  have hlo : 0 ≤ Δ % 8 := Int.emod_nonneg Δ (by norm_num)
  have hhi : Δ % 8 < 8 := Int.emod_lt_of_pos Δ (by norm_num)
  have hnot0 : Δ % 8 ≠ 0 := by
    intro h0
    apply h
    exact ⟨2 * (Δ / 8), by omega⟩
  have hnot4 : Δ % 8 ≠ 4 := by
    intro h4
    apply h
    exact ⟨2 * (Δ / 8) + 1, by omega⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private lemma exists_four_pow_mul_not_four_dvd (d : ℤ) (hd : d ≠ 0) :
    ∃ (k : ℕ) (Δ : ℤ), ¬ ((4 : ℤ) ∣ Δ) ∧ d = 4 ^ k * Δ := by
  suffices h : ∀ m : ℕ, ∀ d : ℤ, d.natAbs = m → d ≠ 0 →
      ∃ (k : ℕ) (Δ : ℤ), ¬ ((4 : ℤ) ∣ Δ) ∧ d = 4 ^ k * Δ from
    h d.natAbs d rfl hd
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro d hm hd_ne
    by_cases h4 : (4 : ℤ) ∣ d
    · obtain ⟨d', rfl⟩ := h4
      have hd'_ne : d' ≠ 0 := by
        intro h0
        apply hd_ne
        rw [h0, mul_zero]
      have hd'_lt : d'.natAbs < m := by
        rw [← hm, Int.natAbs_mul]
        have hpos : 0 < d'.natAbs := Int.natAbs_pos.mpr hd'_ne
        have h4abs : (4 : ℤ).natAbs = 4 := by norm_num
        rw [h4abs]
        omega
      obtain ⟨k, Δ, hndvd, hd'⟩ := ih d'.natAbs hd'_lt d' rfl hd'_ne
      refine ⟨k + 1, Δ, hndvd, ?_⟩
      rw [hd', pow_succ']
      ring
    · exact ⟨0, d, h4, by simp⟩

/-- Unique $4^\ell \Delta$ factorization of a nonzero quadratic discriminant when $b$ is even:
there exist unique $\ell \ge 1$ and $\Delta \in \mathbb{Z}$ with $4 \nmid \Delta$,
$b^2 - 4 a c = 4^\ell \Delta$, and $\Delta \bmod 8 \in \{1, 2, 3, 5, 6, 7\}$. -/
theorem existsUnique_four_pow_disc {a b c : ℤ} (hb : Even b) (hdisc : b ^ 2 - 4 * a * c ≠ 0) :
    ∃ (ℓ : ℕ) (Δ : ℤ), 1 ≤ ℓ ∧ ¬ ((4 : ℤ) ∣ Δ) ∧ b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ ∧
      Δ % 8 ∈ ({1, 2, 3, 5, 6, 7} : Set ℤ) ∧
      ∀ (ℓ' : ℕ) (Δ' : ℤ), ¬ ((4 : ℤ) ∣ Δ') → b ^ 2 - 4 * a * c = 4 ^ ℓ' * Δ' →
        ℓ' = ℓ ∧ Δ' = Δ := by
  obtain ⟨k, rfl⟩ := hb
  have hd_eq : (k + k) ^ 2 - 4 * a * c = 4 * (k ^ 2 - a * c) := by ring
  have hd_ne : k ^ 2 - a * c ≠ 0 := by
    intro h0
    apply hdisc
    rw [hd_eq, h0, mul_zero]
  obtain ⟨m, Δ, hndvd, hfac⟩ := exists_four_pow_mul_not_four_dvd (k ^ 2 - a * c) hd_ne
  refine ⟨m + 1, Δ, Nat.le_add_left 1 m, hndvd, ?_, mod_eight_of_not_four_dvd hndvd, ?_⟩
  · rw [hd_eq, hfac, pow_succ']
    ring
  · intro ℓ' Δ' hndvd' hfac'
    have heq : (4 : ℤ) ^ ℓ' * Δ' = 4 ^ (m + 1) * Δ := by
      rw [← hfac', hd_eq, hfac, pow_succ']
      ring
    have hpow_eq : ℓ' = m + 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsplit : (4 : ℤ) ^ (m + 1) = 4 ^ ℓ' * 4 ^ (m + 1 - ℓ') := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        have hmul : (4 : ℤ) ^ ℓ' * Δ' = 4 ^ ℓ' * (4 ^ (m + 1 - ℓ') * Δ) := by
          rw [heq, hsplit, mul_assoc]
        have h4pow_ne : (4 : ℤ) ^ ℓ' ≠ 0 := pow_ne_zero ℓ' (by norm_num)
        have hcancel := mul_left_cancel₀ h4pow_ne hmul
        apply hndvd'
        rw [hcancel]
        exact dvd_mul_of_dvd_left (dvd_pow_self 4 (by omega)) Δ
      · have hsplit : (4 : ℤ) ^ ℓ' = 4 ^ (m + 1) * 4 ^ (ℓ' - (m + 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' hgt.le]
        have hmul : (4 : ℤ) ^ (m + 1) * (4 ^ (ℓ' - (m + 1)) * Δ') = 4 ^ (m + 1) * Δ := by
          rw [← mul_assoc, ← hsplit, heq]
        have h4pow_ne : (4 : ℤ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
        have hcancel := mul_left_cancel₀ h4pow_ne hmul
        apply hndvd
        rw [← hcancel]
        exact dvd_mul_of_dvd_left (dvd_pow_self 4 (by omega)) Δ'
    subst hpow_eq
    have h4pow_ne : (4 : ℤ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
    exact ⟨rfl, mul_left_cancel₀ h4pow_ne heq⟩

end QuadraticCore

section Boundedness

/-- A sequence $s : \mathbb{N} \to \mathbb{N}_\infty$ is bounded if there exists $B \in \mathbb{N}$
such that $s(n) \le B$ for all $n \in \mathbb{N}$. -/
def IsBoundedValSeq (s : ℕ → ℕ∞) : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, s n ≤ B

/-- Definitional unfolding of `Papers.arxiv_2012_10332.IsBoundedValSeq`. -/
theorem isBoundedValSeq_def (s : ℕ → ℕ∞) :
    IsBoundedValSeq s ↔ ∃ B : ℕ, ∀ n : ℕ, s n ≤ B :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2012_10332.IsBoundedValSeq`. -/
@[simp, grind =]
theorem isBoundedValSeq_iff (s : ℕ → ℕ∞) :
    IsBoundedValSeq s ↔ ∃ B : ℕ, ∀ n : ℕ, s n ≤ B :=
  Iff.rfl

/-- A sequence $s : \mathbb{N} \to \mathbb{N}_\infty$ is unbounded if for every $M \in \mathbb{N}$
there exists $n \in \mathbb{N}$ with $M \le s(n)$. -/
def IsUnboundedValSeq (s : ℕ → ℕ∞) : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, (M : ℕ∞) ≤ s n

/-- Definitional unfolding of `Papers.arxiv_2012_10332.IsUnboundedValSeq`. -/
theorem isUnboundedValSeq_def (s : ℕ → ℕ∞) :
    IsUnboundedValSeq s ↔ ∀ M : ℕ, ∃ n : ℕ, (M : ℕ∞) ≤ s n :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2012_10332.IsUnboundedValSeq`. -/
@[simp, grind =]
theorem isUnboundedValSeq_iff (s : ℕ → ℕ∞) :
    IsUnboundedValSeq s ↔ ∀ M : ℕ, ∃ n : ℕ, (M : ℕ∞) ≤ s n :=
  Iff.rfl

/-- A quadratic $a n^2 + b n + c$ has a strictly unbounded $2$-adic valuation sequence if it
attains arbitrarily large finite $2$-adic valuations on $\mathbb{N}$. -/
def IsStrictlyUnboundedValSeq (a b c : ℤ) : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, quadEval a b c n ≠ 0 ∧ M ≤ padicValInt 2 (quadEval a b c n)

/-- Definitional unfolding of `Papers.arxiv_2012_10332.IsStrictlyUnboundedValSeq`. -/
theorem isStrictlyUnboundedValSeq_def (a b c : ℤ) :
    IsStrictlyUnboundedValSeq a b c ↔
      ∀ M : ℕ, ∃ n : ℕ, quadEval a b c n ≠ 0 ∧ M ≤ padicValInt 2 (quadEval a b c n) :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2012_10332.IsStrictlyUnboundedValSeq`. -/
@[simp, grind =]
theorem isStrictlyUnboundedValSeq_iff (a b c : ℤ) :
    IsStrictlyUnboundedValSeq a b c ↔
      ∀ M : ℕ, ∃ n : ℕ, quadEval a b c n ≠ 0 ∧ M ≤ padicValInt 2 (quadEval a b c n) :=
  Iff.rfl

/-- Strict unboundedness implies `IsUnboundedValSeq (quadValSeq a b c)`. -/
theorem IsStrictlyUnboundedValSeq.isUnboundedValSeq {a b c : ℤ}
    (h : IsStrictlyUnboundedValSeq a b c) : IsUnboundedValSeq (quadValSeq a b c) := by
  rw [isUnboundedValSeq_iff]
  intro M
  obtain ⟨n, hne, hle⟩ := (isStrictlyUnboundedValSeq_iff a b c).mp h M
  refine ⟨n, ?_⟩
  rw [quadValSeq_eq_enatVal_eval, PadicInt.enatVal_intCast_eq_padicValInt hne]
  exact_mod_cast hle

/-- An unbounded valuation sequence is not bounded. -/
theorem IsUnboundedValSeq.not_isBoundedValSeq {s : ℕ → ℕ∞} (h : IsUnboundedValSeq s) :
    ¬ IsBoundedValSeq s := by
  rw [isBoundedValSeq_iff]
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := (isUnboundedValSeq_iff s).mp h (B + 1)
  have hle : ((B + 1 : ℕ) : ℕ∞) ≤ (B : ℕ∞) := hn.trans (hB n)
  have hlt : B + 1 ≤ B := by exact_mod_cast hle
  omega

/-- A periodic $\mathbb{N}_\infty$-valued sequence taking no $\top$ values is bounded. -/
theorem isBoundedValSeq_of_periodic_of_ne_top {s : ℕ → ℕ∞} {T : ℕ} (hT : 1 ≤ T)
    (hper : Function.Periodic s T) (hne : ∀ n : ℕ, s n ≠ ⊤) : IsBoundedValSeq s := by
  rw [isBoundedValSeq_iff]
  refine ⟨(Finset.range T).sup (fun r ↦ (s r).toNat), fun n ↦ ?_⟩
  have hmod_eq : s n = s (n % T) := by
    have hstep := (hper.nsmul (n / T)) (n % T)
    rw [smul_eq_mul, mul_comm, Nat.mod_add_div] at hstep
    exact hstep
  have hlt : n % T < T := Nat.mod_lt n (by omega)
  have hle_sup : (s (n % T)).toNat ≤ (Finset.range T).sup (fun r ↦ (s r).toNat) :=
    Finset.le_sup (f := fun r ↦ (s r).toNat) (Finset.mem_range.mpr hlt)
  rw [hmod_eq, ← ENat.natCast_toNat (hne (n % T))]
  exact_mod_cast hle_sup

end Boundedness

section ValuationTree

/-- Node $(i, r)$ of the $2$-adic valuation tree is terminal if $q \mapsto \nu_2(f(2^i q + r))$ is
constant on $\mathbb{N}$. -/
def isTerminalNode (a b c : ℤ) (i r : ℕ) : Prop :=
  ∃ v : ℕ∞, ∀ q : ℕ, quadValSeq a b c (2 ^ i * q + r) = v

/-- Definitional unfolding of `Papers.arxiv_2012_10332.isTerminalNode`. -/
theorem isTerminalNode_def (a b c : ℤ) (i r : ℕ) :
    isTerminalNode a b c i r ↔ ∃ v : ℕ∞, ∀ q : ℕ, quadValSeq a b c (2 ^ i * q + r) = v :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2012_10332.isTerminalNode`. -/
@[simp, grind =]
theorem isTerminalNode_iff (a b c : ℤ) (i r : ℕ) :
    isTerminalNode a b c i r ↔ ∃ v : ℕ∞, ∀ q : ℕ, quadValSeq a b c (2 ^ i * q + r) = v :=
  Iff.rfl

/-- If `quadValSeq a b c` is constant on the congruence class $n \equiv r \pmod{2^i}$, then node
$(i, r)$ is terminal. -/
theorem isTerminalNode_of_modEq {a b c : ℤ} {i r : ℕ} {v : ℕ∞}
    (h : ∀ n : ℕ, n ≡ r [MOD 2 ^ i] → quadValSeq a b c n = v) : isTerminalNode a b c i r := by
  rw [isTerminalNode_iff]
  refine ⟨v, fun q ↦ h (2 ^ i * q + r) ?_⟩
  rw [Nat.ModEq, Nat.mul_add_mod]

/-- For $r < 2^i$, terminality of node $(i, r)$ is equivalent to constancy on the congruence class
$n \equiv r \pmod{2^i}$. -/
theorem isTerminalNode_iff_modEq {a b c : ℤ} {i r : ℕ} (hr : r < 2 ^ i) :
    isTerminalNode a b c i r ↔
      ∃ v : ℕ∞, ∀ n : ℕ, n ≡ r [MOD 2 ^ i] → quadValSeq a b c n = v := by
  constructor
  · intro ht
    obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c i r).mp ht
    refine ⟨v, fun n hn ↦ ?_⟩
    have hrem : n % 2 ^ i = r := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr] at hn
      exact hn
    have hdecomp : 2 ^ i * (n / 2 ^ i) + r = n := by
      have hdiv := Nat.div_add_mod n (2 ^ i)
      omega
    rw [← hdecomp]
    exact hv (n / 2 ^ i)
  · rintro ⟨v, hv⟩
    exact isTerminalNode_of_modEq hv

/-- The left child $(i + 1, r)$ of a terminal node $(i, r)$ is terminal. -/
theorem isTerminalNode_left_child {a b c : ℤ} {i r : ℕ}
    (h : isTerminalNode a b c i r) : isTerminalNode a b c (i + 1) r := by
  obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c i r).mp h
  refine (isTerminalNode_iff a b c (i + 1) r).mpr ⟨v, fun q ↦ ?_⟩
  rw [show 2 ^ (i + 1) * q + r = 2 ^ i * (2 * q) + r by ring]
  exact hv (2 * q)

/-- The right child $(i + 1, r + 2^i)$ of a terminal node $(i, r)$ is terminal. -/
theorem isTerminalNode_right_child {a b c : ℤ} {i r : ℕ}
    (h : isTerminalNode a b c i r) : isTerminalNode a b c (i + 1) (r + 2 ^ i) := by
  obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c i r).mp h
  refine (isTerminalNode_iff a b c (i + 1) (r + 2 ^ i)).mpr ⟨v, fun q ↦ ?_⟩
  rw [show 2 ^ (i + 1) * q + (r + 2 ^ i) = 2 ^ i * (2 * q + 1) + r by ring]
  exact hv (2 * q + 1)

/-- For $a \neq 0$, any terminal node value is finite ($\neq \top$). -/
theorem isTerminalNode_val_ne_top {a b c : ℤ} (ha : a ≠ 0) {i r : ℕ} {v : ℕ∞}
    (hv : ∀ q : ℕ, quadValSeq a b c (2 ^ i * q + r) = v) : v ≠ ⊤ := by
  intro htop
  subst htop
  have hroots : ∀ q : ℕ, (quadPoly a b c).eval ((2 ^ i * q + r : ℕ) : ℤ) = 0 := by
    intro q
    have hq := hv q
    rw [quadValSeq_eq_enatVal_eval, PadicInt.enatVal_eq_top_iff] at hq
    have hint : quadEval a b c ((2 ^ i * q + r : ℕ) : ℤ) = 0 :=
      Int.cast_injective (α := ℤ_[2]) (by simpa using hq)
    rwa [← quadEval_eq_eval]
  have hfin : {n : ℕ | (quadPoly a b c).eval (n : ℤ) = 0}.Finite := by
    refine ((quadPoly a b c).roots.toFinset.finite_toSet.preimage
      (fun m₁ _ m₂ _ h ↦ Nat.cast_injective h)).subset ?_
    intro n hn
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (quadPoly_ne_zero ha), Polynomial.IsRoot.def]
    exact hn
  have hinf : (Set.range (fun q : ℕ ↦ 2 ^ i * q + r)).Infinite := by
    refine Set.infinite_range_of_injective (fun q₁ q₂ h ↦ ?_)
    have hmul : 2 ^ i * q₁ = 2 ^ i * q₂ := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) i) hmul
  exact hinf (hfin.subset (by rintro _ ⟨q, rfl⟩; exact hroots q))

/-- Set of residue representatives at level $i$ in the $2$-adic valuation tree of
$a n^2 + b n + c$. -/
def valTreeNodes (a b c : ℤ) : ℕ → Set ℕ
  | 0 => {0}
  | i + 1 =>
    {r' : ℕ | ∃ r ∈ valTreeNodes a b c i,
      ¬ isTerminalNode a b c i r ∧ (r' = r ∨ r' = r + 2 ^ i)}

/-- Level-$0$ vertices of `valTreeNodes`. -/
@[simp, grind =]
theorem valTreeNodes_zero (a b c : ℤ) : valTreeNodes a b c 0 = {0} := by
  rw [valTreeNodes]

/-- Level-$(i + 1)$ vertices of `valTreeNodes`. -/
@[simp, grind =]
theorem valTreeNodes_succ (a b c : ℤ) (i : ℕ) :
    valTreeNodes a b c (i + 1) =
      {r' : ℕ | ∃ r ∈ valTreeNodes a b c i,
        ¬ isTerminalNode a b c i r ∧ (r' = r ∨ r' = r + 2 ^ i)} := by
  rw [valTreeNodes]

/-- Every level-$i$ vertex in `valTreeNodes` is strictly less than $2^i$. -/
theorem lt_two_pow_of_mem_valTreeNodes {a b c : ℤ} {i r : ℕ}
    (hr : r ∈ valTreeNodes a b c i) : r < 2 ^ i := by
  induction i generalizing r with
  | zero =>
    rw [valTreeNodes_zero, Set.mem_singleton_iff] at hr
    subst hr
    decide
  | succ i ih =>
    rw [valTreeNodes_succ] at hr
    rcases hr with ⟨r₀, hr₀, _, rfl | rfl⟩
    · exact (ih hr₀).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self i))
    · have hr₀_lt := ih hr₀
      rw [pow_succ']
      omega

private lemma eq_zero_or_one_of_lt_two {n : ℕ} (hn : n < 2) : n = 0 ∨ n = 1 := by
  rcases n with _ | _ | k
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- A residue $r \in \mathbb{N}$ lies in `valTreeNodes a b c i` if and only if $r < 2^i$ and all
strict ancestor nodes $(j, r \bmod 2^j)$ for $j < i$ are nonterminal. -/
theorem mem_valTreeNodes_iff_ancestors_nonterminal {a b c : ℤ} {i r : ℕ} :
    r ∈ valTreeNodes a b c i ↔
      r < 2 ^ i ∧ ∀ j < i, ¬ isTerminalNode a b c j (r % 2 ^ j) := by
  induction i generalizing r with
  | zero =>
    rw [valTreeNodes_zero, Set.mem_singleton_iff, pow_zero]
    constructor
    · rintro rfl
      exact ⟨one_pos, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    · rintro ⟨hr, _⟩
      omega
  | succ i ih =>
    rw [valTreeNodes_succ]
    constructor
    · rintro ⟨r₀, hr₀, hnt, hchoice⟩
      obtain ⟨hr₀_lt, hanc⟩ := ih.mp hr₀
      have hr_lt : r < 2 ^ (i + 1) := by
        rw [pow_succ']
        rcases hchoice with rfl | rfl <;> omega
      refine ⟨hr_lt, fun j hj ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · have hdvd : 2 ^ j ∣ 2 ^ i := pow_dvd_pow 2 hlt.le
        have hmod : r % 2 ^ j = r₀ % 2 ^ j := by
          rcases hchoice with rfl | rfl
          · rfl
          · obtain ⟨m, hm⟩ := hdvd
            rw [hm, Nat.add_mul_mod_self_left]
        rw [hmod]
        exact hanc j hlt
      · have hmod : r % 2 ^ j = r₀ := by
          rcases hchoice with rfl | rfl
          · exact Nat.mod_eq_of_lt hr₀_lt
          · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr₀_lt]
        rw [hmod]
        exact hnt
    · rintro ⟨hr_lt, hanc⟩
      let r₀ := r % 2 ^ i
      have hr₀_lt : r₀ < 2 ^ i := Nat.mod_lt r (pow_pos (by decide) i)
      have hanc₀ : ∀ j < i, ¬ isTerminalNode a b c j (r₀ % 2 ^ j) := by
        intro j hj
        have hmod : r₀ % 2 ^ j = r % 2 ^ j := Nat.mod_mod_of_dvd r (pow_dvd_pow 2 hj.le)
        rw [hmod]
        exact hanc j (hj.trans (Nat.lt_succ_self i))
      have hr₀_mem : r₀ ∈ valTreeNodes a b c i := ih.mpr ⟨hr₀_lt, hanc₀⟩
      have hnt : ¬ isTerminalNode a b c i r₀ := hanc i (Nat.lt_succ_self i)
      refine ⟨r₀, hr₀_mem, hnt, ?_⟩
      have hdiv_lt : r / 2 ^ i < 2 := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) i)]
        simpa [pow_succ'] using hr_lt
      have hdiv_add : r = 2 ^ i * (r / 2 ^ i) + r₀ := (Nat.div_add_mod r (2 ^ i)).symm
      rcases eq_zero_or_one_of_lt_two hdiv_lt with h0 | h1
      · left
        rw [hdiv_add, h0, mul_zero, zero_add]
      · right
        rw [hdiv_add, h1, mul_one, add_comm]

/-- Terminal nodes at level $i$ in the $2$-adic valuation tree. -/
def terminalTreeNodes (a b c : ℤ) (i : ℕ) : Set ℕ :=
  {r ∈ valTreeNodes a b c i | isTerminalNode a b c i r}

/-- Definitional unfolding of `Papers.arxiv_2012_10332.terminalTreeNodes`. -/
theorem terminalTreeNodes_def (a b c : ℤ) (i : ℕ) :
    terminalTreeNodes a b c i = {r ∈ valTreeNodes a b c i | isTerminalNode a b c i r} := by
  rw [terminalTreeNodes]

/-- Membership characterization of `Papers.arxiv_2012_10332.terminalTreeNodes`. -/
@[simp, grind =]
theorem mem_terminalTreeNodes_iff {a b c : ℤ} {i r : ℕ} :
    r ∈ terminalTreeNodes a b c i ↔ r ∈ valTreeNodes a b c i ∧ isTerminalNode a b c i r := by
  rw [terminalTreeNodes_def]
  rfl

/-- Nonterminal nodes at level $i$ in the $2$-adic valuation tree. -/
def nonterminalTreeNodes (a b c : ℤ) (i : ℕ) : Set ℕ :=
  {r ∈ valTreeNodes a b c i | ¬ isTerminalNode a b c i r}

/-- Definitional unfolding of `Papers.arxiv_2012_10332.nonterminalTreeNodes`. -/
theorem nonterminalTreeNodes_def (a b c : ℤ) (i : ℕ) :
    nonterminalTreeNodes a b c i =
      {r ∈ valTreeNodes a b c i | ¬ isTerminalNode a b c i r} := by
  rw [nonterminalTreeNodes]

/-- Membership characterization of `Papers.arxiv_2012_10332.nonterminalTreeNodes`. -/
@[simp, grind =]
theorem mem_nonterminalTreeNodes_iff {a b c : ℤ} {i r : ℕ} :
    r ∈ nonterminalTreeNodes a b c i ↔
      r ∈ valTreeNodes a b c i ∧ ¬ isTerminalNode a b c i r := by
  rw [nonterminalTreeNodes_def]
  rfl

/-- A residue $r$ lies in `nonterminalTreeNodes a b c i` if and only if $r < 2^i$ and every
ancestor $(j, r \bmod 2^j)$ for $j \le i$ is nonterminal. -/
theorem mem_nonterminalTreeNodes_iff_all_le {a b c : ℤ} {i r : ℕ} :
    r ∈ nonterminalTreeNodes a b c i ↔
      r < 2 ^ i ∧ ∀ j ≤ i, ¬ isTerminalNode a b c j (r % 2 ^ j) := by
  rw [mem_nonterminalTreeNodes_iff, mem_valTreeNodes_iff_ancestors_nonterminal]
  constructor
  · rintro ⟨⟨hr_lt, hlt⟩, hnt⟩
    refine ⟨hr_lt, fun j hj ↦ ?_⟩
    rcases lt_or_eq_of_le hj with hltj | rfl
    · exact hlt j hltj
    · rwa [Nat.mod_eq_of_lt hr_lt]
  · rintro ⟨hr_lt, hle⟩
    refine ⟨⟨hr_lt, fun j hj ↦ hle j hj.le⟩, ?_⟩
    simpa [Nat.mod_eq_of_lt hr_lt] using hle i le_rfl

/-- An infinite branch `br : ℕ → ℕ` in the $2$-adic valuation tree of $a n^2 + b n + c$. -/
def IsInfiniteBranch (a b c : ℤ) (br : ℕ → ℕ) : Prop :=
  br 0 = 0 ∧ (∀ i, br i ∈ nonterminalTreeNodes a b c i) ∧
    ∀ i, br (i + 1) = br i ∨ br (i + 1) = br i + 2 ^ i

/-- Definitional unfolding of `Papers.arxiv_2012_10332.IsInfiniteBranch`. -/
theorem isInfiniteBranch_def (a b c : ℤ) (br : ℕ → ℕ) :
    IsInfiniteBranch a b c br ↔
      br 0 = 0 ∧ (∀ i, br i ∈ nonterminalTreeNodes a b c i) ∧
        ∀ i, br (i + 1) = br i ∨ br (i + 1) = br i + 2 ^ i :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2012_10332.IsInfiniteBranch`. -/
@[simp, grind =]
theorem isInfiniteBranch_iff (a b c : ℤ) (br : ℕ → ℕ) :
    IsInfiniteBranch a b c br ↔
      br 0 = 0 ∧ (∀ i, br i ∈ nonterminalTreeNodes a b c i) ∧
        ∀ i, br (i + 1) = br i ∨ br (i + 1) = br i + 2 ^ i :=
  Iff.rfl

/-- Congruence characterization of `Papers.arxiv_2012_10332.IsInfiniteBranch`: boundedness
by $2^i$, modular coherence `br (i + 1) ≡ br i [MOD 2 ^ i]`, and nonterminality at every level $i$.
-/
theorem isInfiniteBranch_iff_modEq {a b c : ℤ} {br : ℕ → ℕ} :
    IsInfiniteBranch a b c br ↔
      (∀ i, br i < 2 ^ i) ∧ (∀ i, br (i + 1) ≡ br i [MOD 2 ^ i]) ∧
        (∀ i, ¬ isTerminalNode a b c i (br i)) := by
  rw [isInfiniteBranch_iff]
  constructor
  · rintro ⟨_, hmem, hstep⟩
    refine ⟨fun i ↦ lt_two_pow_of_mem_valTreeNodes (mem_nonterminalTreeNodes_iff.mp (hmem i)).1,
      fun i ↦ ?_, fun i ↦ (mem_nonterminalTreeNodes_iff.mp (hmem i)).2⟩
    rcases hstep i with h0 | h1
    · rw [h0]
    · rw [h1, Nat.ModEq, Nat.add_mod_right]
  · rintro ⟨hlt, hmod, hnt⟩
    have h0 : br 0 = 0 := by
      have hlt0 := hlt 0
      rw [pow_zero] at hlt0
      omega
    have hstep : ∀ i, br (i + 1) = br i ∨ br (i + 1) = br i + 2 ^ i := by
      intro i
      have hrem : br (i + 1) % 2 ^ i = br i := by
        have hm := hmod i
        rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt i)] at hm
        exact hm
      have hdiv_lt : br (i + 1) / 2 ^ i < 2 := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) i)]
        simpa [pow_succ'] using hlt (i + 1)
      have hdecomp : br (i + 1) = 2 ^ i * (br (i + 1) / 2 ^ i) + br i := by
        have h := (Nat.div_add_mod (br (i + 1)) (2 ^ i)).symm
        rwa [hrem] at h
      rcases eq_zero_or_one_of_lt_two hdiv_lt with hd0 | hd1
      · left
        rw [hdecomp, hd0, mul_zero, zero_add]
      · right
        rw [hdecomp, hd1, mul_one, add_comm]
    have hmem : ∀ i, br i ∈ nonterminalTreeNodes a b c i := by
      intro i
      rw [mem_nonterminalTreeNodes_iff]
      refine ⟨?_, hnt i⟩
      induction i with
      | zero => rw [valTreeNodes_zero, Set.mem_singleton_iff, h0]
      | succ i ih =>
        rw [valTreeNodes_succ]
        exact ⟨br i, ih, hnt i, hstep i⟩
    exact ⟨h0, hmem, hstep⟩

/-- Successive truncations of a $2$-adic integer satisfy $s_{i+1}(x) \equiv s_i(x) \pmod{2^i}$. -/
theorem appr_modEq_succ (x : ℤ_[2]) (i : ℕ) : x.appr (i + 1) ≡ x.appr i [MOD 2 ^ i] :=
  PadicInt.appr_modEq x (Nat.le_succ i)

/-- If every truncation $(i, x.\mathrm{appr}\ i)$ of $x \in \mathbb{Z}_2$ is nonterminal, then
`x.appr` is an infinite branch of the $2$-adic valuation tree. -/
theorem isInfiniteBranch_appr_of_not_isTerminal {a b c : ℤ} {x : ℤ_[2]}
    (h : ∀ i : ℕ, ¬ isTerminalNode a b c i (x.appr i)) :
    IsInfiniteBranch a b c x.appr :=
  isInfiniteBranch_iff_modEq.mpr ⟨fun i ↦ x.appr_lt i, fun i ↦ appr_modEq_succ x i, h⟩

/-- Every infinite branch in the $2$-adic valuation tree is the sequence of canonical truncations
`x.appr` of a unique $2$-adic integer $x \in \mathbb{Z}_2$. -/
theorem isInfiniteBranch_eq_appr_of_limit {a b c : ℤ} {br : ℕ → ℕ}
    (hbr : IsInfiniteBranch a b c br) :
    ∃! x : ℤ_[2], ∀ i : ℕ, br i = x.appr i := by
  obtain ⟨hlt, hmod, _⟩ := isInfiniteBranch_iff_modEq.mp hbr
  let f : ℕ → ℤ := fun i ↦ (br i : ℤ)
  have hi : ∀ i : ℕ, ((2 : ℕ) : ℤ) ^ i ∣ f (i + 1) - f i := by
    intro i
    have hm : ((2 ^ i : ℕ) : ℤ) ∣ (br i : ℤ) - (br (i + 1) : ℤ) :=
      Nat.modEq_iff_dvd.mp (hmod i)
    simpa [f] using dvd_neg.mpr hm
  let x : ℤ_[2] := PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f 2 hi)
  have hx : ∀ i : ℕ, br i = x.appr i := by
    intro i
    have hz := congrArg ZMod.val (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f 2 hi i)
    rw [PadicInt.val_toZModPow_eq_appr] at hz
    have hcast : ((f i : ℤ) : ZMod (2 ^ i)) = ((br i : ℕ) : ZMod (2 ^ i)) := by
      simp [f]
    rw [hcast, ZMod.val_natCast_of_lt (hlt i)] at hz
    exact hz.symm
  refine ⟨x, hx, fun x' hx' ↦ ?_⟩
  apply PadicInt.ext_of_toZModPow.mp
  intro i
  rw [PadicInt.toZModPow_eq_natCast_appr, PadicInt.toZModPow_eq_natCast_appr, ← hx i, ← hx' i]

/-- The $2$-adic valuation tree of $a n^2 + b n + c$ is finite of $\ell$ levels if $\ell \ge 1$ is
the least positive integer such that every node at level $\ell$ is terminal. -/
def IsFiniteValTree (a b c : ℤ) (ℓ : ℕ) : Prop :=
  1 ≤ ℓ ∧ (∀ r < 2 ^ ℓ, isTerminalNode a b c ℓ r) ∧
    ∀ k, 1 ≤ k → (∀ r < 2 ^ k, isTerminalNode a b c k r) → ℓ ≤ k

/-- Definitional unfolding of `Papers.arxiv_2012_10332.IsFiniteValTree`. -/
theorem isFiniteValTree_def (a b c : ℤ) (ℓ : ℕ) :
    IsFiniteValTree a b c ℓ ↔
      1 ≤ ℓ ∧ (∀ r < 2 ^ ℓ, isTerminalNode a b c ℓ r) ∧
        ∀ k, 1 ≤ k → (∀ r < 2 ^ k, isTerminalNode a b c k r) → ℓ ≤ k :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2012_10332.IsFiniteValTree`. -/
@[simp, grind =]
theorem isFiniteValTree_iff (a b c : ℤ) (ℓ : ℕ) :
    IsFiniteValTree a b c ℓ ↔
      1 ≤ ℓ ∧ (∀ r < 2 ^ ℓ, isTerminalNode a b c ℓ r) ∧
        ∀ k, 1 ≤ k → (∀ r < 2 ^ k, isTerminalNode a b c k r) → ℓ ≤ k :=
  Iff.rfl

private lemma isTerminalNode_of_mod_ancestor {a b c : ℤ} {j k r : ℕ} (hjk : j ≤ k)
    (ht : isTerminalNode a b c j (r % 2 ^ j)) : isTerminalNode a b c k (r % 2 ^ k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => simpa using ht
  | succ d ih =>
    have hprev : isTerminalNode a b c (j + d) (r % 2 ^ (j + d)) := ih (Nat.le_add_right j d)
    have hmod : (r % 2 ^ (j + d + 1)) % 2 ^ (j + d) = r % 2 ^ (j + d) :=
      Nat.mod_mod_of_dvd r (pow_dvd_pow 2 (Nat.le_succ (j + d)))
    have hlt : r % 2 ^ (j + d + 1) < 2 ^ (j + d + 1) :=
      Nat.mod_lt r (pow_pos (by decide) (j + d + 1))
    have hdiv_lt : (r % 2 ^ (j + d + 1)) / 2 ^ (j + d) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) (j + d))]
      simpa [pow_succ'] using hlt
    have hdecomp : r % 2 ^ (j + d + 1) =
        2 ^ (j + d) * ((r % 2 ^ (j + d + 1)) / 2 ^ (j + d)) + r % 2 ^ (j + d) := by
      have h := (Nat.div_add_mod (r % 2 ^ (j + d + 1)) (2 ^ (j + d))).symm
      rwa [hmod] at h
    rw [← add_assoc j d 1]
    rcases eq_zero_or_one_of_lt_two hdiv_lt with hd0 | hd1
    · rw [hdecomp, hd0, mul_zero, zero_add]
      exact isTerminalNode_left_child hprev
    · rw [hdecomp, hd1, mul_one, add_comm (2 ^ (j + d))]
      exact isTerminalNode_right_child hprev

private lemma nonterminalTreeNodes_empty_iff_forall_isTerminal {a b c : ℤ} {k : ℕ} :
    nonterminalTreeNodes a b c k = ∅ ↔ ∀ r < 2 ^ k, isTerminalNode a b c k r := by
  constructor
  · intro hempty r hr
    by_contra hnt
    by_cases hanc : ∀ j < k, ¬ isTerminalNode a b c j (r % 2 ^ j)
    · have hmem : r ∈ nonterminalTreeNodes a b c k := by
        rw [mem_nonterminalTreeNodes_iff, mem_valTreeNodes_iff_ancestors_nonterminal]
        exact ⟨⟨hr, hanc⟩, hnt⟩
      rw [hempty] at hmem
      exact hmem
    · push Not at hanc
      obtain ⟨j, hjk, hj⟩ := hanc
      have ht := isTerminalNode_of_mod_ancestor hjk.le hj
      rw [Nat.mod_eq_of_lt hr] at ht
      exact hnt ht
  · intro hall
    ext r
    simp only [Set.mem_empty_iff_false, iff_false, mem_nonterminalTreeNodes_iff, not_and, not_not]
    intro hr
    exact hall r (lt_two_pow_of_mem_valTreeNodes hr)

private lemma valTreeNodes_empty_of_nonterminal_empty {a b c : ℤ} {i k : ℕ} (hik : i < k)
    (h : nonterminalTreeNodes a b c i = ∅) : valTreeNodes a b c k = ∅ := by
  induction k with
  | zero => exact absurd hik (Nat.not_lt_zero i)
  | succ k ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hik) with hlt | rfl
    · have hempty : valTreeNodes a b c k = ∅ := ih hlt
      ext r'
      simp only [valTreeNodes_succ, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨r, hr, -⟩
      rw [hempty] at hr
      exact hr
    · ext r'
      simp only [valTreeNodes_succ, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨r, hr, hnt, -⟩
      have hmem : r ∈ nonterminalTreeNodes a b c i := mem_nonterminalTreeNodes_iff.mpr ⟨hr, hnt⟩
      rw [h] at hmem
      exact hmem

/-- Characterization of `Papers.arxiv_2012_10332.IsFiniteValTree` in terms of
`nonterminalTreeNodes`: level $\ell$ has no nonterminal nodes while every intermediate level
$1 \le i < \ell$ has at least one nonterminal node. -/
theorem isFiniteValTree_iff_nonterminal_empty {a b c : ℤ} {ℓ : ℕ} :
    IsFiniteValTree a b c ℓ ↔
      1 ≤ ℓ ∧ nonterminalTreeNodes a b c ℓ = ∅ ∧
        ∀ i, 1 ≤ i → i < ℓ → (nonterminalTreeNodes a b c i).Nonempty := by
  rw [isFiniteValTree_iff]
  constructor
  · rintro ⟨hℓ, hterm, hmin⟩
    refine ⟨hℓ, nonterminalTreeNodes_empty_iff_forall_isTerminal.mpr hterm, fun i hi hil ↦ ?_⟩
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hle := hmin i hi (nonterminalTreeNodes_empty_iff_forall_isTerminal.mp hempty)
    omega
  · rintro ⟨hℓ, hempty, hne⟩
    refine ⟨hℓ, nonterminalTreeNodes_empty_iff_forall_isTerminal.mp hempty, fun k hk hall ↦ ?_⟩
    by_contra hlt
    have hk_lt : k < ℓ := lt_of_not_ge hlt
    obtain ⟨r, hr⟩ := hne k hk hk_lt
    have hk_empty : nonterminalTreeNodes a b c k = ∅ :=
      nonterminalTreeNodes_empty_iff_forall_isTerminal.mpr hall
    rw [hk_empty] at hr
    exact hr

/-- If $2 \le \ell$ and `IsFiniteValTree a b c ℓ`, then every level $i < \ell$ (including $i = 0$)
has a nonterminal node. -/
theorem nonterminalTreeNodes_nonempty_of_isFiniteValTree_of_two_le {a b c : ℤ} {ℓ : ℕ}
    (h2 : 2 ≤ ℓ) (hfin : IsFiniteValTree a b c ℓ) {i : ℕ} (hi : i < ℓ) :
    (nonterminalTreeNodes a b c i).Nonempty := by
  obtain ⟨_, _, hne⟩ := isFiniteValTree_iff_nonterminal_empty.mp hfin
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hval1 : valTreeNodes a b c 1 = ∅ :=
      valTreeNodes_empty_of_nonterminal_empty (k := 1) zero_lt_one hempty
    obtain ⟨r, hr⟩ := hne 1 le_rfl h2
    rw [mem_nonterminalTreeNodes_iff, hval1] at hr
    exact hr.1
  · exact hne i hi_pos hi

/-- If the $2$-adic valuation tree is finite of $\ell$ levels, then `quadValSeq a b c` is periodic
with period $2^\ell$. -/
theorem periodic_two_pow_of_isFiniteValTree {a b c : ℤ} {ℓ : ℕ}
    (h : IsFiniteValTree a b c ℓ) : Function.Periodic (quadValSeq a b c) (2 ^ ℓ) := by
  intro n
  obtain ⟨_, hterm, _⟩ := (isFiniteValTree_iff a b c ℓ).mp h
  let r := n % 2 ^ ℓ
  have hr : r < 2 ^ ℓ := Nat.mod_lt n (pow_pos (by decide) ℓ)
  obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c ℓ r).mp (hterm r hr)
  have h1 : 2 ^ ℓ * (n / 2 ^ ℓ) + r = n := Nat.div_add_mod n (2 ^ ℓ)
  have h2 : 2 ^ ℓ * (n / 2 ^ ℓ + 1) + r = n + 2 ^ ℓ := by
    rw [mul_add, mul_one]
    omega
  conv_lhs => rw [← h2]
  conv_rhs => rw [← h1]
  rw [hv (n / 2 ^ ℓ + 1), hv (n / 2 ^ ℓ)]

/-- For $a \neq 0$, a finite $2$-adic valuation tree implies `IsBoundedValSeq (quadValSeq a b c)`.
-/
theorem isBoundedValSeq_of_isFiniteValTree {a b c : ℤ} (ha : a ≠ 0) {ℓ : ℕ}
    (h : IsFiniteValTree a b c ℓ) : IsBoundedValSeq (quadValSeq a b c) := by
  obtain ⟨hℓ, hterm, _⟩ := (isFiniteValTree_iff a b c ℓ).mp h
  refine isBoundedValSeq_of_periodic_of_ne_top (Nat.one_le_pow ℓ 2 (by decide))
    (periodic_two_pow_of_isFiniteValTree h) (fun n ↦ ?_)
  let r := n % 2 ^ ℓ
  have hr : r < 2 ^ ℓ := Nat.mod_lt n (pow_pos (by decide) ℓ)
  obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c ℓ r).mp (hterm r hr)
  have h1 : 2 ^ ℓ * (n / 2 ^ ℓ) + r = n := Nat.div_add_mod n (2 ^ ℓ)
  rw [← h1, hv (n / 2 ^ ℓ)]
  exact isTerminalNode_val_ne_top ha hv

end ValuationTree

section BinaryDigits

/-- Every $2$-adic integer $x \in \mathbb{Z}_2$ admits a unique binary digit series representation
$x = \sum_{i=0}^{\infty} \alpha_i 2^i$ with digits $\alpha_i \in \{0, 1\}$. -/
theorem padicInt_two_binary_digit_expansion (x : ℤ_[2]) :
    HasSum (fun i : ℕ ↦ (x.digit i : ℤ_[2]) * 2 ^ i) x ∧
      (∀ i : ℕ, x.digit i = 0 ∨ x.digit i = 1) ∧
      ∀ α : ℕ → ℕ, (∀ i : ℕ, α i = 0 ∨ α i = 1) →
        HasSum (fun i : ℕ ↦ (α i : ℤ_[2]) * 2 ^ i) x → ∀ i : ℕ, α i = x.digit i := by
  refine ⟨?_, fun i ↦ ?_, fun α hα hsum i ↦ ?_⟩
  · exact PadicInt.hasSum_digit_mul_pow x
  · have hlt : x.digit i < 2 := PadicInt.digit_lt x i
    omega
  · have hα_lt : ∀ n : ℕ, α n < 2 := fun n ↦ by
      rcases hα n with h0 | h1 <;> omega
    have htsum : (∑' k : ℕ, (α k : ℤ_[2]) * ((2 : ℕ) : ℤ_[2]) ^ k) = x := by
      exact hsum.tsum_eq
    have hdig := PadicInt.digit_tsum_natCast_mul_pow (p := 2) hα_lt i
    rw [htsum] at hdig
    exact hdig.symm

end BinaryDigits

end Papers.arxiv_2012_10332
