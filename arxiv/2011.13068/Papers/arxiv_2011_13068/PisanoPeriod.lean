module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Moss and Tom Ward,
"Fibonacci along even powers is (almost) realizable", arXiv:2011.13068 (v1),
https://arxiv.org/abs/2011.13068 (published in Fibonacci Quarterly 60 (2022),
no. 1, 40-47). Original paper copyright (c) 2020 Patrick Moss and Tom Ward,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Lattice.Nat

import PaperLib.NumberTheory.LehmerSequence.LucasBridge
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Modular Periods of the Fibonacci Sequence

This module formalizes Section 2 ("Modular periods of the Fibonacci sequence") of Patrick Moss and
Tom Ward, *Fibonacci along even powers is (almost) realizable* (`arXiv:2011.13068v1`), under
standard Lean axioms.

We define the Pisano period $\ell(m)$ (`Nat.pisanoPeriod`) and modular Fibonacci residue sequence
(`Nat.fibModSeq`), establish Wall's prime divisibility and prime-power lifting theorems via
`PaperLib.NumberTheory.LehmerSequence.LucasBridge` and $2 \times 2$ integer Fibonacci matrix
filtrations, and prove the prime-power divisibility $\ell(p^n) \mid p^n(p^2 - 1)$ and even-power
exponent-shift congruences modulo $p^k$ and $2^{k + 1}$.

## Main declarations

* Pisano period API: `Nat.pisanoPeriod`, `Nat.pisanoPeriod_def`, `Nat.pisanoPeriod_zero`,
  `Nat.pisanoPeriod_one`, `Nat.pisanoPeriod_pos`, `Nat.fib_add_pisanoPeriod_modEq`,
  `Nat.fib_add_mul_pisanoPeriod_modEq`, `Nat.pisanoPeriod_dvd_iff`,
  `Nat.pisanoPeriod_dvd_iff_fib_modEq`, `Nat.pisanoPeriod_dvd_of_dvd`, `Nat.pisanoPeriod_two`,
  `Nat.pisanoPeriod_four`, `Nat.pisanoPeriod_five`, `Nat.pisanoPeriod_twenty_five_ne`.
* Wall's theorem on prime and prime-power periods:
  `Nat.pisanoPeriod_dvd_sub_one_of_mod_ten`,
  `Nat.pisanoPeriod_dvd_two_mul_add_one_of_mod_ten`,
  `Nat.exists_isGreatest_pisanoPeriod_prime_pow_eq`,
  `Nat.pisanoPeriod_prime_pow_of_isGreatest`, `Nat.pisanoPeriod_prime_pow_of_ne`.
* Prime-square divisibility and $p = 5$ specialization:
  `Nat.not_pisanoPeriod_five_dvd_sq_sub_one`, `Nat.pisanoPeriod_prime_dvd_sq_sub_one`,
  `Nat.pisanoPeriod_five_pow`.
* Monotonicity and prime-power divisibility:
  `Nat.pisanoPeriod_prime_pow_le_succ`, `Nat.exists_pisanoPeriod_prime_pow_eq`,
  `Nat.pisanoPeriod_prime_pow_dvd`.
* Modular residue sequences and even-power shift congruences:
  `Nat.fibModSeq`, `Nat.fibModSeq_def`, `Nat.fibModSeq_apply`, `Nat.fibModSeq_lt`,
  `Nat.fibModSeq_add_mul_pisanoPeriod`, `Nat.fib_prime_pow_two_mul_add_modEq`,
  `Nat.fib_two_pow_two_mul_add_modEq`.

## Source correspondence

* Section 2, unnumbered display defining $\ell(m)$: `Nat.pisanoPeriod`.
* Section 2, Wall's Theorem (`\begin{walltheorem}`):
  * `\label{Wall1}`: `Nat.pisanoPeriod_dvd_sub_one_of_mod_ten`.
  * `\label{Wall2}`: `Nat.pisanoPeriod_dvd_two_mul_add_one_of_mod_ten`.
  * `\label{Wall3}`: `Nat.pisanoPeriod_prime_pow_of_ne`.
  * `\label{Wall4}`: `Nat.exists_isGreatest_pisanoPeriod_prime_pow_eq`,
    `Nat.pisanoPeriod_prime_pow_of_isGreatest`.
* Section 2, `\label{Wall5}`: `Nat.not_pisanoPeriod_five_dvd_sq_sub_one`,
  `Nat.pisanoPeriod_prime_dvd_sq_sub_one`, `Nat.pisanoPeriod_five_pow`.
* Section 2, `\label{Wall6}`: `Nat.pisanoPeriod_prime_pow_le_succ`.
* Section 2, Lemma 4 (`\label{lemmaDefiningsofn1}`): `Nat.exists_pisanoPeriod_prime_pow_eq`.
* Section 2, `\label{Wall7}` (Equation (6)): `Nat.pisanoPeriod_prime_pow_dvd`.
* Section 2, `\label{Wall9}` (Equation (7)): `Nat.fibModSeq`, `Nat.fibModSeq_add_mul_pisanoPeriod`.
* Section 2, Lemma 5 (`\label{lemmaPeopleNeedToKnowYoureIndependent}`):
  `Nat.fib_prime_pow_two_mul_add_modEq`.
* Section 2, `\label{Wall10}` (Equation (8)): `Nat.fib_two_pow_two_mul_add_modEq`.
-/

public section

namespace Papers.«arxiv_2011_13068»

namespace Nat

/-! ### Part 1: Pisano Period $\ell(m)$ -/

/-- Modular period (Pisano period) $\ell(m)$ of the Fibonacci sequence modulo $m$: for $m \ge 1$,
the least positive integer $d$ such that $F_{n + d} \equiv F_n \pmod{m}$ for all $n \ge 1$, and $0$
when $m = 0$. -/
@[expose] noncomputable def pisanoPeriod (m : ℕ) : ℕ :=
  if 1 ≤ m then sInf {d : ℕ | 1 ≤ d ∧ ∀ n : ℕ, 1 ≤ n → Nat.fib (n + d) ≡ Nat.fib n [MOD m]} else 0

/-- Definitional unfolding of `Nat.pisanoPeriod`. -/
theorem pisanoPeriod_def (m : ℕ) :
    pisanoPeriod m =
      if 1 ≤ m then sInf {d : ℕ | 1 ≤ d ∧ ∀ n : ℕ, 1 ≤ n → Nat.fib (n + d) ≡ Nat.fib n [MOD m]}
      else 0 :=
  rfl

@[simp, grind =]
theorem pisanoPeriod_zero : pisanoPeriod 0 = 0 := by
  simp [pisanoPeriod_def]

@[simp, grind =]
theorem pisanoPeriod_one : pisanoPeriod 1 = 1 := by
  simp only [pisanoPeriod_def, le_rfl, ↓reduceIte]
  have hmem : 1 ∈ {d : ℕ | 1 ≤ d ∧ ∀ n : ℕ, 1 ≤ n → Nat.fib (n + d) ≡ Nat.fib n [MOD 1]} :=
    ⟨le_rfl, fun _ _ ↦ Nat.modEq_one⟩
  exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).1

private lemma fib_modEq_step_down {m d k : ℕ}
    (h1 : Nat.fib (k + 1 + d) ≡ Nat.fib (k + 1) [MOD m])
    (h2 : Nat.fib (k + 2 + d) ≡ Nat.fib (k + 2) [MOD m]) :
    Nat.fib (k + d) ≡ Nat.fib k [MOD m] := by
  rw [← Int.natCast_modEq_iff] at h1 h2 ⊢
  have heq1 : (Nat.fib (k + d) : ℤ) = (Nat.fib (k + 2 + d) : ℤ) - (Nat.fib (k + 1 + d) : ℤ) := by
    rw [show k + 2 + d = (k + d) + 2 by omega, show k + 1 + d = (k + d) + 1 by omega,
      Nat.fib_add_two]
    push_cast
    ring
  have heq2 : (Nat.fib k : ℤ) = (Nat.fib (k + 2) : ℤ) - (Nat.fib (k + 1) : ℤ) := by
    rw [Nat.fib_add_two]
    push_cast
    ring
  rw [heq1, heq2]
  exact h2.sub h1

private lemma fib_modEq_zero_one_of_at {m d i : ℕ}
    (hi0 : Nat.fib (i + d) ≡ Nat.fib i [MOD m])
    (hi1 : Nat.fib (i + 1 + d) ≡ Nat.fib (i + 1) [MOD m]) :
    Nat.fib d ≡ 0 [MOD m] ∧ Nat.fib (d + 1) ≡ 1 [MOD m] := by
  induction i with
  | zero =>
    simpa [add_comm] using And.intro hi0 hi1
  | succ k ih =>
    have hk0 : Nat.fib (k + d) ≡ Nat.fib k [MOD m] :=
      fib_modEq_step_down hi0 (by simpa [show k + 2 + d = k + 1 + 1 + d by omega] using hi1)
    exact ih hk0 hi0

private lemma fib_add_modEq_of_zero_one {m d : ℕ}
    (h0 : Nat.fib d ≡ 0 [MOD m]) (h1 : Nat.fib (d + 1) ≡ 1 [MOD m]) (n : ℕ) :
    Nat.fib (n + d) ≡ Nat.fib n [MOD m] := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa [add_comm] using h1
  | more k ih0 ih1 =>
    rw [show k + 2 + d = (k + d) + 2 by omega, Nat.fib_add_two, Nat.fib_add_two,
      show k + d + 1 = k + 1 + d by omega]
    exact ih0.add ih1

private lemma nonempty_pisanoPeriodSet {m : ℕ} (hm : 1 ≤ m) :
    {d : ℕ | 1 ≤ d ∧ ∀ n : ℕ, 1 ≤ n → Nat.fib (n + d) ≡ Nat.fib n [MOD m]}.Nonempty := by
  let f : Fin (m * m + 1) → Fin m × Fin m := fun i ↦
    (⟨Nat.fib i.1 % m, Nat.mod_lt _ hm⟩, ⟨Nat.fib (i.1 + 1) % m, Nat.mod_lt _ hm⟩)
  have hcard : Fintype.card (Fin m × Fin m) < Fintype.card (Fin (m * m + 1)) := by
    simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hpair : ∀ a b : Fin (m * m + 1), a.1 < b.1 → f a = f b →
      1 ≤ b.1 - a.1 ∧ ∀ n : ℕ, 1 ≤ n → Nat.fib (n + (b.1 - a.1)) ≡ Nat.fib n [MOD m] := by
    intro a b hab heq
    have hfst : Nat.fib (a.1 + (b.1 - a.1)) ≡ Nat.fib a.1 [MOD m] := by
      have h1 : (f a).1.1 = (f b).1.1 := congrArg (fun p ↦ p.1.1) heq
      simpa [f, Nat.ModEq, Nat.add_sub_of_le hab.le] using h1.symm
    have hsnd : Nat.fib (a.1 + 1 + (b.1 - a.1)) ≡ Nat.fib (a.1 + 1) [MOD m] := by
      have h2 : (f a).2.1 = (f b).2.1 := congrArg (fun p ↦ p.2.1) heq
      have hidx : a.1 + 1 + (b.1 - a.1) = b.1 + 1 := by omega
      simpa [f, Nat.ModEq, hidx] using h2.symm
    obtain ⟨h0, h1⟩ := fib_modEq_zero_one_of_at hfst hsnd
    exact ⟨by omega, fun n _ ↦ fib_add_modEq_of_zero_one h0 h1 n⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact ⟨j.1 - i.1, hpair i j hlt hfeq⟩
  · exact ⟨i.1 - j.1, hpair j i hgt hfeq.symm⟩

private lemma pisanoPeriod_spec {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ pisanoPeriod m ∧ ∀ n : ℕ, 1 ≤ n → Nat.fib (n + pisanoPeriod m) ≡ Nat.fib n [MOD m] := by
  simp only [pisanoPeriod_def, hm, ↓reduceIte]
  exact Nat.sInf_mem (nonempty_pisanoPeriodSet hm)

private lemma pisanoPeriod_le_of_modEq {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (h : ∀ n : ℕ, 1 ≤ n → Nat.fib (n + d) ≡ Nat.fib n [MOD m]) :
    pisanoPeriod m ≤ d := by
  simp only [pisanoPeriod_def, hm, ↓reduceIte]
  exact Nat.sInf_le ⟨hd, h⟩

/-- Positivity of the Pisano period: $1 \le \ell(m)$ for every $m \ge 1$. -/
theorem pisanoPeriod_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ pisanoPeriod m :=
  (pisanoPeriod_spec hm).1

/-- Modular periodicity of the Fibonacci sequence: $F_{n + \ell(m)} \equiv F_n \pmod{m}$ for every
$m \ge 1$ and every $n \ge 0$. -/
theorem fib_add_pisanoPeriod_modEq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Nat.fib (n + pisanoPeriod m) ≡ Nat.fib n [MOD m] := by
  have hspec := (pisanoPeriod_spec hm).2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fib_modEq_step_down (k := 0) (hspec 1 le_rfl) (hspec 2 (by decide))
  · exact hspec n hn

/-- Iterated modular periodicity: $F_{n + j \ell(m)} \equiv F_n \pmod{m}$ for every $m \ge 1$ and
all $n, j \in \mathbb{N}$. -/
theorem fib_add_mul_pisanoPeriod_modEq {m : ℕ} (hm : 1 ≤ m) (n j : ℕ) :
    Nat.fib (n + j * pisanoPeriod m) ≡ Nat.fib n [MOD m] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [show n + (j + 1) * pisanoPeriod m = (n + j * pisanoPeriod m) + pisanoPeriod m by ring]
    exact (fib_add_pisanoPeriod_modEq hm _).trans ih

/-- Divisibility characterization of the Pisano period: for $m \ge 1$, $\ell(m) \mid d$ if and only
if $F_{n + d} \equiv F_n \pmod{m}$ for every $n \ge 1$. -/
theorem pisanoPeriod_dvd_iff {m d : ℕ} (hm : 1 ≤ m) :
    pisanoPeriod m ∣ d ↔ ∀ n : ℕ, 1 ≤ n → Nat.fib (n + d) ≡ Nat.fib n [MOD m] := by
  refine ⟨fun ⟨j, hj⟩ n _ ↦ ?_, fun hd ↦ ?_⟩
  · rw [hj, mul_comm]
    exact fib_add_mul_pisanoPeriod_modEq hm n j
  · let L := pisanoPeriod m
    have hL : 1 ≤ L := pisanoPeriod_pos hm
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hr_ne
    have hr_pos : 1 ≤ d % L := Nat.pos_of_ne_zero hr_ne
    have hr_lt : d % L < L := Nat.mod_lt d hL
    have hr_per : ∀ n : ℕ, 1 ≤ n → Nat.fib (n + d % L) ≡ Nat.fib n [MOD m] := by
      intro n hn
      have hmul := fib_add_mul_pisanoPeriod_modEq hm (n + d % L) (d / L)
      have hdiv : n + d % L + d / L * L = n + d := by
        calc n + d % L + d / L * L = n + (d % L + d / L * L) := by ring
          _ = n + d := by rw [Nat.mod_add_div']
      rw [hdiv] at hmul
      exact hmul.symm.trans (hd n hn)
    exact (pisanoPeriod_le_of_modEq hm hr_pos hr_per).not_gt hr_lt

/-- Two-term divisibility criterion for the Pisano period: for $m \ge 1$, $\ell(m) \mid d$ if and
only if $m \mid F_d$ and $F_{d + 1} \equiv 1 \pmod{m}$. -/
theorem pisanoPeriod_dvd_iff_fib_modEq {m d : ℕ} (hm : 1 ≤ m) :
    pisanoPeriod m ∣ d ↔ m ∣ Nat.fib d ∧ Nat.fib (d + 1) ≡ 1 [MOD m] := by
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨hd0, hd1⟩ ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · have h0 := fib_add_mul_pisanoPeriod_modEq hm 0 j
      rw [zero_add, mul_comm, ← hj, Nat.fib_zero] at h0
      exact Nat.modEq_zero_iff_dvd.mp h0
    · have h1 := fib_add_mul_pisanoPeriod_modEq hm 1 j
      simpa [add_comm 1, mul_comm j, ← hj] using h1
  · rw [pisanoPeriod_dvd_iff hm]
    intro n _
    exact fib_add_modEq_of_zero_one (Nat.modEq_zero_iff_dvd.mpr hd0) hd1 n

/-- Modulus-monotonicity in divisibility form: if $1 \le m_1$, $1 \le m_2$, and $m_1 \mid m_2$,
then $\ell(m_1) \mid \ell(m_2)$. -/
theorem pisanoPeriod_dvd_of_dvd {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hdvd : m₁ ∣ m₂) :
    pisanoPeriod m₁ ∣ pisanoPeriod m₂ := by
  rw [pisanoPeriod_dvd_iff hm₁]
  intro n _
  exact (fib_add_pisanoPeriod_modEq hm₂ n).of_dvd hdvd

/-- Evaluation $\ell(2) = 3$. -/
@[simp]
theorem pisanoPeriod_two : pisanoPeriod 2 = 3 := by
  have hdvd3 : pisanoPeriod 2 ∣ 3 :=
    (pisanoPeriod_dvd_iff_fib_modEq (by decide)).mpr (by decide)
  have hne1 : pisanoPeriod 2 ≠ 1 := fun h1 ↦ by
    have hdvd1 : pisanoPeriod 2 ∣ 1 := ⟨1, by omega⟩
    have h := (pisanoPeriod_dvd_iff_fib_modEq (m := 2) (d := 1) (by decide)).mp hdvd1
    revert h; decide
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd3 with h1 | h3
  · exact absurd h1 hne1
  · exact h3

/-- Evaluation $\ell(4) = 6$. -/
theorem pisanoPeriod_four : pisanoPeriod 4 = 6 := by
  have hdvd6 : pisanoPeriod 4 ∣ 6 :=
    (pisanoPeriod_dvd_iff_fib_modEq (by decide)).mpr (by decide)
  have h3dvd : 3 ∣ pisanoPeriod 4 := by
    simpa only [pisanoPeriod_two] using
      pisanoPeriod_dvd_of_dvd (m₁ := 2) (m₂ := 4) (by decide) (by decide) (by decide)
  have hne3 : pisanoPeriod 4 ≠ 3 := fun h3 ↦ by
    have hdvd3 : pisanoPeriod 4 ∣ 3 := ⟨1, by omega⟩
    have h := (pisanoPeriod_dvd_iff_fib_modEq (m := 4) (d := 3) (by decide)).mp hdvd3
    revert h; decide
  have hpos : 1 ≤ pisanoPeriod 4 := pisanoPeriod_pos (by decide)
  have hle : pisanoPeriod 4 ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
  omega

/-- Evaluation $\ell(5) = 20$. -/
@[simp]
theorem pisanoPeriod_five : pisanoPeriod 5 = 20 := by
  have hdvd20 : pisanoPeriod 5 ∣ 20 :=
    (pisanoPeriod_dvd_iff_fib_modEq (by decide)).mpr (by decide)
  have hndvd4 : ¬ (pisanoPeriod 5 ∣ 4) := by
    rw [pisanoPeriod_dvd_iff_fib_modEq (by decide)]
    decide
  have hndvd10 : ¬ (pisanoPeriod 5 ∣ 10) := by
    rw [pisanoPeriod_dvd_iff_fib_modEq (by decide)]
    decide
  have hpos : 1 ≤ pisanoPeriod 5 := pisanoPeriod_pos (by decide)
  have hle : pisanoPeriod 5 ≤ 20 := Nat.le_of_dvd (by decide) hdvd20
  by_contra hne
  have hcase : pisanoPeriod 5 ∣ 4 ∨ pisanoPeriod 5 ∣ 10 := by
    interval_cases pisanoPeriod 5 <;> simp_all
  exact hcase.elim hndvd4 hndvd10

/-- Non-equality $\ell(25) \ne \ell(5)$ ($25 \nmid F_{20} = 6765$). -/
theorem pisanoPeriod_twenty_five_ne : pisanoPeriod 25 ≠ pisanoPeriod 5 := by
  rw [pisanoPeriod_five]
  intro h20
  have hdvd : pisanoPeriod 25 ∣ 20 := ⟨1, by omega⟩
  have h25 : 25 ∣ Nat.fib 20 := ((pisanoPeriod_dvd_iff_fib_modEq (by decide)).mp hdvd).1
  revert h25; decide

/-! ### Part 2: Wall's Theorem on Prime and Prime-Power Periods -/

private lemma lucasSeqInt_fib (n : ℕ) : lucasSeqInt 1 (-1) n = (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [lucasSeqInt_add_two, ih0, ih1, Nat.fib_add_two]
    push_cast
    ring

private lemma legendreSym_five_of_mod_ten_one_or_nine {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hmod : p % 10 = 1 ∨ p % 10 = 9) : @legendreSym p ⟨hp⟩ 5 = 1 := by
  let hp_fact : Fact p.Prime := ⟨hp⟩
  let h5_fact : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl,
    @legendreSym.quadratic_reciprocity_one_mod_four 5 p h5_fact hp_fact rfl hp_odd,
    @legendreSym.mod 5 h5_fact p]
  have hp5 : (p : ℤ) % (5 : ℕ) = 1 ∨ (p : ℤ) % (5 : ℕ) = 4 := by omega
  rcases hp5 with h1 | h4 <;> [rw [h1]; rw [h4]] <;> decide

private lemma legendreSym_five_of_mod_ten_three_or_seven {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hmod : p % 10 = 3 ∨ p % 10 = 7) : @legendreSym p ⟨hp⟩ 5 = -1 := by
  let hp_fact : Fact p.Prime := ⟨hp⟩
  let h5_fact : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl,
    @legendreSym.quadratic_reciprocity_one_mod_four 5 p h5_fact hp_fact rfl hp_odd,
    @legendreSym.mod 5 h5_fact p]
  have hp5 : (p : ℤ) % (5 : ℕ) = 2 ∨ (p : ℤ) % (5 : ℕ) = 3 := by omega
  rcases hp5 with h2 | h3 <;> [rw [h2]; rw [h3]] <;> decide

/-- For any odd prime $p \equiv \pm 1 \pmod{10}$, $\ell(p) \mid p - 1$. -/
theorem pisanoPeriod_dvd_sub_one_of_mod_ten {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hmod : p % 10 = 1 ∨ p % 10 = 9) : pisanoPeriod p ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpQ : ¬ (p : ℤ) ∣ (-1 : ℤ) := fun h ↦
    hp.not_dvd_one (Int.natCast_dvd_natCast.mp (dvd_neg.mp h))
  have hleg : legendreSym p (1 ^ 2 - 4 * (-1)) = 1 := by
    simpa using legendreSym_five_of_mod_ten_one_or_nine hp hp_odd hmod
  have hrank := IsLucasPair.lucasRank_dvd_sub_one_of_legendreSym_eq_one
    fibLehmerZeta fibLehmerEta hp_odd hpQ hleg
  have hdvd_sub1 : p ∣ Nat.fib (p - 1) := by
    have hz := (IsLucasPair.dvd_lucasSeqInt_iff fibLehmerZeta fibLehmerEta hp hpQ (p - 1)).mpr hrank
    rw [lucasSeqInt_fib] at hz
    exact Int.natCast_dvd_natCast.mp hz
  have hdvd_p : (p : ℤ) ∣ (Nat.fib p : ℤ) - 1 := by
    have hc := IsLucasPair.dvd_lucasSeqInt_prime_sub_legendreSym
      fibLehmerZeta fibLehmerEta (P := 1) (Q := -1) hp_odd
    rwa [lucasSeqInt_fib, hleg] at hc
  rw [pisanoPeriod_dvd_iff_fib_modEq hp.one_lt.le]
  refine ⟨hdvd_sub1, ?_⟩
  rw [Nat.sub_add_cancel hp.one_lt.le, ← Int.natCast_modEq_iff]
  exact Int.modEq_iff_dvd.mpr (by simpa [sub_eq_neg_add] using dvd_neg.mpr hdvd_p)

/-- For any odd prime $p \equiv \pm 3 \pmod{10}$, $\ell(p) \mid 2(p + 1)$. -/
theorem pisanoPeriod_dvd_two_mul_add_one_of_mod_ten {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hmod : p % 10 = 3 ∨ p % 10 = 7) : pisanoPeriod p ∣ 2 * (p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpQ : ¬ (p : ℤ) ∣ (-1 : ℤ) := fun h ↦
    hp.not_dvd_one (Int.natCast_dvd_natCast.mp (dvd_neg.mp h))
  have hleg : legendreSym p (1 ^ 2 - 4 * (-1)) = -1 := by
    simpa using legendreSym_five_of_mod_ten_three_or_seven hp hp_odd hmod
  have hrank := IsLucasPair.lucasRank_dvd_add_one_of_legendreSym_eq_neg_one
    fibLehmerZeta fibLehmerEta hp_odd hpQ hleg
  have hdvd_add1 : p ∣ Nat.fib (p + 1) := by
    have hz := (IsLucasPair.dvd_lucasSeqInt_iff fibLehmerZeta fibLehmerEta hp hpQ (p + 1)).mpr hrank
    rw [lucasSeqInt_fib] at hz
    exact Int.natCast_dvd_natCast.mp hz
  have hfp : (Nat.fib p : ℤ) ≡ -1 [ZMOD p] := by
    have hc := IsLucasPair.dvd_lucasSeqInt_prime_sub_legendreSym
      fibLehmerZeta fibLehmerEta (P := 1) (Q := -1) hp_odd
    rw [lucasSeqInt_fib, hleg] at hc
    exact (Int.modEq_iff_dvd.mpr hc).symm
  rw [pisanoPeriod_dvd_iff_fib_modEq hp.one_lt.le]
  refine ⟨?_, ?_⟩
  · rw [Nat.fib_two_mul (p + 1)]
    exact dvd_mul_of_dvd_left hdvd_add1 _
  · rw [Nat.fib_two_mul_add_one (p + 1), ← Int.natCast_modEq_iff]
    have hfp1 : (Nat.fib (p + 1) : ℤ) ≡ 0 [ZMOD p] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hdvd_add1)
    have hfp2 : (Nat.fib (p + 2) : ℤ) ≡ -1 [ZMOD p] := by
      rw [Nat.fib_add_two]
      push_cast
      simpa using hfp.add hfp1
    push_cast
    simpa using (hfp2.pow 2).add (hfp1.pow 2)

/-- The $2 \times 2$ integer Fibonacci transition matrix
$\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$. -/
private def fibMat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1

private lemma fibMat_entries :
    fibMat 0 0 = 1 ∧ fibMat 0 1 = 1 ∧ fibMat 1 0 = 1 ∧ fibMat 1 1 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma fibMat_pow_succ_entries (k : ℕ) :
    (fibMat ^ (k + 1)) 0 0 = (Nat.fib (k + 2) : ℤ) ∧
    (fibMat ^ (k + 1)) 0 1 = (Nat.fib (k + 1) : ℤ) ∧
    (fibMat ^ (k + 1)) 1 0 = (Nat.fib (k + 1) : ℤ) ∧
    (fibMat ^ (k + 1)) 1 1 = (Nat.fib k : ℤ) := by
  induction k with
  | zero =>
    simp [fibMat]
  | succ k ih =>
    obtain ⟨h00, h01, h10, h11⟩ := ih
    obtain ⟨m00, m01, m10, m11⟩ := fibMat_entries
    rw [pow_succ fibMat (k + 1)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, m00, m10, @Nat.fib_add_two (k + 1)]
      push_cast; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, m01, m11]
      ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, h10, h11, m00, m10, Nat.fib_add_two]
      push_cast; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, h10, h11, m01, m11]
      ring

private lemma pisanoPeriod_dvd_iff_exists_fibMat_pow_eq {m d : ℕ} (hm : 1 ≤ m) :
    pisanoPeriod m ∣ d ↔ ∃ B : Matrix (Fin 2) (Fin 2) ℤ, fibMat ^ d = 1 + (m : ℤ) • B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ dvd_zero _⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
    obtain ⟨h00, h01, h10, h11⟩ := fibMat_pow_succ_entries k
    rw [pisanoPeriod_dvd_iff_fib_modEq hm]
    refine ⟨fun ⟨hdvd0, hmod1⟩ ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
    · obtain ⟨q0, hq0⟩ : (m : ℤ) ∣ (Nat.fib (k + 1) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd0
      obtain ⟨q1, hq1⟩ : (m : ℤ) ∣ (Nat.fib (k + 2) : ℤ) - 1 :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod1).symm
      obtain ⟨q2, hq2⟩ : (m : ℤ) ∣ (Nat.fib k : ℤ) - 1 := by
        have hsub : (Nat.fib k : ℤ) - 1 = ((Nat.fib (k + 2) : ℤ) - 1) - (Nat.fib (k + 1) : ℤ) := by
          rw [Nat.fib_add_two]; push_cast; ring
        rw [hsub]
        exact _root_.dvd_sub ⟨q1, hq1⟩ ⟨q0, hq0⟩
      let B : Matrix (Fin 2) (Fin 2) ℤ :=
        Matrix.of fun i j ↦ if i = 0 then (if j = 0 then q1 else q0) else (if j = 0 then q0 else q2)
      refine ⟨B, ?_⟩
      ext i j
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j
      · change (fibMat ^ (k + 1)) 0 0 = 1 + (m : ℤ) * q1
        linarith [h00, hq1]
      · change (fibMat ^ (k + 1)) 0 1 = 0 + (m : ℤ) * q0
        linarith [h01, hq0]
      · change (fibMat ^ (k + 1)) 1 0 = 0 + (m : ℤ) * q0
        linarith [h10, hq0]
      · change (fibMat ^ (k + 1)) 1 1 = 1 + (m : ℤ) * q2
        linarith [h11, hq2]
    · have e01 : (fibMat ^ (k + 1)) 0 1 = (m : ℤ) * B 0 1 := by
        have h := congr_fun₂ hB 0 1
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
        have h1_01 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := rfl
        linarith
      have e00 : (fibMat ^ (k + 1)) 0 0 - 1 = (m : ℤ) * B 0 0 := by
        have h := congr_fun₂ hB 0 0
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
        have h1_00 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := rfl
        linarith
      rw [h01] at e01
      rw [h00] at e00
      refine ⟨Int.natCast_dvd_natCast.mp ⟨B 0 1, e01⟩, ?_⟩
      rw [← Int.natCast_modEq_iff]
      exact (Int.modEq_iff_dvd.mpr ⟨B 0 0, e00⟩).symm

/-- For every prime $p$, the set $\{s \in \mathbb{N} \mid 1 \le s \wedge \ell(p^s) = \ell(p)\}$
admits a greatest element $t \ge 1$. -/
theorem exists_isGreatest_pisanoPeriod_prime_pow_eq {p : ℕ} (hp : p.Prime) :
    ∃ t : ℕ, IsGreatest {s : ℕ | 1 ≤ s ∧ pisanoPeriod (p ^ s) = pisanoPeriod p} t := by
  let S : Set ℕ := {s : ℕ | 1 ≤ s ∧ pisanoPeriod (p ^ s) = pisanoPeriod p}
  have h1 : 1 ∈ S := ⟨le_rfl, by simp⟩
  have hL_pos : 1 ≤ pisanoPeriod p := pisanoPeriod_pos hp.one_lt.le
  have hfib_pos : 0 < Nat.fib (pisanoPeriod p) := Nat.fib_pos.mpr hL_pos
  have hbdd : BddAbove S := by
    refine ⟨Nat.fib (pisanoPeriod p), fun s hs ↦ ?_⟩
    have hps_pos : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
    have hdvd_L : pisanoPeriod (p ^ s) ∣ pisanoPeriod p := ⟨1, by rw [hs.2, mul_one]⟩
    have hdvd_fib : p ^ s ∣ Nat.fib (pisanoPeriod p) :=
      ((pisanoPeriod_dvd_iff_fib_modEq hps_pos).mp hdvd_L).1
    have hpow_le : p ^ s ≤ Nat.fib (pisanoPeriod p) := Nat.le_of_dvd hfib_pos hdvd_fib
    exact (s.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le s)).trans hpow_le
  exact ⟨sSup S, Nat.sSup_mem ⟨1, h1⟩ hbdd, fun _ hx ↦ le_csSup hbdd hx⟩

private lemma fibMat_pow_two_lifting (k : ℕ) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ¬ (2 : ℤ) ∣ M 0 0 ∧
      fibMat ^ (3 * 2 ^ (k + 1)) = 1 + ((2 : ℤ) ^ (k + 2)) • M := by
  induction k with
  | zero =>
    refine ⟨fibMat ^ 3, ?_, ?_⟩
    · obtain ⟨h00, _, _, _⟩ := fibMat_pow_succ_entries 2
      rw [h00]; decide
    · obtain ⟨h6_00, h6_01, h6_10, h6_11⟩ := fibMat_pow_succ_entries 5
      obtain ⟨h3_00, h3_01, h3_10, h3_11⟩ := fibMat_pow_succ_entries 2
      ext i j
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j
      · change (fibMat ^ 6) 0 0 = 1 + (2 : ℤ) ^ 2 * (fibMat ^ 3) 0 0
        rw [show (6 : ℕ) = 5 + 1 by rfl, show (3 : ℕ) = 2 + 1 by rfl, h6_00, h3_00]; decide
      · change (fibMat ^ 6) 0 1 = 0 + (2 : ℤ) ^ 2 * (fibMat ^ 3) 0 1
        rw [show (6 : ℕ) = 5 + 1 by rfl, show (3 : ℕ) = 2 + 1 by rfl, h6_01, h3_01]; decide
      · change (fibMat ^ 6) 1 0 = 0 + (2 : ℤ) ^ 2 * (fibMat ^ 3) 1 0
        rw [show (6 : ℕ) = 5 + 1 by rfl, show (3 : ℕ) = 2 + 1 by rfl, h6_10, h3_10]; decide
      · change (fibMat ^ 6) 1 1 = 1 + (2 : ℤ) ^ 2 * (fibMat ^ 3) 1 1
        rw [show (6 : ℕ) = 5 + 1 by rfl, show (3 : ℕ) = 2 + 1 by rfl, h6_11, h3_11]; decide
  | succ k ih =>
    obtain ⟨M, hodd, hpow⟩ := ih
    let M' : Matrix (Fin 2) (Fin 2) ℤ := M + ((2 : ℤ) ^ (k + 1)) • (M * M)
    refine ⟨M', ?_, ?_⟩
    · intro hdvd
      have h2_pow : (2 : ℤ) ∣ (2 : ℤ) ^ (k + 1) * (M * M) 0 0 :=
        dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero k)) _
      have hM00 : M 0 0 = M' 0 0 - (2 : ℤ) ^ (k + 1) * (M * M) 0 0 := by
        change M 0 0 = (M + ((2 : ℤ) ^ (k + 1)) • (M * M)) 0 0 - (2 : ℤ) ^ (k + 1) * (M * M) 0 0
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hM00] at hodd
      exact hodd (_root_.dvd_sub hdvd h2_pow)
    · have hexp : 3 * 2 ^ (k + 2) = (3 * 2 ^ (k + 1)) * 2 := by ring
      rw [hexp, pow_mul, hpow, sq]
      ext i j
      simp only [M', mul_add, add_mul, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring

private lemma pisanoPeriod_two_pow {n : ℕ} (hn : 1 ≤ n) :
    pisanoPeriod (2 ^ n) = 2 ^ (n - 1) * pisanoPeriod 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rcases eq_or_lt_of_le (show 2 ≤ n from hn2) with rfl | hn3
    · rw [pisanoPeriod_two]; exact pisanoPeriod_four
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
      obtain ⟨M, _, hpow_top⟩ := fibMat_pow_two_lifting (k + 1)
      obtain ⟨Mprev, hodd_prev, hpow_prev⟩ := fibMat_pow_two_lifting k
      have hm_pos : 1 ≤ 2 ^ (k + 3) := Nat.one_le_pow _ 2 (by decide)
      have hdvd_upper : pisanoPeriod (2 ^ (k + 3)) ∣ 3 * 2 ^ (k + 2) := by
        rw [pisanoPeriod_dvd_iff_exists_fibMat_pow_eq hm_pos]
        exact ⟨M, by simpa using hpow_top⟩
      have h3_dvd : 3 ∣ pisanoPeriod (2 ^ (k + 3)) := by
        simpa only [pisanoPeriod_two] using
          pisanoPeriod_dvd_of_dvd (m₁ := 2) (m₂ := 2 ^ (k + 3)) (by decide) hm_pos
            (dvd_pow_self 2 (by omega))
      have hnot_prev : ¬ pisanoPeriod (2 ^ (k + 3)) ∣ 3 * 2 ^ (k + 1) := by
        rw [pisanoPeriod_dvd_iff_exists_fibMat_pow_eq hm_pos]
        rintro ⟨C, hC⟩
        have hmat : ((2 : ℤ) ^ (k + 2)) • Mprev = (2 ^ (k + 3) : ℤ) • C :=
          add_left_cancel (hpow_prev.symm.trans hC)
        have heq := congr_fun₂ hmat 0 0
        rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at heq
        have hmul : (2 : ℤ) ^ (k + 2) * Mprev 0 0 = (2 : ℤ) ^ (k + 2) * (2 * C 0 0) := by
          rw [heq]; ring
        have h2ne : (2 : ℤ) ^ (k + 2) ≠ 0 := pow_ne_zero _ (by decide)
        exact hodd_prev ⟨C 0 0, mul_left_cancel₀ h2ne hmul⟩
      obtain ⟨q, hq⟩ := h3_dvd
      have hq_dvd : q ∣ 2 ^ (k + 2) :=
        (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp (hq ▸ hdvd_upper)
      obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hq_dvd
      have hj_eq : j = k + 2 := by
        by_contra hne
        have hj_lt : j ≤ k + 1 := by omega
        exact hnot_prev (hq ▸ Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 2 hj_lt))
      rw [pisanoPeriod_two, hq, hj_eq, show k + 3 - 1 = k + 2 by omega, mul_comm]

private lemma odd_prime_matrix_step {p s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hs : 1 ≤ s)
    (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ∃ B' : Matrix (Fin 2) (Fin 2) ℤ,
      (1 + ((p : ℤ) ^ s) • B) ^ p = 1 + ((p : ℤ) ^ (s + 1)) • B' ∧
      ∀ i j : Fin 2, (p : ℤ) ∣ B' i j - B i j := by
  let X : Matrix (Fin 2) (Fin 2) ℤ := ((p : ℤ) ^ s) • B
  have hcomm : Commute X 1 := Commute.one_right X
  have hexp : (1 + X) ^ p =
      ∑ j ∈ Finset.range (p + 1), ((p.choose j : ℤ) * (p : ℤ) ^ (s * j)) • (B ^ j) := by
    rw [add_comm 1 X, hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [X, one_pow, mul_one, smul_pow, pow_mul]
    rw [← nsmul_one (p.choose j), Algebra.mul_smul_comm, mul_one,
      ← natCast_zsmul, smul_smul]
  have hsplit :
      ∑ j ∈ Finset.range (p + 1), ((p.choose j : ℤ) * (p : ℤ) ^ (s * j)) • (B ^ j) =
        1 + ((p : ℤ) ^ (s + 1)) • B +
          ∑ j ∈ Finset.Ico 2 (p + 1), ((p.choose j : ℤ) * (p : ℤ) ^ (s * j)) • (B ^ j) := by
    have hp2 : 2 ≤ p + 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hp2, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_zero, pow_zero, mul_one, one_smul,
      Nat.choose_one_right, pow_one, add_assoc]
    rw [show (p : ℤ) * (p : ℤ) ^ s = (p : ℤ) ^ (s + 1) by ring]
  have hdvd_coeff : ∀ j ∈ Finset.Ico 2 (p + 1),
      (p : ℤ) ^ (s + 2) ∣ (p.choose j : ℤ) * (p : ℤ) ^ (s * j) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rcases eq_or_lt_of_le (show j ≤ p by omega) with hjp | hj_lt
    · rw [hjp]
      have hle : s + 2 ≤ s * p := by nlinarith
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _
    · have hp_ch : (p : ℤ) ∣ (p.choose j : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) hj_lt)
      have hle : s + 1 ≤ s * j := by nlinarith
      have hp_pw : (p : ℤ) ^ (s + 1) ∣ (p : ℤ) ^ (s * j) := pow_dvd_pow (p : ℤ) hle
      rw [show (p : ℤ) ^ (s + 2) = (p : ℤ) * (p : ℤ) ^ (s + 1) by ring]
      exact mul_dvd_mul hp_ch hp_pw
  let c : ℕ → ℤ := fun j ↦ ((p.choose j : ℤ) * (p : ℤ) ^ (s * j)) / (p : ℤ) ^ (s + 2)
  let C : Matrix (Fin 2) (Fin 2) ℤ := ∑ j ∈ Finset.Ico 2 (p + 1), c j • (B ^ j)
  have hsum_eq :
      ∑ j ∈ Finset.Ico 2 (p + 1), ((p.choose j : ℤ) * (p : ℤ) ^ (s * j)) • (B ^ j) =
        ((p : ℤ) ^ (s + 2)) • C := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [smul_smul, Int.mul_ediv_cancel' (hdvd_coeff j hj)]
  refine ⟨B + (p : ℤ) • C, ?_, fun i j ↦ ?_⟩
  · change (1 + X) ^ p = _
    rw [hexp, hsplit, hsum_eq, smul_add, smul_smul,
      show (p : ℤ) ^ (s + 1) * (p : ℤ) = (p : ℤ) ^ (s + 2) by ring, add_assoc]
  · rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left]
    exact dvd_mul_right (p : ℤ) (C i j)

private lemma odd_prime_matrix_tower {p t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ht : IsGreatest {s : ℕ | 1 ≤ s ∧ pisanoPeriod (p ^ s) = pisanoPeriod p} t) (k : ℕ) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℤ,
      fibMat ^ (p ^ k * pisanoPeriod p) = 1 + ((p : ℤ) ^ (t + k)) • B ∧
      ∃ i j : Fin 2, ¬ (p : ℤ) ∣ B i j := by
  let L := pisanoPeriod p
  induction k with
  | zero =>
    have hpt_pos : 1 ≤ p ^ t := Nat.one_le_pow t p hp.pos
    have hdvd_t : pisanoPeriod (p ^ t) ∣ L := ⟨1, by rw [ht.1.2, mul_one]⟩
    obtain ⟨B₀, hB₀_raw⟩ := (pisanoPeriod_dvd_iff_exists_fibMat_pow_eq hpt_pos).mp hdvd_t
    have hB₀_eq : fibMat ^ L = 1 + ((p : ℤ) ^ t) • B₀ := by
      simpa [Int.natCast_pow] using hB₀_raw
    refine ⟨B₀, by simpa using hB₀_eq, ?_⟩
    by_contra! hall_p
    have hpt1_pos : 1 ≤ p ^ (t + 1) := Nat.one_le_pow (t + 1) p hp.pos
    let C₀ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ B₀ i j / (p : ℤ)
    have hdvd_t1 : pisanoPeriod (p ^ (t + 1)) ∣ L := by
      rw [pisanoPeriod_dvd_iff_exists_fibMat_pow_eq hpt1_pos]
      refine ⟨C₀, ?_⟩
      rw [hB₀_eq]
      congr 1
      ext i j
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Int.natCast_pow]
      have hdiv := Int.mul_ediv_cancel' (hall_p i j)
      change (p : ℤ) ^ t * B₀ i j = (p : ℤ) ^ (t + 1) * (B₀ i j / (p : ℤ))
      rw [pow_succ, mul_assoc, hdiv]
    have hL_dvd : L ∣ pisanoPeriod (p ^ (t + 1)) :=
      pisanoPeriod_dvd_of_dvd hp.one_lt.le hpt1_pos (dvd_pow_self p (Nat.succ_ne_zero t))
    have heq_t1 : pisanoPeriod (p ^ (t + 1)) = L := Nat.dvd_antisymm hdvd_t1 hL_dvd
    have hle := ht.2 ⟨by omega, heq_t1⟩
    omega
  | succ k ih =>
    obtain ⟨B, hpow, i₀, j₀, hndvd⟩ := ih
    have htk : 1 ≤ t + k := by have := ht.1.1; omega
    obtain ⟨B', hstep, hcong⟩ := odd_prime_matrix_step hp hp3 htk B
    refine ⟨B', ?_, i₀, j₀, fun hpB' ↦ hndvd ?_⟩
    · rw [show p ^ (k + 1) * L = (p ^ k * L) * p by ring, pow_mul, hpow, hstep,
        show t + k + 1 = t + (k + 1) by omega]
    · have hsub : B i₀ j₀ = B' i₀ j₀ - (B' i₀ j₀ - B i₀ j₀) := by ring
      rw [hsub]
      exact _root_.dvd_sub hpB' (hcong i₀ j₀)

/-- Wall's prime-power period formula: if $t$ is the greatest positive integer with
$\ell(p^t) = \ell(p)$, then $\ell(p^n) = p^{n - t} \ell(p)$ for all $n \ge t$. -/
theorem pisanoPeriod_prime_pow_of_isGreatest {p t n : ℕ} (hp : p.Prime)
    (ht : IsGreatest {s : ℕ | 1 ≤ s ∧ pisanoPeriod (p ^ s) = pisanoPeriod p} t) (hn : t ≤ n) :
    pisanoPeriod (p ^ n) = p ^ (n - t) * pisanoPeriod p := by
  rcases eq_or_lt_of_le hp.two_le with rfl | hp3
  · have ht1 : t = 1 := by
      have hge1 : 1 ≤ t := ht.2 ⟨le_rfl, by simp⟩
      by_contra hne1
      have h2le : 2 ≤ t := by omega
      have h4_dvd : pisanoPeriod 4 ∣ pisanoPeriod (2 ^ t) :=
        pisanoPeriod_dvd_of_dvd (by decide) (Nat.one_le_pow t 2 (by decide))
          (by simpa using Nat.pow_dvd_pow 2 h2le)
      rw [ht.1.2, pisanoPeriod_four, pisanoPeriod_two] at h4_dvd
      revert h4_dvd; decide
    subst ht1
    exact pisanoPeriod_two_pow hn
  · rcases eq_or_lt_of_le hn with rfl | hlt
    · simp [ht.1.2]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = t + (k + 1) := ⟨n - t - 1, by omega⟩
      let L := pisanoPeriod p
      have hL_pos : 0 < L := pisanoPeriod_pos hp.one_lt.le
      have hpn_pos : 1 ≤ p ^ (t + (k + 1)) := Nat.one_le_pow _ p hp.pos
      obtain ⟨B_top, hpow_top, _⟩ := odd_prime_matrix_tower hp hp3 ht (k + 1)
      obtain ⟨B_prev, hpow_prev, i₀, j₀, hndvd_prev⟩ := odd_prime_matrix_tower hp hp3 ht k
      have hdvd_upper : pisanoPeriod (p ^ (t + (k + 1))) ∣ p ^ (k + 1) * L := by
        rw [pisanoPeriod_dvd_iff_exists_fibMat_pow_eq hpn_pos]
        exact ⟨B_top, by simpa [Int.natCast_pow] using hpow_top⟩
      have hL_dvd : L ∣ pisanoPeriod (p ^ (t + (k + 1))) :=
        pisanoPeriod_dvd_of_dvd hp.one_lt.le hpn_pos (dvd_pow_self p (by have := ht.1.1; omega))
      have hnot_prev : ¬ pisanoPeriod (p ^ (t + (k + 1))) ∣ p ^ k * L := by
        rw [pisanoPeriod_dvd_iff_exists_fibMat_pow_eq hpn_pos]
        rintro ⟨C, hC⟩
        have hmat : ((p : ℤ) ^ (t + k)) • B_prev = (p ^ (t + (k + 1)) : ℤ) • C :=
          add_left_cancel (hpow_prev.symm.trans hC)
        have heq := congr_fun₂ hmat i₀ j₀
        rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at heq
        have hmul : (p : ℤ) ^ (t + k) * B_prev i₀ j₀ =
            (p : ℤ) ^ (t + k) * ((p : ℤ) * C i₀ j₀) := by
          rw [heq, show t + (k + 1) = (t + k) + 1 by omega, pow_succ, mul_assoc]
        have hp_ne : (p : ℤ) ^ (t + k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        exact hndvd_prev ⟨C i₀ j₀, mul_left_cancel₀ hp_ne hmul⟩
      obtain ⟨q, hq⟩ := hL_dvd
      have hq_dvd : q ∣ p ^ (k + 1) := by
        have hmul : L * q ∣ L * p ^ (k + 1) := by rw [← hq, mul_comm L]; exact hdvd_upper
        exact (Nat.mul_dvd_mul_iff_left hL_pos).mp hmul
      obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq_dvd
      have hj_eq : j = k + 1 := by
        by_contra hne
        have hj_lt : j ≤ k := by omega
        exact hnot_prev (hq ▸ mul_comm L (p ^ k) ▸ Nat.mul_dvd_mul_left L (Nat.pow_dvd_pow p hj_lt))
      rw [hq, hj_eq, show t + (k + 1) - t = k + 1 by omega, mul_comm]

/-- If $p$ is a prime satisfying $\ell(p) \ne \ell(p^2)$, then $\ell(p^n) = p^{n - 1} \ell(p)$ for
all $n \ge 1$. -/
theorem pisanoPeriod_prime_pow_of_ne {p : ℕ} (hp : p.Prime)
    (hne : pisanoPeriod p ≠ pisanoPeriod (p ^ 2)) {n : ℕ} (hn : 1 ≤ n) :
    pisanoPeriod (p ^ n) = p ^ (n - 1) * pisanoPeriod p := by
  obtain ⟨t, ht⟩ := exists_isGreatest_pisanoPeriod_prime_pow_eq hp
  have ht1 : t = 1 := by
    have hge1 : 1 ≤ t := ht.2 ⟨le_rfl, by simp⟩
    by_contra hne1
    have h2le : 2 ≤ t := by omega
    have hp2_pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    have hpt_pos : 1 ≤ p ^ t := Nat.one_le_pow t p hp.pos
    have hdvd1 : pisanoPeriod p ∣ pisanoPeriod (p ^ 2) :=
      pisanoPeriod_dvd_of_dvd hp.one_lt.le hp2_pos (dvd_pow_self p (by decide))
    have hdvd2 : pisanoPeriod (p ^ 2) ∣ pisanoPeriod p := by
      rw [← ht.1.2]
      exact pisanoPeriod_dvd_of_dvd hp2_pos hpt_pos (Nat.pow_dvd_pow p h2le)
    exact hne (Nat.dvd_antisymm hdvd1 hdvd2)
  subst ht1
  exact pisanoPeriod_prime_pow_of_isGreatest hp ht hn

/-! ### Part 3: Prime-Square Divisibility and the $p = 5$ Discrepancy -/

/-- Counterexample at $p = 5$ to unrestricted prime-square divisibility: $5$ is prime and
$\ell(5) = 20 \nmid 24 = 5^2 - 1$. -/
theorem not_pisanoPeriod_five_dvd_sq_sub_one : Nat.Prime 5 ∧ ¬ (pisanoPeriod 5 ∣ 5 ^ 2 - 1) := by
  rw [pisanoPeriod_five]
  decide

/-- For every prime $p \ne 5$, the Pisano period $\ell(p)$ divides $p^2 - 1$. -/
theorem pisanoPeriod_prime_dvd_sq_sub_one {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) :
    pisanoPeriod p ∣ p ^ 2 - 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · rw [pisanoPeriod_two]; decide
  · have hp_odd : p ≠ 2 := by omega
    have hp5_ndvd : ¬ (5 ∣ p) := fun h5 ↦
      hp5 (((Nat.dvd_prime hp).mp h5).resolve_left (by decide)).symm
    have hmod10 : (p % 10 = 1 ∨ p % 10 = 9) ∨ (p % 10 = 3 ∨ p % 10 = 7) := by omega
    have hsq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      have hp1 : 1 ≤ p := hp.one_lt.le
      zify [hp1, show 1 ≤ p ^ 2 by nlinarith]
      ring
    rcases hmod10 with h19 | h37
    · rw [hsq]
      exact dvd_mul_of_dvd_left (pisanoPeriod_dvd_sub_one_of_mod_ten hp hp_odd h19) (p + 1)
    · have h2_dvd : 2 ∣ p - 1 := by omega
      obtain ⟨m, hm⟩ := h2_dvd
      have hmul : p ^ 2 - 1 = 2 * (p + 1) * m := by rw [hsq, hm]; ring
      rw [hmul]
      exact dvd_mul_of_dvd_left (pisanoPeriod_dvd_two_mul_add_one_of_mod_ten hp hp_odd h37) m

/-- Explicit Pisano period of powers of $5$: $\ell(5^n) = 4 \cdot 5^n$ for all $n \ge 1$. -/
theorem pisanoPeriod_five_pow {n : ℕ} (hn : 1 ≤ n) : pisanoPeriod (5 ^ n) = 4 * 5 ^ n := by
  rw [pisanoPeriod_prime_pow_of_ne (by decide : Nat.Prime 5) pisanoPeriod_twenty_five_ne.symm hn,
    pisanoPeriod_five]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

/-! ### Part 4: Monotonicity and Prime-Power Divisibility -/

/-- Prime-power monotonicity of Pisano periods: $\ell(p^d) \le \ell(p^{d + 1})$ for every prime $p$
and every $d \ge 1$. -/
theorem pisanoPeriod_prime_pow_le_succ {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) :
    pisanoPeriod (p ^ d) ≤ pisanoPeriod (p ^ (d + 1)) := by
  have hpd : 1 ≤ p ^ d := hp.one_lt.le.trans (Nat.le_self_pow (by omega) p)
  have hpd1 : 1 ≤ p ^ (d + 1) := hp.one_lt.le.trans (Nat.le_self_pow (Nat.succ_ne_zero d) p)
  exact Nat.le_of_dvd (pisanoPeriod_pos hpd1)
    (pisanoPeriod_dvd_of_dvd hpd hpd1 (Nat.pow_dvd_pow p (Nat.le_succ d)))

/-- For every prime $p$ and every $n \ge 1$, there exists $0 \le s < n$ such that
$\ell(p^n) = p^s \ell(p)$. -/
theorem exists_pisanoPeriod_prime_pow_eq {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ∃ s : ℕ, s < n ∧ pisanoPeriod (p ^ n) = p ^ s * pisanoPeriod p := by
  obtain ⟨t, ht⟩ := exists_isGreatest_pisanoPeriod_prime_pow_eq hp
  have ht1 : 1 ≤ t := ht.1.1
  rcases le_or_gt n t with hle | hgt
  · refine ⟨0, hn, ?_⟩
    have hpn_pos : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
    have hpt_pos : 1 ≤ p ^ t := Nat.one_le_pow t p hp.pos
    have hdvd1 : pisanoPeriod p ∣ pisanoPeriod (p ^ n) :=
      pisanoPeriod_dvd_of_dvd hp.one_lt.le hpn_pos (dvd_pow_self p (by omega))
    have hdvd2 : pisanoPeriod (p ^ n) ∣ pisanoPeriod p := by
      rw [← ht.1.2]
      exact pisanoPeriod_dvd_of_dvd hpn_pos hpt_pos (Nat.pow_dvd_pow p hle)
    simp [Nat.dvd_antisymm hdvd2 hdvd1]
  · exact ⟨n - t, by omega, pisanoPeriod_prime_pow_of_isGreatest hp ht hgt.le⟩

/-- Prime-power Pisano divisibility: for every prime $p$ (including $p = 5$) and every $n \ge 1$,
$\ell(p^n) \mid p^n (p^2 - 1)$. -/
theorem pisanoPeriod_prime_pow_dvd {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    pisanoPeriod (p ^ n) ∣ p ^ n * (p ^ 2 - 1) := by
  by_cases hp5 : p = 5
  · subst hp5
    rw [pisanoPeriod_five_pow hn]
    exact ⟨6, by ring⟩
  · obtain ⟨s, hs_lt, hs_eq⟩ := exists_pisanoPeriod_prime_pow_eq hp hn
    rw [hs_eq]
    exact mul_dvd_mul (Nat.pow_dvd_pow p hs_lt.le) (pisanoPeriod_prime_dvd_sq_sub_one hp hp5)

/-! ### Part 5: Modular Residue Sequences and Even-Power Shift Congruences -/

/-- Least non-negative residue sequence $n \mapsto F_n \bmod m$ of the Fibonacci numbers modulo
$m$. -/
@[expose] def fibModSeq (m n : ℕ) : ℕ :=
  Nat.fib n % m

/-- Definitional unfolding of `Nat.fibModSeq`. -/
theorem fibModSeq_def (m n : ℕ) : fibModSeq m n = Nat.fib n % m :=
  rfl

@[simp, grind =]
theorem fibModSeq_apply (m n : ℕ) : fibModSeq m n = Nat.fib n % m :=
  rfl

/-- Strict upper bound $F_n \bmod m < m$ for every modulus $m \ge 1$. -/
theorem fibModSeq_lt {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : fibModSeq m n < m := by
  rw [fibModSeq_apply]
  exact Nat.mod_lt _ hm

/-- Exact periodicity of the modular residue sequence `Nat.fibModSeq` along multiples of
`Nat.pisanoPeriod`. -/
theorem fibModSeq_add_mul_pisanoPeriod {m : ℕ} (hm : 1 ≤ m) (n j : ℕ) :
    fibModSeq m (n + j * pisanoPeriod m) = fibModSeq m n := by
  simp only [fibModSeq_apply]
  exact fib_add_mul_pisanoPeriod_modEq hm n j

private lemma fib_prime_pow_two_mul_add_modEq_aux {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (c : ℕ) :
    Nat.fib (p ^ (2 * k) + c) ≡ Nat.fib (p ^ (2 * (k - 1)) + c) [MOD p ^ (2 * (k - 1))] := by
  let m := 2 * (k - 1)
  have hm1 : 1 ≤ m := by omega
  have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
  obtain ⟨j, hj⟩ := pisanoPeriod_prime_pow_dvd hp hm1
  have hidx : p ^ (2 * k) + c = (p ^ m + c) + j * pisanoPeriod (p ^ m) := by
    have hp2_pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    have hexp : p ^ (2 * k) = p ^ m * p ^ 2 := by
      rw [← pow_add, show m + 2 = 2 * k by omega]
    have hdiff : p ^ m * p ^ 2 = p ^ m + p ^ m * (p ^ 2 - 1) := by
      calc p ^ m * p ^ 2 = p ^ m * (1 + (p ^ 2 - 1)) := by rw [Nat.add_sub_of_le hp2_pos]
        _ = p ^ m + p ^ m * (p ^ 2 - 1) := by ring
    rw [hexp, hdiff, hj]
    ring
  rw [hidx]
  exact fib_add_mul_pisanoPeriod_modEq hpm_pos (p ^ m + c) j

/-- For every prime $p$, integer $k \ge 2$, and $c \ge 0$,
$F_{p^{2 k} + c} \equiv F_{p^{2 (k - 1)} + c} \pmod{p^k}$. -/
theorem fib_prime_pow_two_mul_add_modEq {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (c : ℕ) :
    Nat.fib (p ^ (2 * k) + c) ≡ Nat.fib (p ^ (2 * (k - 1)) + c) [MOD p ^ k] :=
  (fib_prime_pow_two_mul_add_modEq_aux hp hk c).of_dvd (Nat.pow_dvd_pow p (by omega))

/-- Strengthened $2$-adic shift congruence: for every $k \ge 3$ and $c \ge 0$,
$F_{2^{2 k} + c} \equiv F_{2^{2 (k - 1)} + c} \pmod{2^{k + 1}}$. -/
theorem fib_two_pow_two_mul_add_modEq {k : ℕ} (hk : 3 ≤ k) (c : ℕ) :
    Nat.fib (2 ^ (2 * k) + c) ≡ Nat.fib (2 ^ (2 * (k - 1)) + c) [MOD 2 ^ (k + 1)] :=
  (fib_prime_pow_two_mul_add_modEq_aux Nat.prime_two (by omega) c).of_dvd
    (Nat.pow_dvd_pow 2 (by omega))

end Nat

end Papers.«arxiv_2011_13068»
