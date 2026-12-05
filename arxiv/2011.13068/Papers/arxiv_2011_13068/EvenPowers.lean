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

public import Papers.arxiv_2011_13068.PisanoPeriod
public import Papers.arxiv_2011_13068.Realizability

/-!
# Fibonacci Along Even and Odd Powers: Modular Congruences and Realizability

This module formalizes Section 3 ("Properties of the sequence $(5F_{n^2})$"), the main realizability
dichotomy for $(F_{n^2})$ and $(5F_{n^2})$ (`\label{theoremFiveFibonacciSquared}`), the power
dichotomy for $(F_{n^j})$ and $(5F_{n^j})$ (`\label{corollary}`), and the Lucas-sequence
reformulation in Section 4 Remark (2) of Patrick Moss and Tom Ward, *Fibonacci along even powers is
(almost) realizable* (`arXiv:2011.13068v1`, https://arxiv.org/abs/2011.13068), in Lean with standard
axioms. Following the paper's conventions $\mathbb{N} = \{1, 2, 3, \dots\}$ (`main.tex`, line 115)
and $k \ge 1$ in Section 3 (`main.tex`, line 409), positive-exponent hypotheses `1 ≤ k` in
`\label{lemmaWasPatsTh3.4}` and `1 ≤ j` in the even-power clause of `\label{corollary}` are stated
explicitly (`Dynamics.isRealizable_fib_pow_zero` records the $j = 0$ boundary case).

## Main declarations

- **Power-sampled Fibonacci sequences**:
  - `Dynamics.fiveFibSqSeq`, `Dynamics.fiveFibSqSeq_def`, `Dynamics.fiveFibSqSeq_apply`,
    `Dynamics.fiveFibSqSeq_zero`, `Dynamics.fiveFibSqSeq_one`.
  - `Dynamics.fibPowSeq`, `Dynamics.fibPowSeq_def`, `Dynamics.fibPowSeq_apply`,
    `Dynamics.fiveFibPowSeq`, `Dynamics.fiveFibPowSeq_def`, `Dynamics.fiveFibPowSeq_apply`,
    `Dynamics.fiveFibPowSeq_two`.
- **Desmond's congruence and prime-power square-index congruences**:
  - `Nat.fib_mul_prime_modEq`, `Nat.fib_mul_prime_sq_modEq`,
    `Nat.five_mul_fib_mul_prime_sq_modEq`.
  - `Nat.fib_mul_prime_even_pow_modEq`, `Nat.five_mul_fib_mul_prime_even_pow_modEq`,
    `Nat.fib_mul_two_even_pow_modEq`.
- **Realizability of $(5F_{n^2})$ and non-realizability of $(F_{n^2})$**:
  - `Dynamics.doldExponent_fib_sq_five`, `Dynamics.not_isDoldCongruent_fib_sq`,
    `Dynamics.not_isRealizable_fib_sq`.
  - `Dynamics.isDoldCongruent_fiveFibSqSeq`, `Dynamics.mul_fiveFibSqSeq_le_two_mul`,
    `Dynamics.moebiusDivisorSum_fiveFibSqSeq_nonneg`, `Dynamics.isRealizable_fiveFibSqSeq`,
    `Dynamics.isRealizable_five_mul_fib_sq`,
    `Dynamics.not_isRealizable_fib_sq_and_isRealizable_five_mul_fib_sq`,
    `Dynamics.isRealizable_five_mul_lucasSeqInt_sq_one_neg_one`.
- **Odd and even power dichotomy**:
  - `Dynamics.infinite_primes_dvd_den_doldExponent_fib_pow_of_odd`,
    `Dynamics.not_isRealizable_fibPowSeq`,
    `Dynamics.isRealizable_fiveFibPowSeq_of_even`,
    `Dynamics.not_isRealizable_fib_pow_and_isRealizable_five_mul_fib_pow_of_even`,
    `Dynamics.infinite_primes_dvd_den_doldExponent_fib_odd_pow`,
    `Dynamics.not_isRealizable_fib_even_pow_and_isRealizable_five_mul`,
    `Dynamics.isRealizable_fib_pow_zero`.

## Source correspondence

- Section 1 & Section 3, `\label{theoremFiveFibonacciSquared}` (`main.tex`, lines 204–216, 410–412,
  and 566–647):
  `Dynamics.fiveFibSqSeq`, `Dynamics.doldExponent_fib_sq_five`,
  `Dynamics.not_isDoldCongruent_fib_sq`, `Dynamics.not_isRealizable_fib_sq`,
  `Dynamics.isDoldCongruent_fiveFibSqSeq`, `Dynamics.mul_fiveFibSqSeq_le_two_mul`,
  `Dynamics.moebiusDivisorSum_fiveFibSqSeq_nonneg`, `Dynamics.isRealizable_fiveFibSqSeq`,
  `Dynamics.isRealizable_five_mul_fib_sq`,
  `Dynamics.not_isRealizable_fib_sq_and_isRealizable_five_mul_fib_sq`.
- Abstract & Section 1 & Section 3, `\label{corollary}` (`main.tex`, lines 87–90, 228–235, and
  649–670):
  `Dynamics.fibPowSeq`, `Dynamics.fiveFibPowSeq`, `Dynamics.fiveFibPowSeq_two`,
  `Dynamics.infinite_primes_dvd_den_doldExponent_fib_pow_of_odd`,
  `Dynamics.not_isRealizable_fibPowSeq`,
  `Dynamics.isRealizable_fiveFibPowSeq_of_even`,
  `Dynamics.not_isRealizable_fib_pow_and_isRealizable_five_mul_fib_pow_of_even`,
  `Dynamics.infinite_primes_dvd_den_doldExponent_fib_odd_pow`,
  `Dynamics.not_isRealizable_fib_even_pow_and_isRealizable_five_mul`,
  `Dynamics.isRealizable_fib_pow_zero`.
- Section 3, `\label{lemmaDesmond}` (`main.tex`, lines 425–452): `Nat.fib_mul_prime_modEq`.
- Section 3, `\label{Wall12}` and `\label{Wall13}` (`main.tex`, lines 454–469):
  `Nat.fib_mul_prime_sq_modEq`, `Nat.five_mul_fib_mul_prime_sq_modEq`.
- Section 3, `\label{lemmaWasPatsTh3.4}` and `\label{Wall17}` (`main.tex`, lines 471–528):
  `Nat.fib_mul_prime_even_pow_modEq`, `Nat.five_mul_fib_mul_prime_even_pow_modEq`,
  `Nat.fib_mul_two_even_pow_modEq`.
- Section 4, Remark (2) (`main.tex`, line 716):
  `Dynamics.isRealizable_five_mul_lucasSeqInt_sq_one_neg_one`.
-/

public section

namespace Papers.«arxiv_2011_13068»

namespace Dynamics

open _root_.Dynamics

section SequenceDefs

/-- Five times the Fibonacci sequence sampled along the squares: $\phi_n = 5 F_{n^2}$. -/
@[expose] def fiveFibSqSeq (n : ℕ) : ℤ :=
  5 * (Nat.fib (n ^ 2) : ℤ)

/-- Definitional equality for `Dynamics.fiveFibSqSeq`. -/
theorem fiveFibSqSeq_def : fiveFibSqSeq = fun n ↦ 5 * (Nat.fib (n ^ 2) : ℤ) :=
  rfl

@[simp, grind =]
theorem fiveFibSqSeq_apply (n : ℕ) : fiveFibSqSeq n = 5 * (Nat.fib (n ^ 2) : ℤ) :=
  rfl

/-- Evaluation $\phi_0 = 5 F_0 = 0$. -/
theorem fiveFibSqSeq_zero : fiveFibSqSeq 0 = 0 := by
  simp

/-- Evaluation $\phi_1 = 5 F_1 = 5$. -/
theorem fiveFibSqSeq_one : fiveFibSqSeq 1 = 5 := by
  simp

/-- The Fibonacci sequence sampled along $j$-th powers: $n \mapsto F_{n^j}$ in $\mathbb{Z}$. -/
@[expose] def fibPowSeq (j n : ℕ) : ℤ :=
  (Nat.fib (n ^ j) : ℤ)

/-- Definitional equality for `Dynamics.fibPowSeq`. -/
theorem fibPowSeq_def (j : ℕ) : fibPowSeq j = fun n ↦ (Nat.fib (n ^ j) : ℤ) :=
  rfl

@[simp, grind =]
theorem fibPowSeq_apply (j n : ℕ) : fibPowSeq j n = (Nat.fib (n ^ j) : ℤ) :=
  rfl

/-- Five times the Fibonacci sequence sampled along $j$-th powers: $n \mapsto 5 F_{n^j}$ in
$\mathbb{Z}$. -/
@[expose] def fiveFibPowSeq (j n : ℕ) : ℤ :=
  5 * (Nat.fib (n ^ j) : ℤ)

/-- Definitional equality for `Dynamics.fiveFibPowSeq`. -/
theorem fiveFibPowSeq_def (j : ℕ) : fiveFibPowSeq j = fun n ↦ 5 * (Nat.fib (n ^ j) : ℤ) :=
  rfl

@[simp, grind =]
theorem fiveFibPowSeq_apply (j n : ℕ) : fiveFibPowSeq j n = 5 * (Nat.fib (n ^ j) : ℤ) :=
  rfl

/-- At exponent $j = 2$, `Dynamics.fiveFibPowSeq 2` coincides with `Dynamics.fiveFibSqSeq`. -/
theorem fiveFibPowSeq_two : fiveFibPowSeq 2 = fiveFibSqSeq :=
  rfl

end SequenceDefs

end Dynamics

namespace Nat

section DesmondAndPrimePowers

/-- **Desmond's Congruence**: for every prime $p$ and non-negative integer $n$,
$F_{n p} \equiv F_n F_p \pmod{p}$. -/
theorem fib_mul_prime_modEq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Nat.fib (n * p) ≡ Nat.fib n * Nat.fib p [MOD p] := by
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · let r := n % 3
    let q := n / 3
    have hn_eq : n = r + q * pisanoPeriod 2 := by
      rw [pisanoPeriod_two]
      exact (Nat.mod_add_div' n 3).symm
    have h2n_eq : n * 2 = 2 * r + (2 * q) * pisanoPeriod 2 := by
      calc n * 2 = (r + q * pisanoPeriod 2) * 2 := by rw [← hn_eq]
        _ = 2 * r + (2 * q) * pisanoPeriod 2 := by ring
    have h1 := fib_add_mul_pisanoPeriod_modEq (by decide : 1 ≤ 2) (2 * r) (2 * q)
    rw [← h2n_eq] at h1
    have h2 := fib_add_mul_pisanoPeriod_modEq (by decide : 1 ≤ 2) r q
    rw [← hn_eq] at h2
    have hr_lt : r < 3 := Nat.mod_lt n (by decide)
    have hbase : Nat.fib (2 * r) ≡ Nat.fib r * Nat.fib 2 [MOD 2] := by
      interval_cases r <;> decide
    exact h1.trans (hbase.trans (h2.symm.mul_right (Nat.fib 2)))
  · induction n using Nat.twoStepInduction with
    | zero => simp [Nat.ModEq]
    | one => simp [Nat.ModEq]
    | more m ih0 ih1 =>
      rw [← Int.natCast_modEq_iff] at ih0 ih1 ⊢
      have hidx : (m + 2) * p = (m + 1) * p + p := by ring
      have hle : p ≤ (m + 1) * p := Nat.le_mul_of_pos_left p (Nat.succ_pos m)
      have hsub : (m + 1) * p - p = m * p := by
        rw [show (m + 1) * p = m * p + p by ring, Nat.add_sub_cancel]
      have heven : Even (p + 1) := hp_odd.add_odd odd_one
      have hshift := Nat.fib_add_eq_fib_mul_lucas_add hle
      rw [← hidx, hsub, heven.neg_one_pow, one_mul] at hshift
      have hluc : (Nat.lucas p : ℤ) ≡ 1 [ZMOD p] :=
        Int.natCast_modEq_iff.mpr (Nat.lucas_prime_modEq_one hp)
      have hcong : (Nat.fib ((m + 2) * p) : ℤ) ≡
          ((Nat.fib (m + 1) * Nat.fib p : ℕ) : ℤ) * 1 + ((Nat.fib m * Nat.fib p : ℕ) : ℤ)
          [ZMOD p] := by
        rw [hshift]
        exact (ih1.mul hluc).add ih0
      have hrhs : ((Nat.fib (m + 1) * Nat.fib p : ℕ) : ℤ) * 1 +
          ((Nat.fib m * Nat.fib p : ℕ) : ℤ) =
          ((Nat.fib (m + 2) * Nat.fib p : ℕ) : ℤ) := by
        rw [Nat.fib_add_two]
        push_cast
        ring
      rwa [hrhs] at hcong

/-- For every prime $p \ne 5$ and non-negative integer $n$,
$F_{n p^2} \equiv F_n \pmod{p}$. -/
theorem fib_mul_prime_sq_modEq {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (n : ℕ) :
    Nat.fib (n * p ^ 2) ≡ Nat.fib n [MOD p] := by
  have h1 : Nat.fib (n * p ^ 2) ≡ Nat.fib (n * p) * Nat.fib p [MOD p] := by
    rw [show n * p ^ 2 = n * p * p by ring]
    exact fib_mul_prime_modEq hp (n * p)
  have h2 : Nat.fib (n * p) * Nat.fib p ≡ Nat.fib n * Nat.fib p ^ 2 [MOD p] := by
    rw [sq, ← mul_assoc]
    exact (fib_mul_prime_modEq hp n).mul_right (Nat.fib p)
  have hp_zmod : (((p : ℤ) : ZMod 5)) ≠ 0 := by
    rw [Int.cast_natCast]
    exact fun h0 ↦ hp5
      (((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p 5).mp h0)).resolve_left
        (by decide)).symm
  have hleg_sq : (@legendreSym 5 ⟨by decide⟩ p) ^ 2 = 1 :=
    @legendreSym.sq_one 5 ⟨by decide⟩ (p : ℤ) hp_zmod
  have hfib_p : (Nat.fib p : ℤ) ≡ @legendreSym 5 ⟨by decide⟩ p [ZMOD p] :=
    (Int.modEq_iff_dvd.mpr (Nat.Prime.dvd_fib_sub_legendreSym_five hp)).symm
  have hfp_sq : Nat.fib p ^ 2 ≡ 1 [MOD p] := by
    rw [← Int.natCast_modEq_iff]
    push_cast
    simpa [hleg_sq] using hfib_p.pow 2
  have h3 : Nat.fib n * Nat.fib p ^ 2 ≡ Nat.fib n [MOD p] := by
    simpa using hfp_sq.mul_left (Nat.fib n)
  exact h1.trans (h2.trans h3)

/-- Unrestricted scaled prime-square congruence: for every prime $p$ (including $p = 5$) and
non-negative integer $n$, $5 F_{n p^2} \equiv 5 F_n \pmod{p}$. -/
theorem five_mul_fib_mul_prime_sq_modEq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    5 * Nat.fib (n * p ^ 2) ≡ 5 * Nat.fib n [MOD p] := by
  by_cases hp5 : p = 5
  · subst hp5
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 5 _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 5 _)).symm
  · exact (fib_mul_prime_sq_modEq hp hp5 n).mul_left 5

private lemma fib_add_mul_prime_even_pow_modEq {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (m : ℕ) :
    Nat.fib (p ^ (2 * (k - 1)) + m * p ^ (2 * k)) ≡
      Nat.fib ((m + 1) * p ^ (2 * (k - 1))) [MOD p ^ (2 * (k - 1))] := by
  let e := 2 * (k - 1)
  have he1 : 1 ≤ e := by omega
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  obtain ⟨q, hq⟩ := pisanoPeriod_prime_pow_dvd hp he1
  have hp2_pos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hidx : p ^ e + m * p ^ (2 * k) = (m + 1) * p ^ e + (m * q) * pisanoPeriod (p ^ e) := by
    have hexp : p ^ (2 * k) = p ^ e * p ^ 2 := by
      rw [← pow_add, show e + 2 = 2 * k by omega]
    have hdiff : p ^ e * p ^ 2 = p ^ e + p ^ e * (p ^ 2 - 1) := by
      calc p ^ e * p ^ 2 = p ^ e * (1 + (p ^ 2 - 1)) := by rw [Nat.add_sub_of_le hp2_pos]
        _ = p ^ e + p ^ e * (p ^ 2 - 1) := by ring
    rw [hexp, hdiff, hq]
    ring
  rw [hidx]
  exact fib_add_mul_pisanoPeriod_modEq hpe_pos ((m + 1) * p ^ e) (m * q)

/-- Unscaled prime-power square-index congruence for $k \ge 2$: for every prime $p$, integer
$k \ge 2$, and non-negative integer $n$,
$F_{n p^{2 k}} \equiv F_{n p^{2 (k - 1)}} \pmod{p^k}$. -/
theorem fib_mul_prime_even_pow_modEq {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (n : ℕ) :
    Nat.fib (n * p ^ (2 * k)) ≡ Nat.fib (n * p ^ (2 * (k - 1))) [MOD p ^ k] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.ModEq]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : Nat.fib ((m + 1) * p ^ (2 * k)) ≡
        Nat.fib (p ^ (2 * (k - 1)) + m * p ^ (2 * k)) [MOD p ^ k] := by
      rw [show (m + 1) * p ^ (2 * k) = p ^ (2 * k) + m * p ^ (2 * k) by ring]
      exact fib_prime_pow_two_mul_add_modEq hp hk (m * p ^ (2 * k))
    have h2 : Nat.fib (p ^ (2 * (k - 1)) + m * p ^ (2 * k)) ≡
        Nat.fib ((m + 1) * p ^ (2 * (k - 1))) [MOD p ^ k] :=
      (fib_add_mul_prime_even_pow_modEq hp hk m).of_dvd (Nat.pow_dvd_pow p (by omega))
    exact h1.trans h2

/-- Scaled prime-power square-index congruence: for every prime $p$, integer $k \ge 1$, and
non-negative integer $n$,
$5 F_{n p^{2 k}} \equiv 5 F_{n p^{2 (k - 1)}} \pmod{p^k}$. -/
theorem five_mul_fib_mul_prime_even_pow_modEq {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (n : ℕ) :
    5 * Nat.fib (n * p ^ (2 * k)) ≡ 5 * Nat.fib (n * p ^ (2 * (k - 1))) [MOD p ^ k] := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa using five_mul_fib_mul_prime_sq_modEq hp n
  · exact (fib_mul_prime_even_pow_modEq hp hk2 n).mul_left 5

/-- Strengthened $2$-adic square-index congruence: for every $n \ge 1$ and $k \ge 3$,
$F_{n \cdot 2^{2 k}} \equiv F_{n \cdot 2^{2 (k - 1)}} \pmod{2^{k + 1}}$. -/
theorem fib_mul_two_even_pow_modEq {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    Nat.fib (n * 2 ^ (2 * k)) ≡ Nat.fib (n * 2 ^ (2 * (k - 1))) [MOD 2 ^ (k + 1)] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : Nat.fib ((m + 1) * 2 ^ (2 * k)) ≡
      Nat.fib (2 ^ (2 * (k - 1)) + m * 2 ^ (2 * k)) [MOD 2 ^ (k + 1)] := by
    rw [show (m + 1) * 2 ^ (2 * k) = 2 ^ (2 * k) + m * 2 ^ (2 * k) by ring]
    exact fib_two_pow_two_mul_add_modEq hk (m * 2 ^ (2 * k))
  have h2 : Nat.fib (2 ^ (2 * (k - 1)) + m * 2 ^ (2 * k)) ≡
      Nat.fib ((m + 1) * 2 ^ (2 * (k - 1))) [MOD 2 ^ (k + 1)] :=
    (fib_add_mul_prime_even_pow_modEq Nat.prime_two (by omega) m).of_dvd
      (Nat.pow_dvd_pow 2 (by omega))
  exact h1.trans h2

end DesmondAndPrimePowers

end Nat

namespace Dynamics

open _root_.Dynamics

section FiveFibonacciSquared

/-- Explicit $5$-th Dold exponent of $(F_{n^2})$:
$\frac{1}{5} \sum_{d \mid 5} \mu(5 / d) F_{d^2} = \frac{75024}{5}$. -/
theorem doldExponent_fib_sq_five :
    doldExponent (fun d ↦ (Nat.fib (d ^ 2) : ℤ)) 5 = 75024 / 5 := by
  rw [doldExponent_eq_moebiusDivisorSum_div _ (by decide : (5 : ℕ) ≠ 0),
    moebiusDivisorSum_prime _ (by decide : Nat.Prime 5),
    show (5 : ℕ) ^ 2 = 25 by norm_num,
    (by decide : Nat.fib 25 = 75025), one_pow, Nat.fib_one]
  norm_num

/-- The square-sampled Fibonacci sequence $(F_{n^2})$ fails the Dold congruence condition. -/
theorem not_isDoldCongruent_fib_sq : ¬ IsDoldCongruent (fun n ↦ (Nat.fib (n ^ 2) : ℤ)) := by
  intro hDold
  obtain ⟨a, ha⟩ :=
    (doldExponent_mem_range_intCast_iff_dvd_moebiusDivisorSum _ (by decide : 1 ≤ 5)).mpr
      ((isDoldCongruent_iff _).mp hDold 5 (by decide))
  rw [doldExponent_fib_sq_five] at ha
  have hden := congrArg Rat.den ha
  rw [Rat.den_intCast] at hden
  norm_num at hden

/-- The square-sampled Fibonacci sequence $(F_{n^2})$ is not dynamically realizable. -/
theorem not_isRealizable_fib_sq : ¬ IsRealizable (fun n ↦ (Nat.fib (n ^ 2) : ℤ)) :=
  fun h ↦ not_isDoldCongruent_fib_sq h.isDoldCongruent

private lemma prod_dvd_of_coprime_on {S : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hcop : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (f p).Coprime (f q))
    (hdvd : ∀ p ∈ S, f p ∣ m) : (∏ p ∈ S, f p) ∣ m := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons]
    have ha_cop : (f a).Coprime (∏ p ∈ s, f p) :=
      Nat.Coprime.prod_right fun p hp ↦
        hcop a (Finset.mem_cons_self a s) p (Finset.mem_cons_of_mem hp)
          (fun heq ↦ has (heq ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_cons_self a s))
      (ih (fun p hp q hq hpq ↦
        hcop p (Finset.mem_cons_of_mem hp) q (Finset.mem_cons_of_mem hq) hpq)
        (fun p hp ↦ hdvd p (Finset.mem_cons_of_mem hp)))

private lemma prime_pow_factorization_dvd_moebiusDivisorSum_fiveFibSqSeq {n p : ℕ}
    (hp_mem : p ∈ n.primeFactors) :
    ((p ^ (n.factorization p) : ℕ) : ℤ) ∣ moebiusDivisorSum fiveFibSqSeq n := by
  obtain ⟨hp, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp_mem
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let k := n.factorization p
  have hk1 : 1 ≤ k := by
    have hk_ne : k ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem)
    omega
  let s := n / p ^ k
  have hpks : p ^ k * s = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hcop_ps : p.Coprime s := Nat.coprime_ordCompl hp hn0
  have hs_pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · rw [hs0, mul_zero] at hpks; exact absurd hpks.symm hn0
    · exact hs_pos
  have hmoeb_sum : moebiusDivisorSum fiveFibSqSeq n =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * fiveFibSqSeq (n / d) := by
    rw [moebiusDivisorSum_apply,
      Nat.sum_divisorsAntidiagonal (f := fun x y ↦ ArithmeticFunction.moebius x * fiveFibSqSeq y)]
  have hbij : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * fiveFibSqSeq (n / d) =
      ∑ jc ∈ Finset.range (k + 1) ×ˢ s.divisors,
        ArithmeticFunction.moebius (p ^ jc.1 * jc.2) *
          fiveFibSqSeq (n / (p ^ jc.1 * jc.2)) := by
    refine Finset.sum_nbij' (fun d ↦ (d.factorization p, d / p ^ (d.factorization p)))
      (fun jc ↦ p ^ jc.1 * jc.2) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd_dvd hn_pos).ne'
      have hj_le : d.factorization p ≤ k := (Nat.factorization_le_iff_dvd hd0 hn0).mpr hd_dvd p
      have hc_dvd_n : d / p ^ (d.factorization p) ∣ p ^ k * s := by
        rw [hpks]
        exact (Nat.div_dvd_of_dvd (Nat.ordProj_dvd d p)).trans hd_dvd
      have hcop_c : (p ^ k).Coprime (d / p ^ (d.factorization p)) :=
        (Nat.coprime_ordCompl hp hd0).pow_left k
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Nat.mem_divisors.mpr ⟨hcop_c.symm.dvd_of_dvd_mul_left hc_dvd_n, hs_pos.ne'⟩⟩
    · intro jc hjc
      rcases Finset.mem_product.mp hjc with ⟨hj, hc⟩
      have hj_le : jc.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc_dvd : jc.2 ∣ s := (Nat.mem_divisors.mp hc).1
      exact Nat.mem_divisors.mpr ⟨hpks ▸ mul_dvd_mul (Nat.pow_dvd_pow p hj_le) hc_dvd, hn0⟩
    · intro d _
      exact Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
    · intro jc hjc
      rcases Finset.mem_product.mp hjc with ⟨_, hc⟩
      have hc_dvd : jc.2 ∣ s := (Nat.mem_divisors.mp hc).1
      have hc_pos : 0 < jc.2 := Nat.pos_of_dvd_of_pos hc_dvd hs_pos
      have hp_ndvd_c : ¬ p ∣ jc.2 := hp.coprime_iff_not_dvd.mp (hcop_ps.coprime_dvd_right hc_dvd)
      have hfac : (p ^ jc.1 * jc.2).factorization p = jc.1 := by
        rw [Nat.factorization_mul (pow_ne_zero jc.1 hp.ne_zero) hc_pos.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hp_ndvd_c, add_zero]
      ext
      · exact hfac
      · dsimp only
        rw [hfac, Nat.mul_div_cancel_left _ (pow_pos hp.pos jc.1)]
    · intro d _
      dsimp only
      rw [Nat.mul_div_cancel' (Nat.ordProj_dvd d p)]
  rw [hmoeb_sum, hbij, Finset.sum_product_right]
  refine Finset.dvd_sum fun c hc ↦ ?_
  have hc_dvd : c ∣ s := (Nat.mem_divisors.mp hc).1
  have hc_pos : 0 < c := Nat.pos_of_dvd_of_pos hc_dvd hs_pos
  have hcop_pc : p.Coprime c := hcop_ps.coprime_dvd_right hc_dvd
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ArithmeticFunction.moebius (p ^ j * c) * fiveFibSqSeq (n / (p ^ j * c)) =
        ArithmeticFunction.moebius (p ^ j) * ArithmeticFunction.moebius c *
          fiveFibSqSeq (p ^ (k - j) * (s / c)) := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmu : ArithmeticFunction.moebius (p ^ j * c) =
        ArithmeticFunction.moebius (p ^ j) * ArithmeticFunction.moebius c :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hcop_pc.pow_left j)
    have hdiv : n / (p ^ j * c) = p ^ (k - j) * (s / c) := by
      have hn_split : n = (p ^ j * c) * (p ^ (k - j) * (s / c)) := by
        calc n = p ^ k * s := hpks.symm
          _ = (p ^ j * p ^ (k - j)) * (c * (s / c)) := by
              rw [← pow_add, Nat.add_sub_of_le hj_le, Nat.mul_div_cancel' hc_dvd]
          _ = (p ^ j * c) * (p ^ (k - j) * (s / c)) := by ring
      rw [hn_split, Nat.mul_div_cancel_left _ (mul_pos (pow_pos hp.pos j) hc_pos)]
    rw [hmu, hdiv]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ k + 1)]
  have hico : ∑ j ∈ Finset.Ico 2 (k + 1),
      ArithmeticFunction.moebius (p ^ j) * ArithmeticFunction.moebius c *
        fiveFibSqSeq (p ^ (k - j) * (s / c)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
      zero_mul, zero_mul]
  rw [hico, add_zero, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    Nat.sub_zero, ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp]
  have hcollapse : (1 : ℤ) * ArithmeticFunction.moebius c * fiveFibSqSeq (p ^ k * (s / c)) +
      (-1 : ℤ) * ArithmeticFunction.moebius c * fiveFibSqSeq (p ^ (k - 1) * (s / c)) =
      ArithmeticFunction.moebius c *
        (fiveFibSqSeq (p ^ k * (s / c)) - fiveFibSqSeq (p ^ (k - 1) * (s / c))) := by
    ring
  rw [hcollapse]
  let q := s / c
  have hcong := Nat.five_mul_fib_mul_prime_even_pow_modEq hp hk1 (q ^ 2)
  have hdvd_diff : ((p ^ k : ℕ) : ℤ) ∣
      fiveFibSqSeq (p ^ k * q) - fiveFibSqSeq (p ^ (k - 1) * q) := by
    rw [fiveFibSqSeq_apply, fiveFibSqSeq_apply,
      show (p ^ k * q) ^ 2 = q ^ 2 * p ^ (2 * k) by ring,
      show (p ^ (k - 1) * q) ^ 2 = q ^ 2 * p ^ (2 * (k - 1)) by ring]
    exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hcong).symm
  exact dvd_mul_of_dvd_right hdvd_diff _

/-- **Dold Congruence for $(5F_{n^2})$**: `Dynamics.fiveFibSqSeq` satisfies the Dold congruences
$n \mid \sum_{d \mid n} \mu(n / d) \cdot 5 F_{d^2}$ for all $n \ge 1$. -/
theorem isDoldCongruent_fiveFibSqSeq : IsDoldCongruent fiveFibSqSeq := by
  rw [isDoldCongruent_iff]
  intro n hn
  let M := (moebiusDivisorSum fiveFibSqSeq n).natAbs
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn.ne'
  have hdvd_M : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) ∣ M := by
    refine prod_dvd_of_coprime_on ?_ ?_
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    · intro p hp
      exact Int.natCast_dvd.mp
        (prime_pow_factorization_dvd_moebiusDivisorSum_fiveFibSqSeq hp)
  rw [hprod_eq] at hdvd_M
  exact Int.natCast_dvd.mpr hdvd_M

private lemma fib_two_mul_eq_fib_mul_lucas (m : ℕ) :
    Nat.fib (2 * m) = Nat.fib m * Nat.lucas m := by
  have h := Nat.fib_add_eq_fib_mul_lucas_add (le_refl m)
  rw [← two_mul, Nat.sub_self, Nat.fib_zero, Nat.cast_zero, mul_zero, add_zero] at h
  exact_mod_cast h

private lemma self_le_lucas (k : ℕ) : k ≤ Nat.lucas k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [Nat.lucas_add_two]
    rcases m with _ | m
    · simp
    · omega

/-- Growth-rate bound for `Dynamics.fiveFibSqSeq`: $n \cdot (5 F_{n^2}) \le 5 F_{(2 n)^2}$ for all
$n \ge 1$. -/
theorem mul_fiveFibSqSeq_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) * fiveFibSqSeq n ≤ fiveFibSqSeq (2 * n) := by
  have hfib4 : Nat.fib ((2 * n) ^ 2) =
      Nat.fib (n ^ 2) * (Nat.lucas (n ^ 2) * Nat.lucas (2 * n ^ 2)) := by
    rw [show (2 * n) ^ 2 = 2 * (2 * n ^ 2) by ring, fib_two_mul_eq_fib_mul_lucas,
      fib_two_mul_eq_fib_mul_lucas, mul_assoc]
  have hn_le_luc1 : n ≤ Nat.lucas (n ^ 2) :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans (self_le_lucas (n ^ 2))
  have h1_le_luc2 : 1 ≤ Nat.lucas (2 * n ^ 2) := by
    have hpos : 1 ≤ 2 * n ^ 2 := by nlinarith
    exact hpos.trans (self_le_lucas (2 * n ^ 2))
  have hn_le_prod : n ≤ Nat.lucas (n ^ 2) * Nat.lucas (2 * n ^ 2) :=
    calc n = n * 1 := (mul_one n).symm
      _ ≤ Nat.lucas (n ^ 2) * Nat.lucas (2 * n ^ 2) := Nat.mul_le_mul hn_le_luc1 h1_le_luc2
  have hnat : n * (5 * Nat.fib (n ^ 2)) ≤ 5 * Nat.fib ((2 * n) ^ 2) := by
    rw [hfib4]
    calc n * (5 * Nat.fib (n ^ 2))
        = (5 * Nat.fib (n ^ 2)) * n := by ring
      _ ≤ (5 * Nat.fib (n ^ 2)) * (Nat.lucas (n ^ 2) * Nat.lucas (2 * n ^ 2)) :=
          Nat.mul_le_mul_left _ hn_le_prod
      _ = 5 * (Nat.fib (n ^ 2) * (Nat.lucas (n ^ 2) * Nat.lucas (2 * n ^ 2))) := by ring
  rw [fiveFibSqSeq_apply, fiveFibSqSeq_apply]
  exact_mod_cast hnat

/-- Sign condition for `Dynamics.fiveFibSqSeq`: $\sum_{d \mid n} \mu(n / d) \cdot 5 F_{d^2} \ge 0$
for all $n \ge 1$. -/
theorem moebiusDivisorSum_fiveFibSqSeq_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ moebiusDivisorSum fiveFibSqSeq n := by
  refine moebiusDivisorSum_nonneg_of_growth ?_ ?_ ?_ hn
  · intro a _ b _ hab
    rw [fiveFibSqSeq_apply, fiveFibSqSeq_apply]
    have hfib : Nat.fib (a ^ 2) ≤ Nat.fib (b ^ 2) :=
      Nat.fib_mono (Nat.pow_le_pow_left hab 2)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hfib) (by norm_num)
  · intro k _
    rw [fiveFibSqSeq_apply]
    exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  · intro k hk
    exact mul_fiveFibSqSeq_le_two_mul hk

/-- The sequence `Dynamics.fiveFibSqSeq` ($\phi_n = 5 F_{n^2}$) is dynamically realizable. -/
theorem isRealizable_fiveFibSqSeq : IsRealizable fiveFibSqSeq :=
  (isRealizable_iff_isDoldCongruent_and_nonneg fiveFibSqSeq).mpr
    ⟨isDoldCongruent_fiveFibSqSeq, fun _ hn ↦ moebiusDivisorSum_fiveFibSqSeq_nonneg hn⟩

/-- Five times the square-sampled Fibonacci sequence $n \mapsto 5 F_{n^2}$ is dynamically
realizable. -/
theorem isRealizable_five_mul_fib_sq :
    IsRealizable (fun n ↦ 5 * (Nat.fib (n ^ 2) : ℤ)) := by
  rw [← fiveFibSqSeq_def]
  exact isRealizable_fiveFibSqSeq

/-- **Moss–Ward Square-Power Fibonacci Realizability Dichotomy**: the sequence $(F_{n^2})$ is not
dynamically realizable, whereas $(5 F_{n^2})$ is dynamically realizable. -/
theorem not_isRealizable_fib_sq_and_isRealizable_five_mul_fib_sq :
    ¬ IsRealizable (fun n ↦ (Nat.fib (n ^ 2) : ℤ)) ∧
      IsRealizable (fun n ↦ 5 * (Nat.fib (n ^ 2) : ℤ)) :=
  ⟨not_isRealizable_fib_sq, isRealizable_five_mul_fib_sq⟩

/-- Integer Lucas-sequence formulation of the realizability of $(5 F_{n^2})$:
$n \mapsto 5 U_{n^2}(1, -1)$ is dynamically realizable. -/
theorem isRealizable_five_mul_lucasSeqInt_sq_one_neg_one :
    IsRealizable (fun n ↦ 5 * lucasSeqInt 1 (-1) (n ^ 2)) := by
  simp_rw [lucasSeqInt_one_neg_one]
  exact isRealizable_five_mul_fib_sq

end FiveFibonacciSquared

section PowerDichotomy

private lemma fib_prime_pow_modEq {p : ℕ} (hp : p.Prime) :
    ∀ j : ℕ, 1 ≤ j → Nat.fib (p ^ j) ≡ Nat.fib p ^ j [MOD p]
  | 0, hj => absurd hj (by decide)
  | 1, _ => by simp [Nat.ModEq]
  | k + 2, _ => by
    have ih := fib_prime_pow_modEq hp (k + 1) (Nat.succ_pos k)
    have hstep : Nat.fib (p ^ (k + 1) * p) ≡ Nat.fib (p ^ (k + 1)) * Nat.fib p [MOD p] :=
      Nat.fib_mul_prime_modEq hp (p ^ (k + 1))
    rw [pow_succ p (k + 1), pow_succ (Nat.fib p) (k + 1)]
    exact hstep.trans (ih.mul_right (Nat.fib p))

/-- **Infinitely Many Prime Denominators Along Odd Powers**: if $j$ is odd, then the set of primes
dividing the reduced denominator of $\frac{1}{n} \sum_{d \mid n} \mu(n / d) F_{d^j}$ for some
$n \ge 1$ is infinite. -/
theorem infinite_primes_dvd_den_doldExponent_fib_pow_of_odd {j : ℕ} (hj : Odd j) :
    {p : ℕ | p.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧
      p ∣ (doldExponent (fun d ↦ (Nat.fib (d ^ j) : ℤ)) n).den}.Infinite := by
  obtain ⟨k, rfl⟩ := hj
  refine Set.Infinite.mono ?_ Nat.infinite_setOf_prime_odd_mod_five
  rintro p ⟨hp, hp2, hmod⟩
  refine ⟨hp, p, hp.one_lt.le, ?_⟩
  have hden : (doldExponent (fun d ↦ (Nat.fib (d ^ (2 * k + 1)) : ℤ)) p).den = p := by
    refine den_doldExponent_prime_of_not_dvd _ hp fun hdvd_sub ↦ ?_
    rw [one_pow, Nat.fib_one, Nat.cast_one] at hdvd_sub
    have hpow_mod : (Nat.fib (p ^ (2 * k + 1)) : ℤ) ≡
        (Nat.fib p : ℤ) ^ (2 * k + 1) [ZMOD p] := by
      simpa using Int.natCast_modEq_iff.mpr (fib_prime_pow_modEq hp (2 * k + 1) (by omega))
    have hfp_neg : (Nat.fib p : ℤ) ^ (2 * k + 1) ≡ -1 [ZMOD p] := by
      simpa [Odd.neg_one_pow ⟨k, rfl⟩] using
        (Nat.Prime.fib_modEq_neg_one_of_mod_five hp hmod).pow (2 * k + 1)
    have hdvd_add : (p : ℤ) ∣ (Nat.fib (p ^ (2 * k + 1)) : ℤ) + 1 := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hpow_mod.trans hfp_neg)
      exact ⟨-q, by linarith⟩
    have hdvd_two : (p : ℤ) ∣ 2 := by
      have h := dvd_sub hdvd_add hdvd_sub
      rwa [show (Nat.fib (p ^ (2 * k + 1)) : ℤ) + 1 -
        ((Nat.fib (p ^ (2 * k + 1)) : ℤ) - 1) = 2 by ring] at h
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp
      (Int.natCast_dvd_natCast.mp hdvd_two)).resolve_left hp.ne_one)
  rw [hden]

private lemma not_isDoldCongruent_fib_pow {j : ℕ} (hj_pos : 1 ≤ j) :
    ¬ IsDoldCongruent (fun n ↦ (Nat.fib (n ^ j) : ℤ)) := by
  intro hDold
  have hdvd_moeb : (5 : ℤ) ∣ moebiusDivisorSum (fun n ↦ (Nat.fib (n ^ j) : ℤ)) 5 :=
    (isDoldCongruent_iff _).mp hDold 5 (by decide)
  rw [moebiusDivisorSum_prime _ (by decide : Nat.Prime 5), one_pow, Nat.fib_one,
    Nat.cast_one] at hdvd_moeb
  have h5_mod := fib_prime_pow_modEq (by decide : Nat.Prime 5) j hj_pos
  have h5_dvd_rhs : 5 ∣ Nat.fib 5 ^ j := by
    rw [(by decide : Nat.fib 5 = 5)]
    exact dvd_pow_self 5 (by omega)
  have h5_dvd_fib : (5 : ℤ) ∣ (Nat.fib (5 ^ j) : ℤ) :=
    Int.natCast_dvd_natCast.mpr
      ((Nat.modEq_zero_iff_dvd.mp (h5_mod.trans (Nat.modEq_zero_iff_dvd.mpr h5_dvd_rhs))))
  have h5_dvd_one : (5 : ℤ) ∣ 1 := by
    have h := dvd_sub h5_dvd_fib hdvd_moeb
    rwa [show (Nat.fib (5 ^ j) : ℤ) - ((Nat.fib (5 ^ j) : ℤ) - 1) = 1 by ring] at h
  norm_num at h5_dvd_one

/-- **Even-Power Fibonacci Realizability Dichotomy**: for every positive even integer $j \ge 1$, the
sequence $(F_{n^j})$ is not dynamically realizable, whereas $(5 F_{n^j})$ is dynamically realizable.
-/
theorem not_isRealizable_fib_pow_and_isRealizable_five_mul_fib_pow_of_even {j : ℕ}
    (hj_pos : 1 ≤ j) (hj : Even j) :
    ¬ IsRealizable (fun n ↦ (Nat.fib (n ^ j) : ℤ)) ∧
      IsRealizable (fun n ↦ 5 * (Nat.fib (n ^ j) : ℤ)) := by
  refine ⟨fun hR ↦ not_isDoldCongruent_fib_pow hj_pos hR.isDoldCongruent, ?_⟩
  obtain ⟨k, rfl⟩ := hj
  have hk1 : 1 ≤ k := by omega
  have hcomp := isRealizable_five_mul_fib_sq.comp_pow hk1
  have hfun : (fun n ↦ 5 * (Nat.fib ((n ^ k) ^ 2) : ℤ)) =
      fun n ↦ 5 * (Nat.fib (n ^ (k + k)) : ℤ) := by
    ext n
    rw [← pow_mul, show k * 2 = k + k by ring]
  rwa [hfun] at hcomp

/-- Odd-exponent specialization ($j = 2 k - 1$ for $k \ge 1$): the set of primes dividing the
reduced denominator of $\frac{1}{n} \sum_{d \mid n} \mu(n / d) F_{d^{2 k - 1}}$ for some $n \ge 1$
is infinite. -/
theorem infinite_primes_dvd_den_doldExponent_fib_odd_pow {k : ℕ} (hk : 1 ≤ k) :
    {p : ℕ | p.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧
      p ∣ (doldExponent (fun d ↦ (Nat.fib (d ^ (2 * k - 1)) : ℤ)) n).den}.Infinite :=
  infinite_primes_dvd_den_doldExponent_fib_pow_of_odd ⟨k - 1, by omega⟩

/-- Even-exponent specialization ($j = 2 k$ for $k \ge 1$): the sequence $(F_{n^{2 k}})$ is not
dynamically realizable, whereas $(5 F_{n^{2 k}})$ is dynamically realizable. -/
theorem not_isRealizable_fib_even_pow_and_isRealizable_five_mul {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsRealizable (fun n ↦ (Nat.fib (n ^ (2 * k)) : ℤ)) ∧
      IsRealizable (fun n ↦ 5 * (Nat.fib (n ^ (2 * k)) : ℤ)) :=
  not_isRealizable_fib_pow_and_isRealizable_five_mul_fib_pow_of_even (by omega) ⟨k, by ring⟩

/-- For every positive exponent $j \ge 1$, `Dynamics.fibPowSeq j` is not dynamically realizable. -/
theorem not_isRealizable_fibPowSeq {j : ℕ} (hj_pos : 1 ≤ j) : ¬ IsRealizable (fibPowSeq j) := by
  rw [fibPowSeq_def]
  exact fun hR ↦ not_isDoldCongruent_fib_pow hj_pos hR.isDoldCongruent

/-- For every positive even integer $j \ge 1$, `Dynamics.fiveFibPowSeq j` is dynamically
realizable. -/
theorem isRealizable_fiveFibPowSeq_of_even {j : ℕ} (hj_pos : 1 ≤ j) (hj : Even j) :
    IsRealizable (fiveFibPowSeq j) := by
  rw [fiveFibPowSeq_def]
  exact (not_isRealizable_fib_pow_and_isRealizable_five_mul_fib_pow_of_even hj_pos hj).2

/-- Sharpness of `1 ≤ j` in the even-power non-realizability clause: at $j = 0$, the sequence
$n \mapsto F_{n^0} = 1$ is dynamically realizable (witnessed by the identity map on `Unit`). -/
theorem isRealizable_fib_pow_zero : IsRealizable (fun n ↦ (Nat.fib (n ^ 0) : ℤ)) := by
  rw [isRealizable_iff]
  exact ⟨Unit, id, fun _ _ ↦ ⟨Set.finite_univ.subset (Set.subset_univ _), by simp⟩⟩

end PowerDichotomy

end Dynamics

end Papers.«arxiv_2011_13068»
