module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. A. Draziotis, V. Martidis, S.
   Tiganourias, "Product Subset Problem : Applications to number theory and cryptography",
   arXiv:2002.07095v3, https://arxiv.org/abs/2002.07095v3. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_07095.SubsetProduct
public import Mathlib.NumberTheory.CarmichaelNumber
public import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.Divisors

import Mathlib.Data.Nat.Prime.Nth

/-!
# Carmichael Numbers and Erdős Construction (Algorithm 4)

Formalizes Section 4.4 of K. A. Draziotis, V. Martidis, and S. Tiganourias,
*Product Subset Problem : Applications to number theory and cryptography* (`arXiv:2002.07095v3`,
`product_subset_5.tex`, lines 483–550):

1. **Carmichael definitions and classical criteria (lines 483–504)**:
   - `IsComposite` and `isCarmichael_iff_paper_def` matching the Fermat-base definition on
     `1 < a < n` with `gcd(a, n) = 1`.
   - `korselt_criterion` (Proposition 4.2, Korselt 1899) bridging to `Nat.isCarmichael_iff_korselt`.
   - `carmichaelLambdaPrimePow` and `carmichaelLambda` matching the piecewise prime-power /
     $\mathrm{lcm}$ definition of $\lambda(n)$, proved equal to `ArithmeticFunction.carmichael` via
     `carmichaelLambda_eq_carmichael`.
   - `carmichael_1912_criterion` (Proposition 4.3, Carmichael 1912),
     `carmichael_odd_and_three_primeFactors`, and `first_sixteen_carmichael_numbers` for the first
     16 Carmichael numbers up to `75361`.
2. **Erdős construction and Algorithm 4 correctness (lines 514–533)**:
   - `nthPrime`, `erdosPrimeSet`, `erdosModulus`, and `erdosPrimePool` with divisor characterization
     `mem_erdosPrimePool_iff`, coprimality `coprime_of_mem_erdosPrimePool`, and modulus lower
     bound `erdosModulus_ge_two`.
   - Direct bridges between `erdosPrimePool Λ` and `IsMsppModEq` / `groupMsppSol` /
     `weightLeftSet`–`weightRightSet` from `SubsetProduct`.
   - Step 5 correctness (`erdos_step5_isCarmichael`, `erdos_step5_three_le_card`, and
     `SubsetProduct` variants) and Step 8 correctness (`erdos_step8_isCarmichael`,
     `erdos_step8_isCarmichael_of_half_bound`, and `SubsetProduct` variants).
   - Concrete witnesses `alg4_concrete_witness_36` and `alg4_baMspp_witness_36` for $r = 2$,
     $\mathbf{H} = (2, 2)$, $\Lambda = 36$, $\mathcal{P} = \{5, 7, 13, 19, 37\}$,
     $S = \{7, 13, 19\}$, $T = \{5, 37\}$, and $1729$.

## Main declarations

- `Papers.arxiv_2002_07095.IsComposite`,
  `Papers.arxiv_2002_07095.isCarmichael_iff_paper_def`,
  `Papers.arxiv_2002_07095.korselt_criterion`.
- `Papers.arxiv_2002_07095.carmichaelLambdaPrimePow`,
  `Papers.arxiv_2002_07095.carmichaelLambda`,
  `Papers.arxiv_2002_07095.carmichaelLambda_eq_carmichael`,
  `Papers.arxiv_2002_07095.carmichael_1912_criterion`,
  `Papers.arxiv_2002_07095.carmichael_odd_and_three_primeFactors`,
  `Papers.arxiv_2002_07095.first_sixteen_carmichael_numbers`.
- `Papers.arxiv_2002_07095.nthPrime`, `Papers.arxiv_2002_07095.erdosPrimeSet`,
  `Papers.arxiv_2002_07095.erdosModulus`, `Papers.arxiv_2002_07095.erdosPrimePool`,
  `Papers.arxiv_2002_07095.mem_erdosPrimePool_iff`,
  `Papers.arxiv_2002_07095.erdos_step5_isCarmichael`,
  `Papers.arxiv_2002_07095.erdos_step8_isCarmichael`,
  `Papers.arxiv_2002_07095.erdos_step8_isCarmichael_of_half_bound`,
  `Papers.arxiv_2002_07095.alg4_concrete_witness_36`,
  `Papers.arxiv_2002_07095.alg4_baMspp_witness_36`.

## Source correspondence

- `product_subset_5.tex` (`arXiv:2002.07095v3`), Section 4.4:
  - Lines 483–490 (Proposition 4.2, Korselt 1899): `IsComposite`, `isCarmichael_iff_paper_def`,
    `korselt_criterion`.
  - Lines 491–504 (Proposition 4.3, Carmichael 1912): `carmichaelLambdaPrimePow`,
    `carmichaelLambda`, `carmichaelLambda_eq_carmichael`, `carmichael_1912_criterion`,
    `carmichael_odd_and_three_primeFactors`, `first_sixteen_carmichael_numbers`.
  - Lines 514–533 (Algorithm 4 & Correctness): `nthPrime`, `erdosPrimeSet`, `erdosModulus`,
    `erdosPrimePool`, `mem_erdosPrimePool_iff`, `erdos_step5_isCarmichael`,
    `erdos_step8_isCarmichael`, `erdos_step8_isCarmichael_of_half_bound`,
    `alg4_concrete_witness_36`, `alg4_baMspp_witness_36`.

## Formalization notes

- See `README.md` (`## Formalization Notes`) for Algorithm 4 Step 8's complement-size guard
  `2 ≤ (P \ T).card` (or Algorithm 2's half-size bound `T.card ≤ (P.card - 1) / 2` with
  `3 ≤ P.card`).
-/

@[expose] public section

namespace Papers.arxiv_2002_07095

open Finset

/-! ### 1. Carmichael Definitions and Classical Criteria -/

/-- A natural number `n` is composite when `1 < n` and `n` is not prime. -/
def IsComposite (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime

theorem isComposite_def (n : ℕ) : IsComposite n = (1 < n ∧ ¬ n.Prime) :=
  rfl

@[simp, grind =]
theorem isComposite_iff (n : ℕ) : IsComposite n ↔ 1 < n ∧ ¬ n.Prime :=
  Iff.rfl

/-- Every composite natural number satisfies `2 < n`. -/
theorem IsComposite.two_lt {n : ℕ} (h : IsComposite n) : 2 < n := by
  rw [isComposite_iff] at h
  have hne : n ≠ 2 := fun h2 ↦ h.2 (h2 ▸ Nat.prime_two)
  omega

/-- Equivalence between `Nat.IsCarmichael` and the paper's definition via Fermat bases
`1 < a < n` coprime to `n`. -/
theorem isCarmichael_iff_paper_def (n : ℕ) :
    n.IsCarmichael ↔
      IsComposite n ∧ ∀ a : ℕ, 1 < a → a < n → Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n] := by
  constructor
  · intro hn
    refine ⟨(isComposite_iff n).mpr ⟨by have := hn.two_lt; omega, hn.not_prime⟩,
      fun a _ _ hcop ↦ ?_⟩
    exact (Nat.probablePrime_iff_modEq n (by omega)).mp (hn.probablePrime_of_coprime hcop)
  · rintro ⟨hc, hmod⟩
    have h2 : 2 < n := hc.two_lt
    rw [isComposite_iff] at hc
    refine ⟨h2, hc.2, fun a ha ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · exfalso
      have h1 : n = 1 := (Nat.coprime_zero_left n).mp ha
      omega
    rw [Nat.probablePrime_iff_modEq n (Nat.pos_of_ne_zero ha0)]
    let r := a % n
    have hrmod : a ≡ r [MOD n] := (Nat.mod_modEq a n).symm
    have hrcop : r.Coprime n := by
      change r.gcd n = 1
      rw [← Nat.gcd_rec n a]
      exact ha.symm.gcd_eq_one
    have hrlt : r < n := Nat.mod_lt a (by omega)
    have hrpow : r ^ (n - 1) ≡ 1 [MOD n] := by
      rcases lt_trichotomy r 1 with hr0 | hr1 | hrgt
      · exfalso
        have hrzero : r = 0 := by omega
        rw [hrzero] at hrcop
        have h1 : n = 1 := (Nat.coprime_zero_left n).mp hrcop
        omega
      · rw [hr1, one_pow]
      · exact hmod r hrgt hrlt hrcop
    exact (hrmod.pow (n - 1)).trans hrpow

/-- Korselt's criterion (1899): `n` is a Carmichael number if and only if `n` is composite,
squarefree, and `p - 1 ∣ n - 1` for every prime `p ∣ n`. -/
theorem korselt_criterion (n : ℕ) :
    n.IsCarmichael ↔
      IsComposite n ∧ Squarefree n ∧ ∀ p, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  rw [Nat.isCarmichael_iff_korselt, isComposite_iff]
  constructor
  · rintro ⟨h2, hnp, hsq, hdvd⟩
    exact ⟨⟨by omega, hnp⟩, hsq, hdvd⟩
  · rintro ⟨⟨h1, hnp⟩, hsq, hdvd⟩
    have hne : n ≠ 2 := fun h2 ↦ hnp (h2 ▸ Nat.prime_two)
    exact ⟨by omega, hnp, hsq, hdvd⟩

/-- Prime-power component of the paper's Carmichael function $\lambda(p^a)$: equals
$\varphi(2^a) / 2$ when $p = 2$ and $a > 2$, and $\varphi(p^a)$ otherwise. -/
def carmichaelLambdaPrimePow (p a : ℕ) : ℕ :=
  if p = 2 ∧ 2 < a then (p ^ a).totient / 2 else (p ^ a).totient

theorem carmichaelLambdaPrimePow_def (p a : ℕ) :
    carmichaelLambdaPrimePow p a =
      if p = 2 ∧ 2 < a then (p ^ a).totient / 2 else (p ^ a).totient :=
  rfl

/-- Agreement between `carmichaelLambdaPrimePow p a` and `ArithmeticFunction.carmichael (p ^ a)`
for every prime `p` and exponent `a`. -/
theorem carmichaelLambdaPrimePow_eq_carmichael {p a : ℕ} (hp : p.Prime) :
    carmichaelLambdaPrimePow p a = ArithmeticFunction.carmichael (p ^ a) := by
  rw [carmichaelLambdaPrimePow_def]
  by_cases hp2 : p = 2
  · subst hp2
    by_cases ha : 2 < a
    · simp only [true_and, ha, ↓reduceIte]
      rw [← ArithmeticFunction.two_mul_carmichael_two_pow_of_three_le_eq_totient (by omega),
        Nat.mul_div_right _ (by decide)]
    · simp only [true_and, ha, ↓reduceIte]
      exact (ArithmeticFunction.carmichael_two_pow_of_le_two_eq_totient (by omega)).symm
  · simp only [hp2, false_and, ↓reduceIte]
    exact (ArithmeticFunction.carmichael_pow_of_prime_ne_two a hp hp2).symm

/-- Paper's Carmichael function $\lambda(n) = \mathrm{lcm}_{p \mid n} \lambda(p^{\nu_p(n)})$ for
`n ≠ 0`, with `carmichaelLambda 0 = 0`. -/
def carmichaelLambda (n : ℕ) : ℕ :=
  if n = 0 then 0
  else n.primeFactors.lcm fun p ↦ carmichaelLambdaPrimePow p (n.factorization p)

theorem carmichaelLambda_def (n : ℕ) :
    carmichaelLambda n =
      if n = 0 then 0
      else n.primeFactors.lcm fun p ↦ carmichaelLambdaPrimePow p (n.factorization p) :=
  rfl

@[simp]
theorem carmichaelLambda_zero : carmichaelLambda 0 = 0 :=
  rfl

theorem carmichaelLambda_eq_lcm {n : ℕ} (hn : n ≠ 0) :
    carmichaelLambda n =
      n.primeFactors.lcm fun p ↦ carmichaelLambdaPrimePow p (n.factorization p) := by
  rw [carmichaelLambda_def, ite_eq_right (fun h ↦ absurd h hn)]

/-- Exact equality between the paper's `carmichaelLambda n` and Mathlib's
`ArithmeticFunction.carmichael n` for every natural number `n`. -/
theorem carmichaelLambda_eq_carmichael (n : ℕ) :
    carmichaelLambda n = ArithmeticFunction.carmichael n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : NeZero n := ⟨hn⟩
  rw [carmichaelLambda_eq_lcm hn, ArithmeticFunction.carmichael_factorization n]
  refine Finset.lcm_congr rfl fun p hp ↦ ?_
  exact carmichaelLambdaPrimePow_eq_carmichael (Nat.prime_of_mem_primeFactors hp)

private lemma modEq_one_iff_dvd_sub_one {n m : ℕ} (hn : 1 ≤ n) :
    n ≡ 1 [MOD m] ↔ m ∣ n - 1 := by
  rw [Nat.modEq_iff_dvd]
  have hz : ((1 : ℕ) : ℤ) - (n : ℤ) = -((n - 1 : ℕ) : ℤ) := by omega
  rw [hz, dvd_neg, Int.natCast_dvd_natCast]

/-- Carmichael's criterion (1912): `n` is a Carmichael number if and only if `n` is composite and
`n ≡ 1 [MOD ArithmeticFunction.carmichael n]`. -/
theorem carmichael_1912_criterion (n : ℕ) :
    n.IsCarmichael ↔ IsComposite n ∧ n ≡ 1 [MOD ArithmeticFunction.carmichael n] := by
  constructor
  · intro hn
    have hc : IsComposite n := (isComposite_iff n).mpr ⟨by have := hn.two_lt; omega, hn.not_prime⟩
    refine ⟨hc, (modEq_one_iff_dvd_sub_one (by have := hn.two_lt; omega)).mpr
      hn.carmichael_dvd_sub_one⟩
  · rintro ⟨hc, hmod⟩
    have h2 : 2 < n := hc.two_lt
    have hn0 : n ≠ 0 := by omega
    have hdvd : ArithmeticFunction.carmichael n ∣ n - 1 :=
      (modEq_one_iff_dvd_sub_one (by omega)).mp hmod
    have hforall := (ArithmeticFunction.carmichael_dvd_iff_forall_modEq hn0).mp hdvd
    refine (isCarmichael_iff_paper_def n).mpr ⟨hc, fun a _ _ hcop ↦ hforall a hcop⟩

/-- Variant of Carmichael's criterion stated in terms of `carmichaelLambda`. -/
theorem carmichael_1912_criterion_lambda (n : ℕ) :
    n.IsCarmichael ↔ IsComposite n ∧ n ≡ 1 [MOD carmichaelLambda n] := by
  rw [carmichaelLambda_eq_carmichael]
  exact carmichael_1912_criterion n

/-- Every Carmichael number is odd and has at least three distinct prime factors. -/
theorem carmichael_odd_and_three_primeFactors {n : ℕ} (hn : n.IsCarmichael) :
    Odd n ∧ 3 ≤ n.primeFactors.card :=
  ⟨hn.odd, hn.three_le_card_primeFactors⟩

private lemma squarefree_prod_of_forall_prime {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : a.Prime := hp a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, p.Prime := fun p hpt ↦ hp p (Finset.mem_insert_of_mem hpt)
    rw [Finset.prod_insert hat]
    have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun b hbt ↦
        (Nat.coprime_primes ha (ht b hbt)).mpr fun hab ↦ hat (hab ▸ hbt)
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    rcases hq.dvd_mul.mp (dvd_trans (dvd_mul_left q q) hqq) with hqa | hqt
    · have hqa_eq : q = a := (Nat.prime_dvd_prime_iff_eq hq ha).mp hqa
      subst hqa_eq
      have hqq_dvd : q * q ∣ q := (hcop.mul_left hcop).dvd_of_dvd_mul_right hqq
      have hle : q * q ≤ q := Nat.le_of_dvd hq.pos hqq_dvd
      nlinarith [hq.two_le]
    · have hqne : q ≠ a := fun hqa ↦ by
        subst hqa
        have h1 : q ∣ Nat.gcd q (∏ p ∈ t, p) := Nat.dvd_gcd dvd_rfl hqt
        rw [hcop.gcd_eq_one] at h1
        exact hq.not_dvd_one h1
      have hqcop : (q * q).Coprime a :=
        ((Nat.coprime_primes hq ha).mpr hqne).mul_left ((Nat.coprime_primes hq ha).mpr hqne)
      have hqq_dvd : q * q ∣ ∏ p ∈ t, p := hqcop.dvd_of_dvd_mul_left hqq
      exact (Nat.squarefree_iff_prime_squarefree.mp (ih ht)) q hq hqq_dvd

private lemma prime_dvd_finset_prod {q : ℕ} (hq : q.Prime) {S : Finset ℕ}
    (hdvd : q ∣ ∏ p ∈ S, p) : ∃ p ∈ S, q ∣ p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqt
    · exact ⟨a, Finset.mem_insert_self a t, hqa⟩
    · obtain ⟨p, hpt, hqp⟩ := ih hqt
      exact ⟨p, Finset.mem_insert_of_mem hpt, hqp⟩

/-- Prime factors of a finite product of primes equal the finite set of those primes. -/
theorem primeFactors_prod_of_forall_prime {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  have hne : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hps ↦ (hp p hps).ne_zero
  ext q
  rw [Nat.mem_primeFactors_of_ne_zero hne]
  constructor
  · rintro ⟨hq, hqdvd⟩
    obtain ⟨p, hpS, hqp⟩ := prime_dvd_finset_prod hq hqdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hp p hpS)).mp hqp]
  · intro hqS
    exact ⟨hp q hqS, Finset.dvd_prod_of_mem _ hqS⟩

/-- Any product of at least two distinct primes `p` satisfying `p - 1 ∣ (∏ q ∈ S, q) - 1` is a
Carmichael number (by Korselt's criterion). -/
theorem isCarmichael_prod_finset {S : Finset ℕ} (hcard : 2 ≤ S.card) (hp : ∀ p ∈ S, p.Prime)
    (hdvd : ∀ p ∈ S, p - 1 ∣ (∏ q ∈ S, q) - 1) : (∏ p ∈ S, p).IsCarmichael := by
  classical
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hp₂' : p₂ ∈ S.erase p₁ := Finset.mem_erase.mpr ⟨hpne.symm, hp₂⟩
  have hprod_split : ∏ p ∈ S, p = p₁ * ∏ p ∈ S.erase p₁, p :=
    (Finset.mul_prod_erase S id hp₁).symm
  have hrest_ge : 2 ≤ ∏ p ∈ S.erase p₁, p := by
    have hsplit2 : ∏ p ∈ S.erase p₁, p = p₂ * ∏ p ∈ (S.erase p₁).erase p₂, p :=
      (Finset.mul_prod_erase (S.erase p₁) id hp₂').symm
    have htail_pos : 1 ≤ ∏ p ∈ (S.erase p₁).erase p₂, p :=
      Finset.one_le_prod fun r hr ↦
        (hp r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).one_le
    nlinarith [(hp p₂ hp₂).two_le]
  have hp₁_ge : 2 ≤ p₁ := (hp p₁ hp₁).two_le
  have hnotp : ¬ (∏ p ∈ S, p).Prime := by
    rw [hprod_split]
    exact Nat.not_prime_mul (by omega) (by omega)
  have hgt2 : 2 < ∏ p ∈ S, p := by
    rw [hprod_split]
    nlinarith
  refine (korselt_criterion _).mpr ⟨(isComposite_iff _).mpr ⟨by omega, hnotp⟩,
    squarefree_prod_of_forall_prime hp, fun q hq hqdvd ↦ ?_⟩
  obtain ⟨p, hpS, hqp⟩ := prime_dvd_finset_prod hq hqdvd
  have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq (hp p hpS)).mp hqp
  subst hqp_eq
  exact hdvd q hpS

private lemma isCarmichael_of_primeList {ps : List ℕ} (hnodup : ps.Nodup)
    (hlen : 2 ≤ ps.length) (hp : ∀ p ∈ ps, p.Prime)
    (hdvd : ∀ p ∈ ps, p - 1 ∣ ps.prod - 1) : ps.prod.IsCarmichael := by
  classical
  have hmem : ∀ p ∈ ps.toFinset, p.Prime := fun p h ↦ hp p (List.mem_toFinset.mp h)
  have hprod : ∏ p ∈ ps.toFinset, p = ps.prod := by
    simpa using List.prod_toFinset id hnodup
  have hcard : 2 ≤ ps.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup]
    exact hlen
  rw [← hprod]
  refine isCarmichael_prod_finset hcard hmem fun p hpS ↦ ?_
  rw [hprod]
  exact hdvd p (List.mem_toFinset.mp hpS)

private lemma isCarmichael_of_primeList_eq {n : ℕ} (ps : List ℕ) (hprod : ps.prod = n)
    (hnodup : ps.Nodup) (hlen : 2 ≤ ps.length) (hp : ∀ p ∈ ps, p.Prime)
    (hdvd : ∀ p ∈ ps, p - 1 ∣ n - 1) : n.IsCarmichael := by
  subst hprod
  exact isCarmichael_of_primeList hnodup hlen hp hdvd

/-- The first sixteen Carmichael numbers (`561` through `75361`). -/
def firstSixteenCarmichaelNumbers : List ℕ :=
  [561, 1105, 1729, 2465, 2821, 6601, 8911, 10585,
   15841, 29341, 41041, 46657, 52633, 62745, 63973, 75361]

theorem firstSixteenCarmichaelNumbers_def :
    firstSixteenCarmichaelNumbers =
      [561, 1105, 1729, 2465, 2821, 6601, 8911, 10585,
       15841, 29341, 41041, 46657, 52633, 62745, 63973, 75361] :=
  rfl

/-- Every element of `firstSixteenCarmichaelNumbers` is a Carmichael number. -/
theorem first_sixteen_carmichael_numbers :
    ∀ n ∈ firstSixteenCarmichaelNumbers, n.IsCarmichael := by
  intro n hn
  rw [firstSixteenCarmichaelNumbers_def] at hn
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [3, 11, 17]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [5, 13, 17]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [7, 13, 19]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [5, 17, 29]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [7, 13, 31]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [7, 23, 41]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [7, 19, 67]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [5, 29, 73]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [7, 31, 73]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [13, 37, 61]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [7, 11, 13, 41]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [13, 37, 97]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [7, 73, 103]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [3, 5, 47, 89]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [7, 13, 19, 37]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases List.mem_cons.mp hn with rfl | hn
  · exact isCarmichael_of_primeList_eq [11, 13, 17, 31]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp at hn

/-! ### 2. Erdős Construction and Algorithm 4 Correctness -/

/-- The `i`-th prime number (`0`-indexed: `nthPrime 0 = 2`, `nthPrime 1 = 3`, ...). -/
noncomputable def nthPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

theorem nthPrime_def (i : ℕ) : nthPrime i = Nat.nth Nat.Prime i :=
  rfl

theorem nthPrime_prime (i : ℕ) : (nthPrime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem nthPrime_injective : Function.Injective nthPrime :=
  nthPrime_strictMono.injective

@[simp]
theorem nthPrime_zero : nthPrime 0 = 2 :=
  Nat.nth_prime_zero_eq_two

@[simp]
theorem nthPrime_one : nthPrime 1 = 3 :=
  Nat.nth_prime_one_eq_three

@[simp]
theorem nthPrime_two : nthPrime 2 = 5 :=
  Nat.nth_prime_two_eq_five

/-- Set $Q = \{q_1, \dots, q_r\}$ of the first `r` primes in the Erdős construction. -/
noncomputable def erdosPrimeSet (r : ℕ) : Finset ℕ :=
  (Finset.range r).image nthPrime

theorem erdosPrimeSet_def (r : ℕ) : erdosPrimeSet r = (Finset.range r).image nthPrime :=
  rfl

@[simp, grind =]
theorem mem_erdosPrimeSet_iff (r p : ℕ) : p ∈ erdosPrimeSet r ↔ ∃ i < r, nthPrime i = p := by
  simp [erdosPrimeSet_def]

theorem card_erdosPrimeSet (r : ℕ) : (erdosPrimeSet r).card = r := by
  rw [erdosPrimeSet_def, Finset.card_image_of_injective _ nthPrime_injective, Finset.card_range]

theorem prime_of_mem_erdosPrimeSet {r p : ℕ} (hp : p ∈ erdosPrimeSet r) : p.Prime := by
  obtain ⟨i, _, rfl⟩ := (mem_erdosPrimeSet_iff r p).mp hp
  exact nthPrime_prime i

/-- Modulus $\Lambda = \prod_{i < r} q_i^{h_i}$ formed from the first `r` primes with exponent
vector `H : Fin r → ℕ`. -/
noncomputable def erdosModulus {r : ℕ} (H : Fin r → ℕ) : ℕ :=
  ∏ i : Fin r, (nthPrime i.1) ^ (H i)

theorem erdosModulus_def {r : ℕ} (H : Fin r → ℕ) :
    erdosModulus H = ∏ i : Fin r, (nthPrime i.1) ^ (H i) :=
  rfl

theorem erdosModulus_pos {r : ℕ} (H : Fin r → ℕ) : 0 < erdosModulus H := by
  rw [erdosModulus_def]
  exact Finset.prod_pos fun i _ ↦ pow_pos (nthPrime_prime i.1).pos _

theorem erdosModulus_ge_two {r : ℕ} {H : Fin r → ℕ} (hr : 1 ≤ r) (hH : ∀ i, 1 ≤ H i) :
    2 ≤ erdosModulus H := by
  rw [erdosModulus_def]
  let i₀ : Fin r := ⟨0, hr⟩
  have hsplit : ∏ i : Fin r, (nthPrime i.1) ^ (H i) =
      (nthPrime i₀.1) ^ (H i₀) * ∏ i ∈ Finset.univ.erase i₀, (nthPrime i.1) ^ (H i) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (nthPrime i.1) ^ (H i)) (Finset.mem_univ i₀)).symm
  rw [hsplit]
  have hfirst : 2 ≤ (nthPrime i₀.1) ^ (H i₀) := by
    have hp0 : nthPrime i₀.1 = 2 := nthPrime_zero
    rw [hp0]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (hH i₀))
  have htail : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, (nthPrime i.1) ^ (H i) :=
    Finset.one_le_prod fun i _ ↦ Nat.one_le_pow _ _ (nthPrime_prime i.1).pos
  nlinarith

/-- Prime pool $\mathcal{P} = \{p \text{ prime} : p - 1 \mid \Lambda,\ p \nmid \Lambda\}$ computed
from divisors `d ∣ Λ` by filtering `d + 1`. -/
def erdosPrimePool (Λ : ℕ) : Finset ℕ :=
  (Λ.divisors.image (· + 1)).filter (fun p ↦ p.Prime ∧ ¬ p ∣ Λ)

theorem erdosPrimePool_def (Λ : ℕ) :
    erdosPrimePool Λ = (Λ.divisors.image (· + 1)).filter (fun p ↦ p.Prime ∧ ¬ p ∣ Λ) :=
  rfl

/-- Membership characterization of `erdosPrimePool Λ` for `0 < Λ`. -/
theorem mem_erdosPrimePool_iff {Λ p : ℕ} (hΛ : 0 < Λ) :
    p ∈ erdosPrimePool Λ ↔ p.Prime ∧ p - 1 ∣ Λ ∧ ¬ p ∣ Λ := by
  rw [erdosPrimePool_def, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, hp, hndvd⟩
    exact ⟨hp, (Nat.mem_divisors.mp hd).1, hndvd⟩
  · rintro ⟨hp, hdvd, hndvd⟩
    refine ⟨⟨p - 1, Nat.mem_divisors.mpr ⟨hdvd, hΛ.ne'⟩, Nat.sub_add_cancel hp.one_le⟩, hp, hndvd⟩

theorem prime_of_mem_erdosPrimePool {Λ p : ℕ} (hp : p ∈ erdosPrimePool Λ) : p.Prime := by
  rw [erdosPrimePool_def, Finset.mem_filter] at hp
  exact hp.2.1

theorem not_dvd_of_mem_erdosPrimePool {Λ p : ℕ} (hp : p ∈ erdosPrimePool Λ) : ¬ p ∣ Λ := by
  rw [erdosPrimePool_def, Finset.mem_filter] at hp
  exact hp.2.2

theorem sub_one_dvd_of_mem_erdosPrimePool {Λ p : ℕ} (hΛ : 0 < Λ) (hp : p ∈ erdosPrimePool Λ) :
    p - 1 ∣ Λ :=
  ((mem_erdosPrimePool_iff hΛ).mp hp).2.1

/-- Every prime in `erdosPrimePool Λ` is coprime to `Λ`. -/
theorem coprime_of_mem_erdosPrimePool {Λ p : ℕ} (hp : p ∈ erdosPrimePool Λ) : Nat.Coprime p Λ :=
  (prime_of_mem_erdosPrimePool hp).coprime_iff_not_dvd.mpr (not_dvd_of_mem_erdosPrimePool hp)

/-- No prime in `erdosPrimePool (erdosModulus H)` belongs to the base prime set `erdosPrimeSet r`
when all exponents `H i` are positive. -/
theorem not_mem_erdosPrimeSet_of_mem_erdosPrimePool {r : ℕ} {H : Fin r → ℕ}
    (hH : ∀ i, 1 ≤ H i) {p : ℕ} (hp : p ∈ erdosPrimePool (erdosModulus H)) :
    p ∉ erdosPrimeSet r := by
  intro hpQ
  obtain ⟨i, hir, rfl⟩ := (mem_erdosPrimeSet_iff r p).mp hpQ
  let fi : Fin r := ⟨i, hir⟩
  have h1 : nthPrime i ∣ (nthPrime fi.1) ^ (H fi) := dvd_pow_self _ (by have := hH fi; omega)
  have h2 : (nthPrime fi.1) ^ (H fi) ∣ erdosModulus H := by
    rw [erdosModulus_def]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ fi)
  exact not_dvd_of_mem_erdosPrimePool hp (h1.trans h2)

/-- Product of all primes in `erdosPrimePool Λ` is coprime to `Λ`. -/
theorem coprime_prod_erdosPrimePool {Λ : ℕ} :
    Nat.Coprime (∏ p ∈ erdosPrimePool Λ, p) Λ :=
  Nat.Coprime.prod_left fun _ hp ↦ coprime_of_mem_erdosPrimePool hp

/-- Correctness of Step 5 of the Erdős algorithm: any subset `S ⊆ erdosPrimePool Λ` with
`2 ≤ S.card` and `∏ p ∈ S, p ≡ 1 [MOD Λ]` produces a Carmichael number `∏ p ∈ S, p`. -/
theorem erdos_step5_isCarmichael {Λ : ℕ} (hΛ : 0 < Λ) {S : Finset ℕ}
    (hSsub : S ⊆ erdosPrimePool Λ) (hScard : 2 ≤ S.card)
    (hmod : (∏ p ∈ S, p) ≡ 1 [MOD Λ]) :
    (∏ p ∈ S, p).IsCarmichael := by
  have hprime : ∀ p ∈ S, p.Prime := fun p hp ↦ prime_of_mem_erdosPrimePool (hSsub hp)
  have hpos : 1 ≤ ∏ p ∈ S, p := Finset.one_le_prod fun p hp ↦ (hprime p hp).one_le
  have hΛdvd : Λ ∣ (∏ p ∈ S, p) - 1 := (modEq_one_iff_dvd_sub_one hpos).mp hmod
  refine isCarmichael_prod_finset hScard hprime fun p hp ↦ ?_
  exact (sub_one_dvd_of_mem_erdosPrimePool hΛ (hSsub hp)).trans hΛdvd

/-- Any Carmichael number produced in Step 5 automatically has at least three prime factors. -/
theorem erdos_step5_three_le_card {Λ : ℕ} (hΛ : 0 < Λ) {S : Finset ℕ}
    (hSsub : S ⊆ erdosPrimePool Λ) (hScard : 2 ≤ S.card)
    (hmod : (∏ p ∈ S, p) ≡ 1 [MOD Λ]) :
    3 ≤ S.card := by
  have hcarm := erdos_step5_isCarmichael hΛ hSsub hScard hmod
  have hpf : (∏ p ∈ S, p).primeFactors = S :=
    primeFactors_prod_of_forall_prime fun p hp ↦ prime_of_mem_erdosPrimePool (hSsub hp)
  rw [← hpf]
  exact hcarm.three_le_card_primeFactors

/-- Step 5 correctness specialized to `Λ = erdosModulus H` with `1 ≤ r` and `∀ i, 1 ≤ H i`. -/
theorem erdos_step5_of_erdosModulus {r : ℕ} {H : Fin r → ℕ} (hr : 1 ≤ r) (hH : ∀ i, 1 ≤ H i)
    {S : Finset ℕ} (hSsub : S ⊆ erdosPrimePool (erdosModulus H)) (hScard : 2 ≤ S.card)
    (hmod : (∏ p ∈ S, p) ≡ 1 [MOD erdosModulus H]) :
    (∏ p ∈ S, p).IsCarmichael ∧ 3 ≤ S.card :=
  have h2 : 2 ≤ erdosModulus H := erdosModulus_ge_two hr hH
  ⟨erdos_step5_isCarmichael (by omega) hSsub hScard hmod,
    erdos_step5_three_le_card (by omega) hSsub hScard hmod⟩

/-- Quotient identity for `B := ∏ p ∈ erdosPrimePool Λ, p` and `T ⊆ erdosPrimePool Λ`:
`B / ∏ p ∈ T, p = ∏ p ∈ erdosPrimePool Λ \ T, p`. -/
theorem erdosPrimePool_prod_div_eq_sdiff {Λ : ℕ} {T : Finset ℕ}
    (hTsub : T ⊆ erdosPrimePool Λ) :
    (∏ p ∈ erdosPrimePool Λ, p) / (∏ p ∈ T, p) = ∏ p ∈ erdosPrimePool Λ \ T, p := by
  have hsplit : ∏ p ∈ erdosPrimePool Λ, p =
      (∏ p ∈ T, p) * ∏ p ∈ erdosPrimePool Λ \ T, p := by
    rw [mul_comm, Finset.prod_sdiff hTsub]
  have hpos : 0 < ∏ p ∈ T, p :=
    Finset.prod_pos fun p hp ↦ (prime_of_mem_erdosPrimePool (hTsub hp)).pos
  rw [hsplit, Nat.mul_div_cancel_left (∏ p ∈ erdosPrimePool Λ \ T, p) hpos]

private lemma modEq_cancel_left_of_coprime {Λ c a b : ℕ} (hc : Nat.Coprime c Λ)
    (h : c * a ≡ c * b [MOD Λ]) : a ≡ b [MOD Λ] := by
  rcases eq_or_ne Λ 0 with rfl | hΛ
  · have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
    have heq : c * a = c * b := by simpa [Nat.ModEq] using h
    simpa [Nat.ModEq] using Nat.mul_left_cancel (Nat.pos_of_ne_zero hc0) heq
  · have : NeZero Λ := ⟨hΛ⟩
    rw [← ZMod.natCast_eq_natCast_iff] at h ⊢
    push_cast at h
    have hu : IsUnit (c : ZMod Λ) := ⟨ZMod.unitOfCoprime c hc, rfl⟩
    exact hu.mul_left_cancel h

/-- Correctness of Step 8 of the Erdős algorithm: if `T ⊆ P := erdosPrimePool Λ` satisfies
`∏ p ∈ T, p ≡ B [MOD Λ]` (with `B = ∏ p ∈ P, p`) and `2 ≤ (P \ T).card`, then
`B / ∏ p ∈ T, p = ∏ p ∈ P \ T, p` and `∏ p ∈ P \ T, p` is a Carmichael number. -/
theorem erdos_step8_isCarmichael {Λ : ℕ} (hΛ : 0 < Λ) {T : Finset ℕ}
    (hTsub : T ⊆ erdosPrimePool Λ)
    (hmod : (∏ p ∈ T, p) ≡ (∏ p ∈ erdosPrimePool Λ, p) [MOD Λ])
    (hrem : 2 ≤ (erdosPrimePool Λ \ T).card) :
    (∏ p ∈ erdosPrimePool Λ, p) / (∏ p ∈ T, p) = ∏ p ∈ erdosPrimePool Λ \ T, p ∧
      (∏ p ∈ erdosPrimePool Λ \ T, p).IsCarmichael := by
  have hdiv := erdosPrimePool_prod_div_eq_sdiff hTsub
  have hsplit : (∏ p ∈ T, p) * (∏ p ∈ erdosPrimePool Λ \ T, p) = ∏ p ∈ erdosPrimePool Λ, p := by
    rw [mul_comm, Finset.prod_sdiff hTsub]
  have hcopT : Nat.Coprime (∏ p ∈ T, p) Λ :=
    Nat.Coprime.prod_left fun p hp ↦ coprime_of_mem_erdosPrimePool (hTsub hp)
  have hcong : (∏ p ∈ T, p) * (∏ p ∈ erdosPrimePool Λ \ T, p) ≡ (∏ p ∈ T, p) * 1 [MOD Λ] := by
    rw [hsplit, mul_one]
    exact hmod.symm
  have hsdiff_mod : (∏ p ∈ erdosPrimePool Λ \ T, p) ≡ 1 [MOD Λ] :=
    modEq_cancel_left_of_coprime hcopT hcong
  exact ⟨hdiv, erdos_step5_isCarmichael hΛ Finset.sdiff_subset hrem hsdiff_mod⟩

/-- Step 8 correctness under Algorithm 2's half-size bound `T.card ≤ (P.card - 1) / 2` when
`3 ≤ P.card`, which automatically ensures `2 ≤ (P \ T).card`. -/
theorem erdos_step8_isCarmichael_of_half_bound {Λ : ℕ} (hΛ : 0 < Λ) {T : Finset ℕ}
    (hPcard : 3 ≤ (erdosPrimePool Λ).card) (hTsub : T ⊆ erdosPrimePool Λ)
    (hTcard : T.card ≤ ((erdosPrimePool Λ).card - 1) / 2)
    (hmod : (∏ p ∈ T, p) ≡ (∏ p ∈ erdosPrimePool Λ, p) [MOD Λ]) :
    (∏ p ∈ erdosPrimePool Λ, p) / (∏ p ∈ T, p) = ∏ p ∈ erdosPrimePool Λ \ T, p ∧
      ((∏ p ∈ erdosPrimePool Λ, p) / (∏ p ∈ T, p)).IsCarmichael := by
  have hsdiff_card : (erdosPrimePool Λ \ T).card = (erdosPrimePool Λ).card - T.card :=
    Finset.card_sdiff_of_subset hTsub
  have hrem : 2 ≤ (erdosPrimePool Λ \ T).card := by
    rw [hsdiff_card]
    omega
  obtain ⟨hdiv, hcarm⟩ := erdos_step8_isCarmichael hΛ hTsub hmod hrem
  exact ⟨hdiv, hdiv ▸ hcarm⟩

/-! ### 3. Bridges to `SubsetProduct` (`IsMsppModEq`, `groupMsppSol`, `BA_MSPP`) -/

/-- Canonical strictly increasing enumeration of `erdosPrimePool Λ` into `Fin (m + 1) → ℕ`
whenever `hcard : (erdosPrimePool Λ).card = m + 1`. -/
def erdosPoolEnum (Λ : ℕ) {m : ℕ} (hcard : (erdosPrimePool Λ).card = m + 1) :
    Fin (m + 1) ↪o ℕ :=
  (erdosPrimePool Λ).orderEmbOfFin hcard

theorem erdosPoolEnum_def (Λ : ℕ) {m : ℕ} (hcard : (erdosPrimePool Λ).card = m + 1) :
    erdosPoolEnum Λ hcard = (erdosPrimePool Λ).orderEmbOfFin hcard :=
  rfl

theorem erdosPoolEnum_mem (Λ : ℕ) {m : ℕ} (hcard : (erdosPrimePool Λ).card = m + 1)
    (i : Fin (m + 1)) : erdosPoolEnum Λ hcard i ∈ erdosPrimePool Λ := by
  rw [erdosPoolEnum_def]
  exact Finset.orderEmbOfFin_mem (erdosPrimePool Λ) hcard i

theorem erdosPoolEnum_injective (Λ : ℕ) {m : ℕ} (hcard : (erdosPrimePool Λ).card = m + 1) :
    Function.Injective (erdosPoolEnum Λ hcard) :=
  (erdosPoolEnum Λ hcard).injective

/-- An `IsMsppModEq Λ u 1 I` solution over an injective indexing `u` of primes in
`erdosPrimePool Λ` with `2 ≤ I.card` yields a Carmichael number `∏ i ∈ I, u i`. -/
theorem erdos_step5_of_isMsppModEq {Λ m : ℕ} (hΛ : 0 < Λ) {u : Fin (m + 1) → ℕ}
    (hu_mem : ∀ i, u i ∈ erdosPrimePool Λ) (hu_inj : Function.Injective u)
    {I : Finset (Fin (m + 1))} (hIcard : 2 ≤ I.card) (hsol : IsMsppModEq Λ u 1 I) :
    (∏ i ∈ I, u i).IsCarmichael ∧ 3 ≤ I.card := by
  have hSsub : I.image u ⊆ erdosPrimePool Λ := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hu_mem i
  have hprod : ∏ p ∈ I.image u, p = ∏ i ∈ I, u i :=
    Finset.prod_image fun x _ y _ hxy ↦ hu_inj hxy
  have hScard : (I.image u).card = I.card := Finset.card_image_of_injective I hu_inj
  have hmod : (∏ p ∈ I.image u, p) ≡ 1 [MOD Λ] := by
    rw [hprod]
    exact (isMsppModEq_def Λ u 1 I) ▸ hsol
  rw [← hprod, ← hScard]
  exact ⟨erdos_step5_isCarmichael hΛ hSsub (by omega) hmod,
    erdos_step5_three_le_card hΛ hSsub (by omega) hmod⟩

/-- Group-MSPP Step 5 correctness: any solution `I ∈ groupMsppSol (msppUnitsOfNat u hu_cop) 1`
with `2 ≤ I.card` over an injective indexing `u` of primes in `erdosPrimePool Λ` yields a
Carmichael number `∏ i ∈ I, u i`. -/
theorem erdos_step5_of_groupMsppSol {Λ m : ℕ} (hΛ : 0 < Λ) {u : Fin (m + 1) → ℕ}
    (hu_mem : ∀ i, u i ∈ erdosPrimePool Λ) (hu_inj : Function.Injective u)
    (hu_cop : ∀ i, Nat.Coprime (u i) Λ :=
      fun i ↦ coprime_of_mem_erdosPrimePool (hu_mem i))
    {I : Finset (Fin (m + 1))} (hIcard : 2 ≤ I.card)
    (hsol : I ∈ groupMsppSol (msppUnitsOfNat u hu_cop) 1) :
    (∏ i ∈ I, u i).IsCarmichael ∧ 3 ≤ I.card := by
  have hunit : (1 : (ZMod Λ)ˣ) = ZMod.unitOfCoprime 1 (Nat.coprime_one_left Λ) := by
    ext; simp
  have hmspp : IsMsppModEq Λ u 1 I := by
    rw [isMsppModEq_iff_isGroupMsppSubset u hu_cop 1 (Nat.coprime_one_left Λ),
      isGroupMsppSubset_def, ← hunit]
    exact (mem_groupMsppSol_iff).mp hsol
  exact erdos_step5_of_isMsppModEq hΛ hu_mem hu_inj hIcard hmspp

/-- Algorithm 2 ($\mathrm{BA\_MSPP}$) Step 5 bridge: any collision in
`weightLeftSet (msppUnitsOfNat u hu_cop) I₁ h₁ ∩ weightRightSet (msppUnitsOfNat u hu_cop) 1 I₂ h₂`
for disjoint `I₁, I₂` with `2 ≤ h₁ + h₂` yields a Carmichael number. -/
theorem erdos_step5_of_baMspp {Λ m : ℕ} (hΛ : 0 < Λ) {u : Fin (m + 1) → ℕ}
    (hu_mem : ∀ i, u i ∈ erdosPrimePool Λ) (hu_inj : Function.Injective u)
    (hu_cop : ∀ i, Nat.Coprime (u i) Λ :=
      fun i ↦ coprime_of_mem_erdosPrimePool (hu_mem i))
    {I₁ I₂ : Finset (Fin (m + 1))} (hdisj : Disjoint I₁ I₂) {h₁ h₂ : ℕ} (hh : 2 ≤ h₁ + h₂)
    (hne : (weightLeftSet (msppUnitsOfNat u hu_cop) I₁ h₁ ∩
      weightRightSet (msppUnitsOfNat u hu_cop) 1 I₂ h₂).Nonempty) :
    ∃ I : Finset (Fin (m + 1)), I.card = h₁ + h₂ ∧ (∏ i ∈ I, u i).IsCarmichael := by
  obtain ⟨I, hIsol, _, hcard⟩ := baMspp_solution_card hdisj hne
  exact ⟨I, hcard, (erdos_step5_of_groupMsppSol hΛ hu_mem hu_inj hu_cop
    (hcard ▸ hh) hIsol).1⟩

/-- Group-MSPP Step 8 bridge: given a bijection `u : Fin (m + 1) → ℕ` onto `erdosPrimePool Λ`
(for example `erdosPoolEnum Λ hcard`) with `3 ≤ m + 1`, any solution
`I ∈ groupMsppSol (msppUnitsOfNat u hu_cop) (ZMod.unitOfCoprime B hBcop)` with `I.card ≤ m / 2`
yields a Carmichael number `B / ∏ i ∈ I, u i`. -/
theorem erdos_step8_of_groupMsppSol {Λ m : ℕ} (hΛ : 0 < Λ) (hm : 3 ≤ m + 1)
    {u : Fin (m + 1) → ℕ} (hu_mem : ∀ i, u i ∈ erdosPrimePool Λ) (hu_inj : Function.Injective u)
    (hcard : (erdosPrimePool Λ).card = m + 1)
    (hu_cop : ∀ i, Nat.Coprime (u i) Λ :=
      fun i ↦ coprime_of_mem_erdosPrimePool (hu_mem i))
    {I : Finset (Fin (m + 1))} (hIcard : I.card ≤ m / 2)
    (hsol : I ∈ groupMsppSol (msppUnitsOfNat u hu_cop)
      (ZMod.unitOfCoprime (∏ p ∈ erdosPrimePool Λ, p) coprime_prod_erdosPrimePool)) :
    let B := ∏ p ∈ erdosPrimePool Λ, p
    (B / ∏ i ∈ I, u i).IsCarmichael := by
  dsimp only
  set B := ∏ p ∈ erdosPrimePool Λ, p
  have hTsub : I.image u ⊆ erdosPrimePool Λ := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hu_mem i
  have hprod : ∏ p ∈ I.image u, p = ∏ i ∈ I, u i :=
    Finset.prod_image fun x _ y _ hxy ↦ hu_inj hxy
  have hTcard : (I.image u).card ≤ ((erdosPrimePool Λ).card - 1) / 2 := by
    rw [Finset.card_image_of_injective I hu_inj, hcard]
    simpa using hIcard
  have hmod : (∏ p ∈ I.image u, p) ≡ B [MOD Λ] := by
    rw [hprod]
    have hmspp : IsMsppModEq Λ u B I := by
      rw [isMsppModEq_iff_isGroupMsppSubset u hu_cop B coprime_prod_erdosPrimePool,
        isGroupMsppSubset_def]
      exact (mem_groupMsppSol_iff).mp hsol
    exact (isMsppModEq_def Λ u B I) ▸ hmspp
  rw [← hprod]
  exact (erdos_step8_isCarmichael_of_half_bound hΛ (by omega) hTsub hTcard hmod).2

/-- Algorithm 2 ($\mathrm{BA\_MSPP}$) Step 8 bridge: any collision in
`weightLeftSet (msppUnitsOfNat u hu_cop) I₁ h₁ ∩ weightRightSet (msppUnitsOfNat u hu_cop) cB I₂ h₂`
for disjoint `I₁, I₂` with `h₁ + h₂ ≤ m / 2` and `3 ≤ m + 1` yields a Carmichael number
`B / ∏ i ∈ I, u i`. -/
theorem erdos_step8_of_baMspp {Λ m : ℕ} (hΛ : 0 < Λ) (hm : 3 ≤ m + 1)
    {u : Fin (m + 1) → ℕ} (hu_mem : ∀ i, u i ∈ erdosPrimePool Λ) (hu_inj : Function.Injective u)
    (hcard : (erdosPrimePool Λ).card = m + 1)
    (hu_cop : ∀ i, Nat.Coprime (u i) Λ :=
      fun i ↦ coprime_of_mem_erdosPrimePool (hu_mem i))
    {I₁ I₂ : Finset (Fin (m + 1))} (hdisj : Disjoint I₁ I₂) {h₁ h₂ : ℕ} (hh : h₁ + h₂ ≤ m / 2)
    (hne : (weightLeftSet (msppUnitsOfNat u hu_cop) I₁ h₁ ∩
      weightRightSet (msppUnitsOfNat u hu_cop)
        (ZMod.unitOfCoprime (∏ p ∈ erdosPrimePool Λ, p) coprime_prod_erdosPrimePool)
        I₂ h₂).Nonempty) :
    let B := ∏ p ∈ erdosPrimePool Λ, p
    ∃ I : Finset (Fin (m + 1)), I.card = h₁ + h₂ ∧ (B / ∏ i ∈ I, u i).IsCarmichael := by
  obtain ⟨I, hIsol, _, hIcard⟩ := baMspp_solution_card hdisj hne
  exact ⟨I, hIcard, erdos_step8_of_groupMsppSol hΛ hm hu_mem hu_inj hcard hu_cop
    (hIcard ▸ hh) hIsol⟩

/-! ### 4. Concrete Algorithm 4 Witness ($\Lambda = 36$) -/

/-- Concrete Algorithm 4 witness for $r = 2$, $\mathbf{H} = (2, 2)$ ($\Lambda = 36$):
1. `erdosModulus ![2, 2] = 36` and `erdosPrimePool 36 = {5, 7, 13, 19, 37}`.
2. Step 5 subset `S = {7, 13, 19}` gives `1729.IsCarmichael`.
3. Step 8 subset `T = {5, 37}` satisfies `2 ≤ T.card ≤ (P.card - 1) / 2` and
   `∏ p ∈ T, p ≡ B [MOD 36]`, giving `B / ∏ p ∈ T, p = 1729` and `(B / ∏ p ∈ T, p).IsCarmichael`. -/
theorem alg4_concrete_witness_36 :
    let H : Fin 2 → ℕ := ![2, 2]
    let Λ := erdosModulus H
    let P := erdosPrimePool 36
    let B := ∏ p ∈ P, p
    let S : Finset ℕ := {7, 13, 19}
    let T : Finset ℕ := {5, 37}
    Λ = 36 ∧ P = {5, 7, 13, 19, 37} ∧
      (S ⊆ P ∧ 2 ≤ S.card ∧ (∏ p ∈ S, p) ≡ 1 [MOD Λ] ∧
        ∏ p ∈ S, p = 1729 ∧ (∏ p ∈ S, p).IsCarmichael) ∧
      (T ⊆ P ∧ 2 ≤ T.card ∧ T.card ≤ (P.card - 1) / 2 ∧
        (∏ p ∈ T, p) ≡ B [MOD Λ] ∧
        B / (∏ p ∈ T, p) = ∏ p ∈ P \ T, p ∧ B / (∏ p ∈ T, p) = 1729 ∧
        (B / (∏ p ∈ T, p)).IsCarmichael) := by
  dsimp only
  have hΛ : erdosModulus (![2, 2] : Fin 2 → ℕ) = 36 := by
    rw [erdosModulus_def, Fin.prod_univ_two]
    simp
  have hP : erdosPrimePool 36 = ({5, 7, 13, 19, 37} : Finset ℕ) := by
    rw [erdosPrimePool_def]
    decide
  let S : Finset ℕ := {7, 13, 19}
  let T : Finset ℕ := {5, 37}
  have hSsub : S ⊆ erdosPrimePool 36 := by rw [hP]; decide
  have hScard : 2 ≤ S.card := by decide
  have hSmod : (∏ p ∈ S, p) ≡ 1 [MOD 36] := by decide
  have hSprod : ∏ p ∈ S, p = 1729 := by decide
  have hScarm : (∏ p ∈ S, p).IsCarmichael :=
    erdos_step5_isCarmichael (by decide : 0 < 36) hSsub hScard hSmod
  have hPcard : 3 ≤ (erdosPrimePool 36).card := by rw [hP]; decide
  have hTsub : T ⊆ erdosPrimePool 36 := by rw [hP]; decide
  have hTcard2 : 2 ≤ T.card := by decide
  have hTcard_half : T.card ≤ ((erdosPrimePool 36).card - 1) / 2 := by rw [hP]; decide
  have hTmod : (∏ p ∈ T, p) ≡ (∏ p ∈ erdosPrimePool 36, p) [MOD 36] := by rw [hP]; decide
  have hstep8 := erdos_step8_isCarmichael_of_half_bound (by decide : 0 < 36) hPcard hTsub
    hTcard_half hTmod
  have hdiv1729 : (∏ p ∈ erdosPrimePool 36, p) / (∏ p ∈ T, p) = 1729 := by rw [hP]; decide
  refine ⟨hΛ, hP, ?_, ?_⟩
  · refine ⟨hSsub, hScard, ?_, hSprod, hScarm⟩
    rw [hΛ]
    exact hSmod
  · refine ⟨hTsub, hTcard2, hTcard_half, ?_, hstep8.1, hdiv1729, hstep8.2⟩
    rw [hΛ]
    exact hTmod

/-- Explicit `BA_MSPP` half-set collision witnesses in `(ZMod 36)ˣ` for both Step 5
(`S = {7, 13, 19}`) and Step 8 (`T = {5, 37}`) modulo `36` (Algorithm 4). -/
theorem alg4_baMspp_witness_36 :
    let u : Fin 5 → ℕ := ![5, 7, 13, 19, 37]
    (∀ i, u i ∈ erdosPrimePool 36) ∧
      ∀ hu_cop : ∀ i, Nat.Coprime (u i) 36,
        let g := msppUnitsOfNat u hu_cop
        let B := ∏ p ∈ erdosPrimePool 36, p
        let cB := ZMod.unitOfCoprime B coprime_prod_erdosPrimePool
        (weightLeftSet g {0, 1} 1 ∩ weightRightSet g 1 {2, 3, 4} 2).Nonempty ∧
          (weightLeftSet g {0, 1} 1 ∩ weightRightSet g cB {3, 4} 1).Nonempty := by
  intro u
  have hP : erdosPrimePool 36 = ({5, 7, 13, 19, 37} : Finset ℕ) := by
    rw [erdosPrimePool_def]; decide
  have hu_mem : ∀ i, u i ∈ erdosPrimePool 36 := by
    intro i; rw [hP]; fin_cases i <;> decide
  refine ⟨hu_mem, ?_⟩
  intro hu_cop g B cB
  have hBval : B = 319865 := by dsimp [B]; rw [hP]; decide
  refine ⟨?_, ?_⟩
  · refine ⟨g 1, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact mem_weightLeftSet_iff.mpr ⟨{1}, by decide, by decide, by simp⟩
    · refine mem_weightRightSet_iff.mpr ⟨{2, 3}, by decide, by decide, ?_⟩
      have hinv : (g 2 * g 3)⁻¹ = g 1 := by
        apply mul_right_cancel (b := g 2 * g 3)
        rw [inv_mul_cancel]
        ext
        push_cast
        simp only [g, msppUnitsOfNat_val, u]
        decide
      rw [Finset.prod_pair (by decide), one_mul, hinv]
  · refine ⟨g 0, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact mem_weightLeftSet_iff.mpr ⟨{0}, by decide, by decide, by simp⟩
    · refine mem_weightRightSet_iff.mpr ⟨{4}, by decide, by decide, ?_⟩
      rw [Finset.prod_singleton, mul_inv_eq_iff_eq_mul]
      ext
      push_cast
      dsimp only [cB]
      rw [ZMod.coe_unitOfCoprime, hBval]
      simp only [g, msppUnitsOfNat_val, u]
      decide

end Papers.arxiv_2002_07095
