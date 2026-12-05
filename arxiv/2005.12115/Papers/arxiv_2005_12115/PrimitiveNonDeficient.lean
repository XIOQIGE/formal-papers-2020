module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zelinsky, "Must a Primitive
   Non-Deficient Number Always Have a Small Component?", arXiv:2005.12115v5,
   https://arxiv.org/abs/2005.12115. Original paper copyright (c) 2026 Joshua Zelinsky, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2005_12115.Defs
public import Papers.arxiv_2005_12115.AnalyticBounds

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddPrimeFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive Non-Deficient Component Bounds (`arXiv:2005.12115v5`)

Core results on primitive non-deficient numbers from Joshua Zelinsky's *Must a Primitive
Non-Deficient Number Always Have a Small Component?* (`arXiv:2005.12115v5`,
`namespace Papers.arxiv_2005_12115`):
* **Lemma 3**: characterization of primitive non-deficient integers $2^a p$ ($p$ odd prime) via
  $2^a < p \le 2^{a+1} - 1$, and deficiency of all odd integers with exactly two distinct prime
  factors;
* **Proposition 6**: every even primitive non-deficient integer satisfies $2^{a+1} < R(n)$ (and
  hence `SatisfiesRadicalInequality`), together with the Fermat-prime tightness identity
  $2^{a+1} = R(2^a p) - 2$;
* **Lemma 4**: every odd primitive non-deficient integer with $k = 3$ or $k = 4$ distinct prime
  factors satisfies $p_i^{a_i+1} < 2 R(n)$ for some $i$;
* **Theorem 2** (headline, Equation (1)): every primitive non-deficient integer satisfies
  $p_i^{a_i+1} < 2 k R(n)$ for some component $p_i^{a_i} \parallel n$ (canonical and indexed
  prime-power forms).

## Main declarations

- `Papers.arxiv_2005_12115.primitiveNonDeficient_two_pow_mul_prime_iff`,
  `Papers.arxiv_2005_12115.primitiveNonDeficient_two_pow_mul_prime_iff_nat`,
  `Papers.arxiv_2005_12115.deficient_of_odd_of_card_primeFactors_eq_two`,
  `Papers.arxiv_2005_12115.deficient_of_odd_of_card_primeFactors_le_two`.
- `Papers.arxiv_2005_12115.two_pow_succ_lt_radical_of_even_primitiveNonDeficient`,
  `Papers.arxiv_2005_12115.even_primitiveNonDeficient_satisfiesRadicalInequality`,
  `Papers.arxiv_2005_12115.fermat_prime_two_pow_succ_eq_radical_sub_two`.
- Lemma 4 declarations:
  `exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_three`,
  `exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_four`,
  `exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_three_or_four`
  (and `_indexed`).
- Theorem 2 declarations:
  `exists_prime_pow_lt_two_mul_card_mul_radical_of_primitiveNonDeficient` (and `_indexed`).

## Source correspondence (`main.tex`)

- Lemma 3 (`main.tex:147-149`): `primitiveNonDeficient_two_pow_mul_prime_iff`,
  `primitiveNonDeficient_two_pow_mul_prime_iff_nat`,
  `deficient_of_odd_of_card_primeFactors_eq_two`, `deficient_of_odd_of_card_primeFactors_le_two`.
- Lemma 4 (`main.tex:152-158`):
  `exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_three_or_four`
  (and `_indexed`).
- Proposition 6 (`main.tex:194-197`) and Section 3 Fermat-prime remark (`main.tex:289`):
  `two_pow_succ_lt_radical_of_even_primitiveNonDeficient`,
  `even_primitiveNonDeficient_satisfiesRadicalInequality`,
  `fermat_prime_two_pow_succ_eq_radical_sub_two`.
- Theorem 2 / Equation (1) (`main.tex:109-111`, proof `main.tex:263-284`):
  `exists_prime_pow_lt_two_mul_card_mul_radical_of_primitiveNonDeficient` (and `_indexed`).
-/

public section

namespace Papers.arxiv_2005_12115

open Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.sigma

section PrivateHelpers

private lemma coprime_two_of_odd {q : ℕ} (hq : Odd q) : (2 : ℕ).Coprime q :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ ↦ by rcases hq with ⟨k, rfl⟩; omega

private lemma sigma_one_two_pow (m : ℕ) : σ 1 (2 ^ m) = 2 ^ (m + 1) - 1 := by
  simpa using Nat.mul_pred_sigma_one_prime_pow Nat.prime_two m

private lemma sigma_one_prime_eq {q : ℕ} (hq : q.Prime) : σ 1 q = q + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, hq.divisors, Finset.sum_pair hq.ne_one.symm]; ring

private lemma two_pow_succ_le_of_two_pow_mul_prime_deficient {a p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hdef : (2 ^ a * p).Deficient) : 2 ^ (a + 1) ≤ p := by
  have hlt := Nat.deficient_iff_sigma_one_lt_two_mul.mp hdef
  rw [((coprime_two_of_odd hp_odd).pow_left a).sigma_one_mul,
    sigma_one_two_pow, sigma_one_prime_eq hp] at hlt
  zify [Nat.one_le_pow (a + 1) 2 (by decide)] at hlt
  nlinarith [pow_succ' (2 : ℤ) a]

private lemma prod_two_le_radical_of_mem {n p q : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q) : p * q ≤ radical n := by
  have hdvd : p * q ∣ radical n := by
    rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_pair hne (f := fun x ↦ x)]
    exact Finset.prod_dvd_prod_of_subset {p, q} n.primeFactors (fun x ↦ x) fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  exact Nat.le_of_dvd (Nat.radical_pos n) hdvd

private lemma not_primitiveNonDeficient_of_proper_dvd_two_le_abundancy {n d : ℕ}
    (hprim : n.PrimitiveNonDeficient) (hdvd : d ∣ n) (hlt : d < n) (hd_pos : 0 < d)
    (hd_nd : 2 ≤ d.abundancyIndex) : False := by
  have hdef := hprim.deficient_of_mem_properDivisors (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
  have hlt2 := (Nat.deficient_iff_abundancyIndex_lt_two hd_pos).mp hdef
  linarith

private lemma abundancyIndex_mul_three {a b c : ℕ} (hab : a.Coprime b)
    (hac : a.Coprime c) (hbc : b.Coprime c) :
    (a * b * c).abundancyIndex = a.abundancyIndex * b.abundancyIndex * c.abundancyIndex := by
  rw [(hac.mul_left hbc).abundancyIndex_mul, hab.abundancyIndex_mul]

private lemma two_le_abundancyIndex_945 : 2 ≤ (3 ^ 3 * 5 ^ 1 * 7 ^ 1).abundancyIndex := by
  rw [abundancyIndex_mul_three (by decide) (by decide) (by decide),
    Nat.prime_three.abundancyIndex_pow_eq_sub_div 3,
    (by decide : Nat.Prime 5).abundancyIndex_pow_eq_sub_div 1,
    (by decide : Nat.Prime 7).abundancyIndex_pow_eq_sub_div 1]
  norm_num

private lemma two_le_abundancyIndex_7425 : 2 ≤ (3 ^ 3 * 5 ^ 2 * 11 ^ 1).abundancyIndex := by
  rw [abundancyIndex_mul_three (by decide) (by decide) (by decide),
    Nat.prime_three.abundancyIndex_pow_eq_sub_div 3,
    (by decide : Nat.Prime 5).abundancyIndex_pow_eq_sub_div 2,
    (by decide : Nat.Prime 11).abundancyIndex_pow_eq_sub_div 1]
  norm_num

private lemma two_le_abundancyIndex_570375 : 2 ≤ (3 ^ 3 * 5 ^ 3 * 13 ^ 2).abundancyIndex := by
  rw [abundancyIndex_mul_three (by decide) (by decide) (by decide),
    Nat.prime_three.abundancyIndex_pow_eq_sub_div 3,
    (by decide : Nat.Prime 5).abundancyIndex_pow_eq_sub_div 3,
    (by decide : Nat.Prime 13).abundancyIndex_pow_eq_sub_div 2]
  norm_num

private lemma two_le_abundancyIndex_371319 :
    2 ≤ (3 ^ 7 * 7 ^ 4 * 13 ^ 3 * 19 ^ 2).abundancyIndex := by
  have h1 : (3 ^ 7 * 7 ^ 4 * 13 ^ 3).Coprime (19 ^ 2) := by decide
  rw [h1.abundancyIndex_mul, abundancyIndex_mul_three (by decide) (by decide) (by decide),
    Nat.prime_three.abundancyIndex_pow_eq_sub_div 7,
    (by decide : Nat.Prime 7).abundancyIndex_pow_eq_sub_div 4,
    (by decide : Nat.Prime 13).abundancyIndex_pow_eq_sub_div 3,
    (by decide : Nat.Prime 19).abundancyIndex_pow_eq_sub_div 2]
  norm_num

private lemma not_prime_of_mul {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a * b = n) :
    ¬ n.Prime := fun hp ↦ by
  rcases hp.eq_one_or_self_of_dvd a ⟨b, h.symm⟩ with h1 | h2 <;> nlinarith

private lemma prime_gt_ge_of_bounds {p a b : ℕ} (hp : p.Prime) (hlt : a < p)
    (hcomp : ∀ m < b, a < m → ¬ m.Prime) : b ≤ p := by
  by_contra! hpb
  exact hcomp p hpb hlt hp

end PrivateHelpers

section Lemma3AndProposition6

/-- **Lemma 3, Part 1** (strict-upper form): for an odd prime $p$, $2^a p$ is primitive
non-deficient if and only if $p < 2^{a+1}$ and $2^a < p$. -/
theorem primitiveNonDeficient_two_pow_mul_prime_iff_nat {a p : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) :
    (2 ^ a * p).PrimitiveNonDeficient ↔ p < 2 ^ (a + 1) ∧ 2 ^ a < p := by
  constructor
  · intro hprim
    have ha_ne : a ≠ 0 := by
      rintro rfl; have hcard := hprim.two_le_card_primeFactors
      simp only [pow_zero, one_mul, hp.primeFactors, Finset.card_singleton] at hcard; omega
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha_ne
    have hnot_def := hprim.not_deficient
    rw [Nat.deficient_iff_sigma_one_lt_two_mul, not_lt,
      ((coprime_two_of_odd hp_odd).pow_left a).sigma_one_mul, sigma_one_two_pow,
      sigma_one_prime_eq hp] at hnot_def
    have hp_lt : p < 2 ^ (a + 1) := by
      zify [Nat.one_le_pow (a + 1) 2 (by decide)] at hnot_def
      nlinarith [pow_succ' (2 : ℤ) a]
    have h2_mem : 2 ∈ (2 ^ a * p).primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ha_ne) p, hprim.ne_zero⟩
    have hdiv_def := (Nat.primitiveNonDeficient_iff_div_primeFactors.mp hprim).2 2 h2_mem
    have hdiv_eq : (2 ^ a * p) / 2 = 2 ^ (a - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ', mul_assoc]
      exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)
    have h2a_le : 2 ^ a ≤ p := by
      rw [hdiv_eq] at hdiv_def
      simpa [Nat.sub_add_cancel ha1] using
        two_pow_succ_le_of_two_pow_mul_prime_deficient hp hp_odd hdiv_def
    have h2a_ne : 2 ^ a ≠ p := fun heq ↦
      (Nat.not_odd_iff_even.mpr (heq ▸ even_two.pow_of_ne_zero ha_ne)) hp_odd
    exact ⟨hp_lt, lt_of_le_of_ne h2a_le h2a_ne⟩
  · rintro ⟨hp_lt, h2a_lt⟩
    have ha_ne : a ≠ 0 := by rintro rfl; have := hp.two_le; omega
    exact Nat.primitiveNonDeficient_two_pow_mul_prime (Nat.pos_of_ne_zero ha_ne) hp h2a_lt hp_lt

/-- **Lemma 3, Part 1** (verbatim manuscript form): for an odd prime $p$, $2^a p$ is primitive
non-deficient if and only if $2^a < p \le 2^{a+1} - 1$. -/
theorem primitiveNonDeficient_two_pow_mul_prime_iff {a p : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) :
    (2 ^ a * p).PrimitiveNonDeficient ↔ 2 ^ a < p ∧ p ≤ 2 ^ (a + 1) - 1 := by
  rw [primitiveNonDeficient_two_pow_mul_prime_iff_nat hp hp_odd]
  have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow (a + 1) 2 (by decide)
  omega

/-- **Lemma 3, Part 2**: every odd integer with at most two distinct prime divisors (and $n > 0$)
is deficient. -/
theorem deficient_of_odd_of_card_primeFactors_le_two {n : ℕ} (hn : 0 < n) (hOdd : Odd n)
    (hcard : n.primeFactors.card ≤ 2) : n.Deficient := by
  by_contra hnd
  have hI : 2 ≤ n.abundancyIndex := (Nat.not_deficient_iff_two_le_abundancyIndex hn).mp hnd
  have h3 := Nat.three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex hOdd hI
  omega

/-- **Lemma 3, Part 2** (exact two-prime-factor form): every odd integer with exactly two
distinct prime divisors is deficient. -/
theorem deficient_of_odd_of_card_primeFactors_eq_two {n : ℕ} (hOdd : Odd n)
    (hcard : n.primeFactors.card = 2) : n.Deficient := by
  have hn : 0 < n := by
    by_contra! h0
    have : n = 0 := by omega
    subst this; simp at hcard
  exact deficient_of_odd_of_card_primeFactors_le_two hn hOdd hcard.le

/-- **Proposition 6**: if $n$ is an even primitive non-deficient number with $2^a \parallel n$,
then $2^{a+1} < R(n)$. -/
theorem two_pow_succ_lt_radical_of_even_primitiveNonDeficient {n : ℕ}
    (hn : n.PrimitiveNonDeficient) (hEven : Even n) :
    2 ^ (n.factorization 2 + 1) < radical n := by
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, even_iff_two_dvd.mp hEven, hn.ne_zero⟩
  have hcard2 := hn.two_le_card_primeFactors
  obtain ⟨p, hp_er⟩ : (n.primeFactors.erase 2).Nonempty := by
    have := Finset.card_erase_of_mem h2_mem; exact Finset.card_pos.mp (by omega)
  have hp_ne := (Finset.mem_erase.mp hp_er).1; have hp_mem := (Finset.mem_erase.mp hp_er).2
  have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hp_pr.eq_two_or_odd.resolve_left hp_ne |> Nat.odd_iff.mpr
  set a : ℕ := n.factorization 2
  have hdvd : 2 ^ a * p ∣ n := ((coprime_two_of_odd hp_odd).pow_left a).mul_dvd_of_dvd_of_dvd
    ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne_zero).mpr le_rfl)
    (Nat.dvd_of_mem_primeFactors hp_mem)
  have h2a_lt_p : 2 ^ a < p := by
    by_cases heq : 2 ^ a * p = n
    · exact ((primitiveNonDeficient_two_pow_mul_prime_iff_nat hp_pr hp_odd).mp (heq ▸ hn)).2
    · have hprop : 2 ^ a * p ∈ n.properDivisors := Nat.mem_properDivisors.mpr
        ⟨hdvd, lt_of_le_of_ne (Nat.le_of_dvd hn.pos hdvd) heq⟩
      have hle := two_pow_succ_le_of_two_pow_mul_prime_deficient hp_pr hp_odd
        (hn.deficient_of_mem_properDivisors hprop)
      exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self a)) hle
  have h2p_le := prod_two_le_radical_of_mem h2_mem hp_mem hp_ne.symm
  have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
  omega

/-- **Proposition 6** (radical-inequality corollary): every even primitive non-deficient number
satisfies `SatisfiesRadicalInequality` ($p^{a+1} < 2 R(n)$). -/
theorem even_primitiveNonDeficient_satisfiesRadicalInequality {n : ℕ}
    (hn : n.PrimitiveNonDeficient) (hEven : Even n) :
    SatisfiesRadicalInequality n := by
  rw [satisfiesRadicalInequality_iff_primeFactors]
  refine ⟨hn.pos, 2, Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, even_iff_two_dvd.mp hEven, hn.ne_zero⟩, ?_⟩
  have hlt := two_pow_succ_lt_radical_of_even_primitiveNonDeficient hn hEven
  have hR_pos : 0 < radical n := Nat.radical_pos n
  omega

/-- Section 3 Fermat-prime sharpness identity: if $p = 2^a + 1$ is a Fermat prime with $a \ge 1$,
then $2^a p$ is primitive non-deficient and $2^{a+1} = R(2^a p) - 2$. -/
theorem fermat_prime_two_pow_succ_eq_radical_sub_two {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hfermat : p = 2 ^ a + 1) :
    (2 ^ a * p).PrimitiveNonDeficient ∧ 2 ^ (a + 1) = radical (2 ^ a * p) - 2 := by
  have hp_odd : Odd p := by
    rw [hfermat, ← Nat.sub_add_cancel ha, pow_succ']; exact ⟨2 ^ (a - 1), by ring⟩
  have h2a_ge2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have hprim : (2 ^ a * p).PrimitiveNonDeficient := by
    rw [primitiveNonDeficient_two_pow_mul_prime_iff_nat hp hp_odd]
    rw [hfermat, pow_succ']; omega
  have hp_ne2 : p ≠ 2 := by rw [hfermat]; omega
  have hpf : (2 ^ a * p).primeFactors = {2, p} := by
    rw [Nat.primeFactors_mul (pow_ne_zero a (by decide)) hp.ne_zero,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two, hp.primeFactors]
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  have hrad : radical (2 ^ a * p) = 2 * p := by
    rw [Nat.radical_eq_prod_primeFactors, hpf, Finset.prod_pair hp_ne2.symm]
  refine ⟨hprim, ?_⟩
  rw [hrad, hfermat, pow_succ']
  omega

end Lemma3AndProposition6

section Lemma4SmallK

private lemma prod_three_eq_of_card_three {n : ℕ} (hn : n ≠ 0) (hk : n.primeFactors.card = 3) :
    ∃ p₁ p₂ p₃ a₁ a₂ a₃ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ < p₂ ∧ p₂ < p₃ ∧
      1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧
      n = p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃ ∧
      radical n = p₁ * p₂ * p₃ ∧
      n.primeFactors = {p₁, p₂, p₃} ∧
      n.factorization p₁ = a₁ ∧ n.factorization p₂ = a₂ ∧ n.factorization p₃ = a₃ := by
  obtain ⟨p, a, hp, hmono, ha, hn_eq⟩ := exists_strictMono_prime_pow_prod hn
  let e : Fin 3 ≃ Fin n.primeFactors.card := finCongr hk.symm
  let q : Fin 3 → ℕ := fun i ↦ p (e i)
  let b : Fin 3 → ℕ := fun i ↦ a (e i)
  have hq : ∀ i, (q i).Prime := fun i ↦ hp (e i)
  have hq_mono : StrictMono q := fun i j hij ↦ hmono (by simpa [e] using hij)
  have hb : ∀ i, 1 ≤ b i := fun i ↦ ha (e i)
  have hn_prod : n = ∏ i : Fin 3, q i ^ b i := by
    rw [hn_eq]; exact (Equiv.prod_comp e (fun i ↦ p i ^ a i)).symm
  have hrad : radical n = ∏ i : Fin 3, q i := by
    rw [hn_prod, radical_prod_prime_pow hq hq_mono.injective hb]
  have hpf : n.primeFactors = Finset.univ.image q := by
    rw [hn_prod, primeFactors_prod_prime_pow hq hb]
  have hfac : ∀ i : Fin 3, n.factorization (q i) = b i := fun i ↦ by
    rw [hn_prod, factorization_prod_prime_pow_apply hq hq_mono.injective i]
  refine ⟨q 0, q 1, q 2, b 0, b 1, b 2, hq 0, hq 1, hq 2,
    hq_mono (by decide), hq_mono (by decide), hb 0, hb 1, hb 2, ?_, ?_, ?_,
    hfac 0, hfac 1, hfac 2⟩
  · rw [hn_prod, Fin.prod_univ_three]
  · rw [hrad, Fin.prod_univ_three]
  · rw [hpf]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- **Lemma 4 ($k = 3$ case)**: every odd primitive non-deficient number with exactly $3$ distinct
prime factors satisfies $p_i^{a_i+1} < 2 R(n)$ for some $i$. -/
theorem exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_three {n : ℕ}
    (hOdd : Odd n) (hn : n.PrimitiveNonDeficient) (hk : n.primeFactors.card = 3) :
    ∃ p ∈ n.primeFactors, p ^ (n.factorization p + 1) < 2 * radical n := by
  obtain ⟨p₁, p₂, p₃, a₁, a₂, a₃, hp₁, hp₂, hp₃, h12, h23, ha₁, ha₂, ha₃,
    hn_eq, hrad, hpf, hfac₁, hfac₂, hfac₃⟩ := prod_three_eq_of_card_three hn.ne_zero hk
  have hp1_mem : p₁ ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_insert_self _ _
  have hp1_ge3 : 3 ≤ p₁ :=
    (Nat.odd_and_three_le_of_odd_of_mem_primeFactors hOdd hp1_mem).2
  have hH_gt : 2 < n.abundancyEulerProd :=
    Nat.two_lt_abundancyEulerProd_of_two_le_abundancyIndex hn.two_le_abundancyIndex
  have hH_eq : n.abundancyEulerProd =
      ((p₁ : ℝ) / ((p₁ : ℝ) - 1)) * ((p₂ : ℝ) / ((p₂ : ℝ) - 1)) * ((p₃ : ℝ) / ((p₃ : ℝ) - 1)) := by
    rw [Nat.abundancyEulerProd_def, hpf,
      Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega)]; ring
  have hp1_eq3 : p₁ = 3 := by
    by_contra! hne
    have h5 : 5 ≤ p₁ := by
      have hodd1 := (Nat.odd_and_three_le_of_odd_of_mem_primeFactors hOdd hp1_mem).1
      rcases hodd1 with ⟨t, ht⟩; omega
    have h7 : 7 ≤ p₂ := prime_gt_ge_of_bounds hp₂ (by omega : 5 < p₂) (by decide)
    have h11 : 11 ≤ p₃ := prime_gt_ge_of_bounds hp₃ (by omega : 7 < p₃) (by decide)
    have hle1 := Nat.nat_div_pred_le (by decide : 2 ≤ 5) h5
    have hle2 := Nat.nat_div_pred_le (by decide : 2 ≤ 7) h7
    have hle3 := Nat.nat_div_pred_le (by decide : 2 ≤ 11) h11
    have hnn1 : 0 ≤ (p₁ : ℝ) / ((p₁ : ℝ) - 1) := by
      have : (5 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast h5
      exact div_nonneg (by linarith) (by linarith)
    have hnn2 : 0 ≤ (p₂ : ℝ) / ((p₂ : ℝ) - 1) := by
      have : (7 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast h7
      exact div_nonneg (by linarith) (by linarith)
    have hnn3 : 0 ≤ (p₃ : ℝ) / ((p₃ : ℝ) - 1) := by
      have : (11 : ℝ) ≤ (p₃ : ℝ) := by exact_mod_cast h11
      exact div_nonneg (by linarith) (by linarith)
    have hprod : ((p₁ : ℝ) / ((p₁ : ℝ) - 1)) * ((p₂ : ℝ) / ((p₂ : ℝ) - 1)) *
        ((p₃ : ℝ) / ((p₃ : ℝ) - 1)) ≤ (5 / 4 : ℝ) * (7 / 6) * (11 / 10) := by
      have h12' := mul_le_mul hle1 hle2 hnn2 (by norm_num)
      exact (mul_le_mul h12' hle3 hnn3 (by norm_num)).trans_eq (by norm_num)
    rw [hH_eq] at hH_gt; linarith
  subst hp1_eq3
  have hp2_eq5 : p₂ = 5 := by
    by_contra! hne
    have h5lt : 5 < p₂ := by
      by_contra! hle
      have h4 : p₂ = 4 := by omega
      subst h4; exact absurd hp₂ (by decide)
    have h7 : 7 ≤ p₂ := prime_gt_ge_of_bounds hp₂ h5lt (by decide)
    have h11 : 11 ≤ p₃ := prime_gt_ge_of_bounds hp₃ (by omega : 7 < p₃) (by decide)
    have hle2 := Nat.nat_div_pred_le (by decide : 2 ≤ 7) h7
    have hle3 := Nat.nat_div_pred_le (by decide : 2 ≤ 11) h11
    have hnn2 : 0 ≤ (p₂ : ℝ) / ((p₂ : ℝ) - 1) := by
      have : (7 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast h7
      exact div_nonneg (by linarith) (by linarith)
    have hnn3 : 0 ≤ (p₃ : ℝ) / ((p₃ : ℝ) - 1) := by
      have : (11 : ℝ) ≤ (p₃ : ℝ) := by exact_mod_cast h11
      exact div_nonneg (by linarith) (by linarith)
    have hprod : ((3 : ℝ) / ((3 : ℝ) - 1)) * ((p₂ : ℝ) / ((p₂ : ℝ) - 1)) *
        ((p₃ : ℝ) / ((p₃ : ℝ) - 1)) ≤ (3 / 2 : ℝ) * (7 / 6) * (11 / 10) := by
      have h12' := mul_le_mul (le_refl ((3 : ℝ) / ((3 : ℝ) - 1))) hle2 hnn2 (by norm_num)
      exact (mul_le_mul h12' hle3 hnn3 (by norm_num)).trans_eq (by norm_num)
    rw [hH_eq] at hH_gt; linarith
  subst hp2_eq5
  have hp3_lt16 : p₃ < 16 := by
    rw [hH_eq] at hH_gt
    have hp3_r : (7 : ℝ) ≤ (p₃ : ℝ) := by
      exact_mod_cast prime_gt_ge_of_bounds hp₃ (by omega : 5 < p₃) (by decide)
    have hmul : (2 : ℝ) < (15 / 8 : ℝ) * ((p₃ : ℝ) / ((p₃ : ℝ) - 1)) := by linarith
    rw [mul_div_assoc', lt_div_iff₀ (by linarith)] at hmul
    have : (p₃ : ℝ) < 16 := by linarith
    exact_mod_cast this
  by_contra! hall
  have h1 := hall 3 (by rw [hpf]; simp); rw [hfac₁, hrad] at h1
  have h2 := hall 5 (by rw [hpf]; simp); rw [hfac₂, hrad] at h2
  have h3 := hall p₃ (by rw [hpf]; simp); rw [hfac₃, hrad] at h3
  interval_cases p₃
  · exact absurd hp₃ (by decide)
  · have ha1_ge : 4 ≤ a₁ := by
      by_contra! hlt
      have : 3 ^ (a₁ + 1) ≤ 3 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ha2_ge : 3 ≤ a₂ := by
      by_contra! hlt
      have : 5 ^ (a₂ + 1) ≤ 5 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ha3_ge : 2 ≤ a₃ := by
      by_contra! hlt
      have : 7 ^ (a₃ + 1) ≤ 7 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdvd : 3 ^ 3 * 5 ^ 1 * 7 ^ 1 ∣ n := by
      rw [hn_eq]
      exact mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 (by omega)) (Nat.pow_dvd_pow 5 (by omega)))
        (Nat.pow_dvd_pow 7 (by omega))
    have hlt : 3 ^ 3 * 5 ^ 1 * 7 ^ 1 < n := by
      rw [hn_eq]
      have h3lt : 3 ^ 3 < 3 ^ a₁ := Nat.pow_lt_pow_right (by decide) (by omega)
      have h5le : 5 ^ 1 ≤ 5 ^ a₂ := Nat.pow_le_pow_right (by decide) (by omega)
      have h7le : 7 ^ 1 ≤ 7 ^ a₃ := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul1 : 3 ^ 3 * 5 ^ 1 < 3 ^ a₁ * 5 ^ a₂ :=
        Nat.mul_lt_mul_of_lt_of_le h3lt h5le (pow_pos (by decide) a₂)
      exact Nat.mul_lt_mul_of_lt_of_le hmul1 h7le (pow_pos (by decide) a₃)
    exact not_primitiveNonDeficient_of_proper_dvd_two_le_abundancy hn hdvd hlt (by decide)
      two_le_abundancyIndex_945
  · exact absurd hp₃ (by decide)
  · exact absurd hp₃ (by decide)
  · exact absurd hp₃ (by decide)
  · have ha1_ge : 5 ≤ a₁ := by
      by_contra! hlt
      have : 3 ^ (a₁ + 1) ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ha2_ge : 3 ≤ a₂ := by
      by_contra! hlt
      have : 5 ^ (a₂ + 1) ≤ 5 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ha3_ge : 2 ≤ a₃ := by
      by_contra! hlt
      have : 11 ^ (a₃ + 1) ≤ 11 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdvd : 3 ^ 3 * 5 ^ 2 * 11 ^ 1 ∣ n := by
      rw [hn_eq]
      exact mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 (by omega)) (Nat.pow_dvd_pow 5 (by omega)))
        (Nat.pow_dvd_pow 11 (by omega))
    have hlt : 3 ^ 3 * 5 ^ 2 * 11 ^ 1 < n := by
      rw [hn_eq]
      have h3lt : 3 ^ 3 < 3 ^ a₁ := Nat.pow_lt_pow_right (by decide) (by omega)
      have h5le : 5 ^ 2 ≤ 5 ^ a₂ := Nat.pow_le_pow_right (by decide) (by omega)
      have h11le : 11 ^ 1 ≤ 11 ^ a₃ := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul1 : 3 ^ 3 * 5 ^ 2 < 3 ^ a₁ * 5 ^ a₂ :=
        Nat.mul_lt_mul_of_lt_of_le h3lt h5le (pow_pos (by decide) a₂)
      exact Nat.mul_lt_mul_of_lt_of_le hmul1 h11le (pow_pos (by decide) a₃)
    exact not_primitiveNonDeficient_of_proper_dvd_two_le_abundancy hn hdvd hlt (by decide)
      two_le_abundancyIndex_7425
  · exact absurd hp₃ (by decide)
  · have ha1_ge : 5 ≤ a₁ := by
      by_contra! hlt
      have : 3 ^ (a₁ + 1) ≤ 3 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ha2_ge : 3 ≤ a₂ := by
      by_contra! hlt
      have : 5 ^ (a₂ + 1) ≤ 5 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ha3_ge : 2 ≤ a₃ := by
      by_contra! hlt
      have : 13 ^ (a₃ + 1) ≤ 13 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdvd : 3 ^ 3 * 5 ^ 3 * 13 ^ 2 ∣ n := by
      rw [hn_eq]
      exact mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 (by omega)) (Nat.pow_dvd_pow 5 (by omega)))
        (Nat.pow_dvd_pow 13 (by omega))
    have hlt : 3 ^ 3 * 5 ^ 3 * 13 ^ 2 < n := by
      rw [hn_eq]
      have h3lt : 3 ^ 3 < 3 ^ a₁ := Nat.pow_lt_pow_right (by decide) (by omega)
      have h5le : 5 ^ 3 ≤ 5 ^ a₂ := Nat.pow_le_pow_right (by decide) (by omega)
      have h13le : 13 ^ 2 ≤ 13 ^ a₃ := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul1 : 3 ^ 3 * 5 ^ 3 < 3 ^ a₁ * 5 ^ a₂ :=
        Nat.mul_lt_mul_of_lt_of_le h3lt h5le (pow_pos (by decide) a₂)
      exact Nat.mul_lt_mul_of_lt_of_le hmul1 h13le (pow_pos (by decide) a₃)
    exact not_primitiveNonDeficient_of_proper_dvd_two_le_abundancy hn hdvd hlt (by decide)
      two_le_abundancyIndex_570375
  · exact absurd hp₃ (by decide)
  · exact absurd hp₃ (by decide)

private lemma prod_four_eq_of_card_four {n : ℕ} (hn : n ≠ 0) (hk : n.primeFactors.card = 4) :
    ∃ p₁ p₂ p₃ p₄ a₁ a₂ a₃ a₄ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧
      p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ ∧
      1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧ 1 ≤ a₄ ∧
      n = p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃ * p₄ ^ a₄ ∧
      radical n = p₁ * p₂ * p₃ * p₄ ∧
      n.minFac = p₁ ∧
      n.primeFactors = {p₁, p₂, p₃, p₄} ∧
      n.factorization p₁ = a₁ ∧ n.factorization p₂ = a₂ ∧
      n.factorization p₃ = a₃ ∧ n.factorization p₄ = a₄ := by
  obtain ⟨p, a, hp, hmono, ha, hn_eq⟩ := exists_strictMono_prime_pow_prod hn
  let e : Fin 4 ≃ Fin n.primeFactors.card := finCongr hk.symm
  let q : Fin 4 → ℕ := fun i ↦ p (e i)
  let b : Fin 4 → ℕ := fun i ↦ a (e i)
  have hq : ∀ i, (q i).Prime := fun i ↦ hp (e i)
  have hq_mono : StrictMono q := fun i j hij ↦ hmono (by simpa [e] using hij)
  have hb : ∀ i, 1 ≤ b i := fun i ↦ ha (e i)
  have hn_prod : n = ∏ i : Fin 4, q i ^ b i := by
    rw [hn_eq]; exact (Equiv.prod_comp e (fun i ↦ p i ^ a i)).symm
  have hrad : radical n = ∏ i : Fin 4, q i := by
    rw [hn_prod, radical_prod_prime_pow hq hq_mono.injective hb]
  have hmf : n.minFac = q 0 := by
    rw [hn_prod, minFac_prod_prime_pow (by decide : 0 < 4) hq hq_mono hb]; rfl
  have hpf : n.primeFactors = Finset.univ.image q := by
    rw [hn_prod, primeFactors_prod_prime_pow hq hb]
  have hfac : ∀ i : Fin 4, n.factorization (q i) = b i := fun i ↦ by
    rw [hn_prod, factorization_prod_prime_pow_apply hq hq_mono.injective i]
  refine ⟨q 0, q 1, q 2, q 3, b 0, b 1, b 2, b 3, hq 0, hq 1, hq 2, hq 3,
    hq_mono (by decide), hq_mono (by decide), hq_mono (by decide),
    hb 0, hb 1, hb 2, hb 3, ?_, ?_, hmf, ?_, hfac 0, hfac 1, hfac 2, hfac 3⟩
  · rw [hn_prod, Fin.prod_univ_four]
  · rw [hrad, Fin.prod_univ_four]
  · rw [hpf]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

private lemma odd_prime_four_small_excess {p₂ p₃ p₄ : ℕ}
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h12 : 3 < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄)
    (hgt : 2 * (2 * (p₂ - 1) * (p₃ - 1) * (p₄ - 1)) < 3 * p₂ * p₃ * p₄)
    (hlt : 3 * p₂ * p₃ * p₄ - 2 * (2 * (p₂ - 1) * (p₃ - 1) * (p₄ - 1)) < 5) :
    p₂ = 7 ∧ p₃ = 13 ∧ p₄ = 19 := by
  have hp2_lt11 : p₂ < 11 := by
    by_contra! h11
    have h13 : 13 ≤ p₃ := prime_gt_ge_of_bounds hp₃ (by omega : 11 < p₃) (by decide)
    have h17 : 17 ≤ p₄ := prime_gt_ge_of_bounds hp₄ (by omega : 13 < p₄) (by decide)
    have hle2 := Nat.nat_div_pred_le (by decide : 2 ≤ 11) h11
    have hle3 := Nat.nat_div_pred_le (by decide : 2 ≤ 13) h13
    have hle4 := Nat.nat_div_pred_le (by decide : 2 ≤ 17) h17
    have hgt_r : (2 : ℝ) <
        ((3 : ℝ) / 2) * ((p₂ : ℝ) / ((p₂ : ℝ) - 1)) *
        ((p₃ : ℝ) / ((p₃ : ℝ) - 1)) * ((p₄ : ℝ) / ((p₄ : ℝ) - 1)) := by
      have hp2_r : (11 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast h11
      have hp3_r : (13 : ℝ) ≤ (p₃ : ℝ) := by exact_mod_cast h13
      have hp4_r : (17 : ℝ) ≤ (p₄ : ℝ) := by exact_mod_cast h17
      have hcast : (2 : ℝ) * (2 * ((p₂ : ℝ) - 1) * ((p₃ : ℝ) - 1) * ((p₄ : ℝ) - 1)) <
          3 * (p₂ : ℝ) * (p₃ : ℝ) * (p₄ : ℝ) := by
        have : ((2 * (2 * (p₂ - 1) * (p₃ - 1) * (p₄ - 1)) : ℕ) : ℝ) <
            ((3 * p₂ * p₃ * p₄ : ℕ) : ℝ) := Nat.cast_lt.mpr hgt
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_sub (by omega)] at this
        simpa using this
      have hden : 0 < 2 * ((p₂ : ℝ) - 1) * ((p₃ : ℝ) - 1) * ((p₄ : ℝ) - 1) := by
        have h1 : 0 < (p₂ : ℝ) - 1 := by linarith
        have h2 : 0 < (p₃ : ℝ) - 1 := by linarith
        have h3 : 0 < (p₄ : ℝ) - 1 := by linarith
        positivity
      have heq : ((3 : ℝ) / 2) * ((p₂ : ℝ) / ((p₂ : ℝ) - 1)) *
          ((p₃ : ℝ) / ((p₃ : ℝ) - 1)) * ((p₄ : ℝ) / ((p₄ : ℝ) - 1)) =
          3 * (p₂ : ℝ) * (p₃ : ℝ) * (p₄ : ℝ) /
            (2 * ((p₂ : ℝ) - 1) * ((p₃ : ℝ) - 1) * ((p₄ : ℝ) - 1)) := by
        field_simp [show (p₂ : ℝ) - 1 ≠ 0 by linarith, show (p₃ : ℝ) - 1 ≠ 0 by linarith,
          show (p₄ : ℝ) - 1 ≠ 0 by linarith]
      rw [heq, lt_div_iff₀ hden]
      linarith
    have hnn2 : 0 ≤ (p₂ : ℝ) / ((p₂ : ℝ) - 1) := by
      have : (11 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast h11
      exact div_nonneg (by linarith) (by linarith)
    have hnn3 : 0 ≤ (p₃ : ℝ) / ((p₃ : ℝ) - 1) := by
      have : (13 : ℝ) ≤ (p₃ : ℝ) := by exact_mod_cast h13
      exact div_nonneg (by linarith) (by linarith)
    have hnn4 : 0 ≤ (p₄ : ℝ) / ((p₄ : ℝ) - 1) := by
      have : (17 : ℝ) ≤ (p₄ : ℝ) := by exact_mod_cast h17
      exact div_nonneg (by linarith) (by linarith)
    have h12' := mul_le_mul (le_refl (3 / 2 : ℝ)) hle2 hnn2 (by norm_num)
    have h123' := mul_le_mul h12' hle3 hnn3 (by norm_num)
    have h1234' : ((3 : ℝ) / 2) * ((p₂ : ℝ) / ((p₂ : ℝ) - 1)) *
        ((p₃ : ℝ) / ((p₃ : ℝ) - 1)) * ((p₄ : ℝ) / ((p₄ : ℝ) - 1)) ≤ 2431 / 1280 :=
      (mul_le_mul h123' hle4 hnn4 (by norm_num)).trans_eq (by norm_num)
    linarith
  have hp34 : p₃ + 2 ≤ p₄ := by
    have ho3 : Odd p₃ := hp₃.eq_two_or_odd.resolve_left (by omega) |> Nat.odd_iff.mpr
    have ho4 : Odd p₄ := hp₄.eq_two_or_odd.resolve_left (by omega) |> Nat.odd_iff.mpr
    rcases ho3 with ⟨a, rfl⟩; rcases ho4 with ⟨b, rfl⟩; omega
  have hp2_cases : p₂ = 5 ∨ p₂ = 7 := by
    interval_cases p₂ <;> first | left; rfl | right; rfl | exact absurd hp₂ (by decide)
  rcases hp2_cases with rfl | rfl
  · exfalso
    have h17 : 17 ≤ p₃ := by
      by_contra! hle16
      have hge : 5 ≤ 3 * 5 * p₃ * p₄ - 2 * (2 * (5 - 1) * (p₃ - 1) * (p₄ - 1)) := by
        zify [show 1 ≤ p₃ by omega, show 1 ≤ p₄ by omega, hgt.le] at hgt ⊢
        nlinarith
      omega
    have h30 : p₃ ≤ 30 := by
      by_contra! h31
      zify [show 1 ≤ p₃ by omega, show 1 ≤ p₄ by omega] at hgt
      nlinarith
    interval_cases p₃ <;> first
      | exact absurd hp₃ (by decide)
      | omega
      | (have hp4_lo : 251 < p₄ := by omega
         have hp4_hi : p₄ < 256 := by omega
         interval_cases p₄
         · exact not_prime_of_mul (a := 2) (b := 126) (by decide) (by decide) (by norm_num) hp₄
         · exact not_prime_of_mul (a := 11) (b := 23) (by decide) (by decide) (by norm_num) hp₄
         · exact not_prime_of_mul (a := 2) (b := 127) (by decide) (by decide) (by norm_num) hp₄
         · exact not_prime_of_mul (a := 3) (b := 85) (by decide) (by decide) (by norm_num) hp₄)
      | (have hp4_eq : p₄ = 95 := by omega
         subst hp4_eq
         exact not_prime_of_mul (a := 5) (b := 19) (by decide) (by decide) (by norm_num) hp₄)
      | (have hp4_eq : p₄ = 50 := by omega
         subst hp4_eq
         exact not_prime_of_mul (a := 2) (b := 25) (by decide) (by decide) (by norm_num) hp₄)
  · have h11 : 11 ≤ p₃ := prime_gt_ge_of_bounds hp₃ (by omega : 7 < p₃) (by decide)
    have h14 : p₃ ≤ 14 := by
      by_contra! h15
      zify [show 1 ≤ p₃ by omega, show 1 ≤ p₄ by omega] at hgt
      nlinarith
    interval_cases p₃ <;> first
      | exact absurd hp₃ (by decide)
      | omega

/-- **Lemma 4 ($k = 4$ case)**: every odd primitive non-deficient number with exactly $4$ distinct
prime factors satisfies $p_i^{a_i+1} < 2 R(n)$ for some $i$. -/
theorem exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_four {n : ℕ}
    (hOdd : Odd n) (hn : n.PrimitiveNonDeficient) (hk : n.primeFactors.card = 4) :
    ∃ p ∈ n.primeFactors, p ^ (n.factorization p + 1) < 2 * radical n := by
  obtain ⟨p₁, p₂, p₃, p₄, a₁, a₂, a₃, a₄, hp₁, hp₂, hp₃, hp₄, h12, h23, h34,
    ha₁, ha₂, ha₃, ha₄, hn_eq, hrad, hmf, hpf, hfac₁, hfac₂, hfac₃, hfac₄⟩ :=
    prod_four_eq_of_card_four hn.ne_zero hk
  have hp1_mem : p₁ ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_insert_self _ _
  have hp1_ge3 : 3 ≤ p₁ :=
    (Nat.odd_and_three_le_of_odd_of_mem_primeFactors hOdd hp1_mem).2
  have hp1_eq3 : p₁ = 3 := by
    by_contra! hne
    have h5 : 5 ≤ p₁ := by
      have ho1 := (Nat.odd_and_three_le_of_odd_of_mem_primeFactors hOdd hp1_mem).1
      rcases ho1 with ⟨t, ht⟩; omega
    have hgrun := minFac_add_two_le_card_primeFactors_of_not_deficient hn.pos hn.not_deficient
      (by rwa [hmf])
    rw [hmf, hk] at hgrun; omega
  subst hp1_eq3
  set R : ℕ := 3 * p₂ * p₃ * p₄
  set Q : ℕ := 2 * (p₂ - 1) * (p₃ - 1) * (p₄ - 1)
  have hQ_pos : 0 < Q := by
    have h2 : 0 < p₂ - 1 := by omega
    have h3 : 0 < p₃ - 1 := by omega
    have h4 : 0 < p₄ - 1 := by omega
    positivity
  have hH_gt : 2 < n.abundancyEulerProd :=
    Nat.two_lt_abundancyEulerProd_of_two_le_abundancyIndex hn.two_le_abundancyIndex
  have hH_eq : n.abundancyEulerProd = (R : ℝ) / (Q : ℝ) := by
    rw [Nat.abundancyEulerProd_def, hpf,
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_pair (by omega)]
    have hQ_cast : (Q : ℝ) = 2 * ((p₂ : ℝ) - 1) * ((p₃ : ℝ) - 1) * ((p₄ : ℝ) - 1) := by
      dsimp only [Q]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
    have hR_cast : (R : ℝ) = 3 * (p₂ : ℝ) * (p₃ : ℝ) * (p₄ : ℝ) := by
      dsimp only [R]; push_cast; ring
    have hp2_r : (3 : ℝ) < (p₂ : ℝ) := by exact_mod_cast h12
    have hp3_r : (3 : ℝ) < (p₃ : ℝ) := by exact_mod_cast (by omega : 3 < p₃)
    have hp4_r : (3 : ℝ) < (p₄ : ℝ) := by exact_mod_cast (by omega : 3 < p₄)
    rw [hQ_cast, hR_cast]
    push_cast
    field_simp [show (p₂ : ℝ) - 1 ≠ 0 by linarith, show (p₃ : ℝ) - 1 ≠ 0 by linarith,
      show (p₄ : ℝ) - 1 ≠ 0 by linarith]
    ring
  have h2Q_lt_R : 2 * Q < R := by
    rw [hH_eq, lt_div_iff₀ (Nat.cast_pos.mpr hQ_pos)] at hH_gt
    exact_mod_cast hH_gt
  by_cases hex : 5 ≤ R - 2 * Q
  · set α : ℝ := ((R - 2 * Q : ℕ) : ℝ) / (Q : ℝ)
    have hα_pos : 0 < α := div_pos (by exact_mod_cast (by omega : 0 < R - 2 * Q))
      (Nat.cast_pos.mpr hQ_pos)
    have hH_ge : 2 + α ≤ n.abundancyEulerProd := by
      rw [hH_eq]
      dsimp only [α]
      rw [Nat.cast_sub h2Q_lt_R.le]
      have hQ_ne : (Q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hQ_pos).ne'
      have h2Q_cast : ((2 * Q : ℕ) : ℝ) = 2 * (Q : ℝ) := by push_cast; rfl
      rw [h2Q_cast]
      field_simp [hQ_ne]; linarith
    obtain ⟨p, hp_mem, hp_lt⟩ := generalized_puchta_bound hn hα_pos hH_ge
    rw [hk, hmf] at hp_lt
    have hfirst_lt : 2 * ((4 : ℝ) + 2 + 3) / α < 2 * (R : ℝ) := by
      dsimp only [α]
      have hsub_ge5 : (5 : ℝ) ≤ ((R - 2 * Q : ℕ) : ℝ) := by exact_mod_cast hex
      have h2Q_r : 2 * (Q : ℝ) < (R : ℝ) := by exact_mod_cast h2Q_lt_R
      rw [div_div_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    have hR_ge : 1155 ≤ R := by
      have h5 : 5 ≤ p₂ := prime_gt_ge_of_bounds hp₂ (by omega : 3 < p₂) (by decide)
      have h7 : 7 ≤ p₃ := prime_gt_ge_of_bounds hp₃ (by omega : 5 < p₃) (by decide)
      have h11 : 11 ≤ p₄ := prime_gt_ge_of_bounds hp₄ (by omega : 7 < p₄) (by decide)
      dsimp only [R]
      calc 1155 = 3 * 5 * 7 * 11 := by norm_num
        _ ≤ 3 * p₂ * p₃ * p₄ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5) h7) h11
    have hmax_lt : max (2 * ((4 : ℝ) + 2 + 3) / α) ((4 : ℝ) * (4 + 1)) < 2 * (R : ℝ) := by
      refine max_lt hfirst_lt ?_
      have : (1155 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
      linarith
    refine ⟨p, hp_mem, ?_⟩
    rw [hrad]
    have hp_lt_r : ((p ^ (n.factorization p + 1) : ℕ) : ℝ) < ((2 * R : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact hp_lt.trans hmax_lt
    exact Nat.cast_lt.mp hp_lt_r
  · have ⟨hp2_eq, hp3_eq, hp4_eq⟩ := odd_prime_four_small_excess hp₂ hp₃ hp₄ h12 h23 h34
      h2Q_lt_R (by omega)
    subst hp2_eq; subst hp3_eq; subst hp4_eq
    by_contra! hall
    have h1 := hall 3 (by rw [hpf]; simp); rw [hfac₁, hrad] at h1
    have h2 := hall 7 (by rw [hpf]; simp); rw [hfac₂, hrad] at h2
    have h3 := hall 13 (by rw [hpf]; simp); rw [hfac₃, hrad] at h3
    have h4 := hall 19 (by rw [hpf]; simp); rw [hfac₄, hrad] at h4
    have ha1_ge : 8 ≤ a₁ := by
      by_contra! hlt
      have : 3 ^ (a₁ + 1) ≤ 3 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ha2_ge : 4 ≤ a₂ := by
      by_contra! hlt
      have : 7 ^ (a₂ + 1) ≤ 7 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ha3_ge : 3 ≤ a₃ := by
      by_contra! hlt
      have : 13 ^ (a₃ + 1) ≤ 13 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ha4_ge : 3 ≤ a₄ := by
      by_contra! hlt
      have : 19 ^ (a₄ + 1) ≤ 19 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdvd : 3 ^ 7 * 7 ^ 4 * 13 ^ 3 * 19 ^ 2 ∣ n := by
      rw [hn_eq]
      exact mul_dvd_mul
        (mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 (by omega)) (Nat.pow_dvd_pow 7 (by omega)))
          (Nat.pow_dvd_pow 13 (by omega)))
        (Nat.pow_dvd_pow 19 (by omega))
    have hlt : 3 ^ 7 * 7 ^ 4 * 13 ^ 3 * 19 ^ 2 < n := by
      rw [hn_eq]
      have h3lt : 3 ^ 7 < 3 ^ a₁ := Nat.pow_lt_pow_right (by decide) (by omega)
      have h7le : 7 ^ 4 ≤ 7 ^ a₂ := Nat.pow_le_pow_right (by decide) (by omega)
      have h13le : 13 ^ 3 ≤ 13 ^ a₃ := Nat.pow_le_pow_right (by decide) (by omega)
      have h19le : 19 ^ 2 ≤ 19 ^ a₄ := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul1 : 3 ^ 7 * 7 ^ 4 < 3 ^ a₁ * 7 ^ a₂ :=
        Nat.mul_lt_mul_of_lt_of_le h3lt h7le (pow_pos (by decide) a₂)
      have hmul2 : 3 ^ 7 * 7 ^ 4 * 13 ^ 3 < 3 ^ a₁ * 7 ^ a₂ * 13 ^ a₃ :=
        Nat.mul_lt_mul_of_lt_of_le hmul1 h13le (pow_pos (by decide) a₃)
      exact Nat.mul_lt_mul_of_lt_of_le hmul2 h19le (pow_pos (by decide) a₄)
    exact not_primitiveNonDeficient_of_proper_dvd_two_le_abundancy hn hdvd hlt (by positivity)
      two_le_abundancyIndex_371319

/-- **Lemma 4**: every odd primitive non-deficient number with $k = 3$ or $k = 4$ distinct prime
factors satisfies $p_i^{a_i+1} < 2 R(n)$ for some $i$. -/
theorem exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_three_or_four
    {n : ℕ} (hOdd : Odd n) (hn : n.PrimitiveNonDeficient)
    (hk : n.primeFactors.card = 3 ∨ n.primeFactors.card = 4) :
    ∃ p ∈ n.primeFactors, p ^ (n.factorization p + 1) < 2 * radical n :=
  hk.elim
    (exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_three hOdd hn)
    (exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_four hOdd hn)

/-- Indexed prime-power version of **Lemma 4**. -/
theorem
    exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_three_or_four_indexed
    {k : ℕ} {p a : Fin k → ℕ} (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (ha : ∀ i, 1 ≤ a i)
    (hOdd : Odd (∏ i : Fin k, p i ^ a i))
    (hprim : (∏ i : Fin k, p i ^ a i).PrimitiveNonDeficient) (hk : k = 3 ∨ k = 4) :
    ∃ j : Fin k, p j ^ (a j + 1) < 2 * (∏ i : Fin k, p i) := by
  have hk' : (∏ i : Fin k, p i ^ a i).primeFactors.card = 3 ∨
      (∏ i : Fin k, p i ^ a i).primeFactors.card = 4 := by
    rwa [card_primeFactors_prod_prime_pow hp hmono.injective ha]
  obtain ⟨q, hq_mem, hq_lt⟩ :=
    exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_three_or_four
      hOdd hprim hk'
  rw [primeFactors_prod_prime_pow hp ha] at hq_mem
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq_mem
  rw [factorization_prod_prime_pow_apply hp hmono.injective j,
    radical_prod_prime_pow hp hmono.injective ha] at hq_lt
  exact ⟨j, hq_lt⟩

end Lemma4SmallK

section MainTheorem2

/-- **Theorem 2** (headline, Equation (1), canonical form): every primitive non-deficient number
$n$ has a prime factor $p \in n.\mathrm{primeFactors}$ satisfying
$$p^{v_p(n)+1} < 2 \omega(n) R(n).$$ -/
theorem exists_prime_pow_lt_two_mul_card_mul_radical_of_primitiveNonDeficient {n : ℕ}
    (hn : n.PrimitiveNonDeficient) :
    ∃ p ∈ n.primeFactors, p ^ (n.factorization p + 1) < 2 * n.primeFactors.card * radical n := by
  rcases Nat.even_or_odd n with hEven | hOdd
  · have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, even_iff_two_dvd.mp hEven, hn.ne_zero⟩
    have hlt := two_pow_succ_lt_radical_of_even_primitiveNonDeficient hn hEven
    have hk2 := hn.two_le_card_primeFactors
    have hR_pos := Nat.radical_pos n
    exact ⟨2, h2_mem, lt_of_lt_of_le hlt (by nlinarith)⟩
  · have hk3 : 3 ≤ n.primeFactors.card :=
      Nat.three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex hOdd hn.two_le_abundancyIndex
    by_cases hk_le4 : n.primeFactors.card ≤ 4
    · have hk34 : n.primeFactors.card = 3 ∨ n.primeFactors.card = 4 := by omega
      obtain ⟨p, hp_mem, hp_lt⟩ :=
        exists_prime_pow_lt_two_mul_radical_of_odd_primitiveNonDeficient_of_card_three_or_four
          hOdd hn hk34
      have hR_pos := Nat.radical_pos n
      exact ⟨p, hp_mem, lt_of_lt_of_le hp_lt (by nlinarith)⟩
    · have hk5 : 5 ≤ n.primeFactors.card := by omega
      have hH_gt : 2 < n.abundancyEulerProd :=
        Nat.two_lt_abundancyEulerProd_of_two_le_abundancyIndex hn.two_le_abundancyIndex
      have hH_ge : 2 + 2 / ((radical n : ℕ) : ℝ) ≤ n.abundancyEulerProd :=
        (two_mul_one_add_inv_radical_lt_abundancyEulerProd hH_gt).le
      have hR_pos : (0 : ℝ) < ((radical n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.radical_pos n)
      obtain ⟨p, hp_mem, hp_lt⟩ := generalized_puchta_bound hn (by positivity) hH_ge
      have hp1_add2_le : n.minFac + 2 ≤ n.primeFactors.card := by
        have hp1_pr : n.minFac.Prime := Nat.minFac_prime (by have := hn.two_le; omega)
        have hp1_odd : Odd n.minFac :=
          (Nat.odd_and_three_le_of_odd_of_mem_primeFactors hOdd
            (Nat.mem_primeFactors.mpr ⟨hp1_pr, Nat.minFac_dvd n, hn.ne_zero⟩)).1
        have hp1_ge3 : 3 ≤ n.minFac :=
          (Nat.odd_and_three_le_of_odd_of_mem_primeFactors hOdd
            (Nat.mem_primeFactors.mpr ⟨hp1_pr, Nat.minFac_dvd n, hn.ne_zero⟩)).2
        by_cases h3 : n.minFac = 3
        · omega
        · have h5 : 5 ≤ n.minFac := by rcases hp1_odd with ⟨t, ht⟩; omega
          exact minFac_add_two_le_card_primeFactors_of_not_deficient hn.pos hn.not_deficient h5
      set k : ℕ := n.primeFactors.card
      set R : ℕ := radical n
      have h2k_lt_R : 2 * k < R :=
        (two_mul_card_lt_radical_of_two_le_card (by omega)).1
      have hterm1 : 2 * ((k : ℝ) + 2 + (n.minFac : ℝ)) / (2 / (R : ℝ)) ≤
          2 * (k : ℝ) * (R : ℝ) := by
        have hsimp : 2 * ((k : ℝ) + 2 + (n.minFac : ℝ)) / (2 / (R : ℝ)) =
            (R : ℝ) * ((k : ℝ) + 2 + (n.minFac : ℝ)) := by field_simp [hR_pos.ne']
        rw [hsimp]
        have hp1_r : (n.minFac : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hp1_add2_le
        nlinarith
      have hterm2 : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) * (R : ℝ) := by
        have hk_r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
        have h2k_r : 2 * (k : ℝ) < (R : ℝ) := by exact_mod_cast h2k_lt_R
        nlinarith
      have hlt_r : ((p ^ (n.factorization p + 1) : ℕ) : ℝ) < ((2 * k * R : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        exact hp_lt.trans_le (max_le hterm1 hterm2)
      exact ⟨p, hp_mem, Nat.cast_lt.mp hlt_r⟩

/-- **Theorem 2** (headline, Equation (1), indexed prime-power form): if
$n = \prod_{i=1}^k p_i^{a_i}$ with $p_1 < \cdots < p_k$ primes and $a_i \ge 1$ is primitive
non-deficient, then there exists $j$ such that $p_j^{a_j+1} < 2 k \prod_i p_i$. -/
theorem exists_prime_pow_lt_two_mul_card_mul_radical_of_primitiveNonDeficient_indexed
    {k : ℕ} {p a : Fin k → ℕ} (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (ha : ∀ i, 1 ≤ a i)
    (hprim : (∏ i : Fin k, p i ^ a i).PrimitiveNonDeficient) :
    ∃ j : Fin k, p j ^ (a j + 1) < 2 * k * (∏ i : Fin k, p i) := by
  obtain ⟨q, hq_mem, hq_lt⟩ :=
    exists_prime_pow_lt_two_mul_card_mul_radical_of_primitiveNonDeficient hprim
  rw [primeFactors_prod_prime_pow hp ha] at hq_mem
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq_mem
  rw [factorization_prod_prime_pow_apply hp hmono.injective j,
    card_primeFactors_prod_prime_pow hp hmono.injective ha,
    radical_prod_prime_pow hp hmono.injective ha] at hq_lt
  exact ⟨j, hq_lt⟩

end MainTheorem2

end Papers.arxiv_2005_12115
