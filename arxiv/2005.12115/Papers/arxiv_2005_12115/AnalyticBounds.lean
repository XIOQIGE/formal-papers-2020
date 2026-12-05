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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factorization Bridges, Grün's Bound, and Generalized Puchta Lemma (`arXiv:2005.12115v5`)

Indexed prime-power bridges and analytic lemmas for Joshua Zelinsky's *Must a Primitive
Non-Deficient Number Always Have a Small Component?* (`arXiv:2005.12115v5`,
`namespace Papers.arxiv_2005_12115`):
* bidirectional bridges between `n.primeFactors` / `n.factorization` / `n.minFac` /
  `n.greatestPrimeFactor` / `n.abundancyEulerProd` and ordered prime-power products
  $\prod_{i=1}^k p_i^{a_i}$, including equivalence of `TightRadicalBoundConjecture` and
  `TightRadicalBoundConjectureIndexed` (Conjecture 1);
* elementary radical bounds (`two_mul_card_lt_radical_of_two_le_card`,
  `two_mul_one_add_inv_radical_lt_abundancyEulerProd`);
* **Lemma 5** (Grün's bound, Equations (5)–(6)): $\frac{3}{2} p_1 - 2 < k$ for every positive
  non-deficient integer, and $p_1 + 2 \le k$ whenever $p_1 \ge 5$;
* **Lemma 7** (Equation (9)): $1 / (1 - k m) < 1 + (k + 1) m$ for $k \ge 2$ and
  $0 < m < 1 / (k (k + 1))$;
* **Lemma 8**: $h(n) / h(n / p) \le 1 + 1 / p^a$ for every positive integer $n$ and exact
  component $p^a \parallel n$;
* **Lemma 9** (Generalized Puchta / Heath-Brown lemma): if $n$ is primitive non-deficient and
  $H(n) \ge 2 + \alpha$ ($\alpha > 0$), then some prime factor $p \mid n$ satisfies
  $p^{v_p(n)+1} < \max(2 (k + 2 + p_1) / \alpha,\, k (k + 1))$ (generalizing the manuscript by
  omitting the unnecessary $(p_1, k) \ne (3, 3)$ and $\alpha < 1$ restrictions).

## Main declarations

- `Papers.arxiv_2005_12115.primeFactors_prod_prime_pow`,
  `Papers.arxiv_2005_12115.card_primeFactors_prod_prime_pow`,
  `Papers.arxiv_2005_12115.factorization_prod_prime_pow_apply`,
  `Papers.arxiv_2005_12115.radical_prod_prime_pow`,
  `Papers.arxiv_2005_12115.minFac_prod_prime_pow`,
  `Papers.arxiv_2005_12115.greatestPrimeFactor_prod_prime_pow`,
  `Papers.arxiv_2005_12115.abundancyEulerProd_prod_prime_pow`,
  `Papers.arxiv_2005_12115.satisfiesRadicalInequality_prod_prime_pow_iff`,
  `Papers.arxiv_2005_12115.exists_strictMono_prime_pow_prod`,
  `Papers.arxiv_2005_12115.tightRadicalBoundConjecture_iff_indexed`.
- `Papers.arxiv_2005_12115.two_mul_card_lt_radical_of_two_le_card`,
  `Papers.arxiv_2005_12115.two_mul_one_add_inv_radical_lt_abundancyEulerProd`.
- `Papers.arxiv_2005_12115.grun_minFac_bound_of_not_deficient`,
  `Papers.arxiv_2005_12115.grun_minFac_bound_indexed`,
  `Papers.arxiv_2005_12115.minFac_add_two_le_card_primeFactors_of_not_deficient`,
  `Papers.arxiv_2005_12115.minFac_add_two_le_card_primeFactors_indexed`.
- `Papers.arxiv_2005_12115.one_div_one_sub_mul_lt_one_add_succ_mul`.
- `Papers.arxiv_2005_12115.abundancyIndex_div_div_prime_le`,
  `Papers.arxiv_2005_12115.abundancyIndex_div_div_prime_le_of_isExactComponent`.
- `Papers.arxiv_2005_12115.generalized_puchta_bound`,
  `Papers.arxiv_2005_12115.generalized_puchta_bound_indexed`.

## Source correspondence (`main.tex`)

- Conjecture 1 (`main.tex:100-103`): `tightRadicalBoundConjecture_iff_indexed`.
- Lemma 5 / Equations (5)–(6) (`main.tex:162-190`): `grun_minFac_bound_of_not_deficient`,
  `grun_minFac_bound_indexed`, `minFac_add_two_le_card_primeFactors_of_not_deficient`,
  `minFac_add_two_le_card_primeFactors_indexed`.
- Lemma 7 / Equation (9) (`main.tex:201-207`): `one_div_one_sub_mul_lt_one_add_succ_mul`.
- Lemma 8 (`main.tex:210-219`): `abundancyIndex_div_div_prime_le`,
  `abundancyIndex_div_div_prime_le_of_isExactComponent`.
- Lemma 9 (`main.tex:223-261`): `generalized_puchta_bound`, `generalized_puchta_bound_indexed`.
-/

public section

namespace Papers.arxiv_2005_12115

open Finset UniqueFactorizationMonoid

section IndexedFactorizationBridge

private lemma prod_prime_pow_ne_zero {k : ℕ} {p a : Fin k → ℕ} (hp : ∀ i, (p i).Prime) :
    (∏ i : Fin k, p i ^ a i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (a i) (hp i).ne_zero

/-- For distinct primes $p_i$ and exponents $a_i \ge 1$, `primeFactors` of
$\prod_i p_i^{a_i}$ equals the image `Finset.univ.image p`. -/
theorem primeFactors_prod_prime_pow {k : ℕ} {p a : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (ha : ∀ i, 1 ≤ a i) :
    (∏ i : Fin k, p i ^ a i).primeFactors = Finset.univ.image p := by
  have hprod : ∀ s : Finset (Fin k),
      (∏ i ∈ s, p i ^ a i).primeFactors = s.image p := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s his ih =>
      have hi0 : p i ^ a i ≠ 0 := pow_ne_zero (a i) (hp i).ne_zero
      have hs0 : ∏ j ∈ s, p j ^ a j ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero (a j) (hp j).ne_zero
      rw [Finset.prod_cons, Nat.primeFactors_mul hi0 hs0,
        Nat.primeFactors_prime_pow (by have := ha i; omega) (hp i), ih,
        Finset.cons_eq_insert, Finset.image_insert, Finset.insert_eq]
  exact hprod Finset.univ

/-- Cardinality of `primeFactors` for an injective prime-power product equals $k$. -/
theorem card_primeFactors_prod_prime_pow {k : ℕ} {p a : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (ha : ∀ i, 1 ≤ a i) :
    (∏ i : Fin k, p i ^ a i).primeFactors.card = k := by
  rw [primeFactors_prod_prime_pow hp ha, Finset.card_image_of_injective _ hinj,
    Finset.card_fin]

/-- Factorization value at $p_j$ of an injective prime-power product equals $a_j$. -/
theorem factorization_prod_prime_pow_apply {k : ℕ} {p a : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (j : Fin k) :
    (∏ i : Fin k, p i ^ a i).factorization (p j) = a j := by
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin k)), p i ^ a i ≠ 0 :=
    fun i _ ↦ pow_ne_zero (a i) (hp i).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hsum : ∑ i : Fin k, (p i ^ a i).factorization (p j) =
      ∑ i : Fin k, if i = j then a j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hp i).factorization_pow]
    by_cases hij : i = j
    · subst hij; simp
    · have hne_p : p i ≠ p j := fun heq ↦ hij (hinj heq)
      simp [hij, hne_p]
  rw [hsum, Finset.sum_ite_eq' Finset.univ j (fun _ ↦ a j)]
  simp

/-- Radical of an injective prime-power product with $a_i \ge 1$ equals $\prod_i p_i$. -/
theorem radical_prod_prime_pow {k : ℕ} {p a : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (ha : ∀ i, 1 ≤ a i) :
    radical (∏ i : Fin k, p i ^ a i) = ∏ i : Fin k, p i := by
  rw [Nat.radical_eq_prod_primeFactors, primeFactors_prod_prime_pow hp ha,
    Finset.prod_image (fun x _ y _ hxy ↦ hinj hxy)]

/-- Least prime factor `minFac` of an ordered prime-power product equals $p_0$. -/
theorem minFac_prod_prime_pow {k : ℕ} (hk : 0 < k) {p a : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (ha : ∀ i, 1 ≤ a i) :
    (∏ i : Fin k, p i ^ a i).minFac = p ⟨0, hk⟩ := by
  set n := ∏ i : Fin k, p i ^ a i
  have hn0 : n ≠ 0 := prod_prime_pow_ne_zero hp
  have h0_mem : p ⟨0, hk⟩ ∈ n.primeFactors := by
    rw [primeFactors_prod_prime_pow hp ha]
    exact Finset.mem_image_of_mem p (Finset.mem_univ _)
  have hn2 : 2 ≤ n := (hp ⟨0, hk⟩).two_le.trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors h0_mem))
  have hm_mem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, hn0⟩
  rw [primeFactors_prod_prime_pow hp ha] at hm_mem
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm_mem
  have hle1 : n.minFac ≤ p ⟨0, hk⟩ :=
    Nat.minFac_le_of_dvd (hp ⟨0, hk⟩).two_le (Nat.dvd_of_mem_primeFactors h0_mem)
  have hle2 : p ⟨0, hk⟩ ≤ n.minFac :=
    hj ▸ hmono.monotone (Fin.le_def.mpr (Nat.zero_le j.1))
  exact le_antisymm hle1 hle2

/-- Greatest prime factor `greatestPrimeFactor` of an ordered prime-power product equals
$p_{k-1}$. -/
theorem greatestPrimeFactor_prod_prime_pow {k : ℕ} (hk : 0 < k) {p a : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (ha : ∀ i, 1 ≤ a i) :
    (∏ i : Fin k, p i ^ a i).greatestPrimeFactor = p ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
  set n := ∏ i : Fin k, p i ^ a i
  set last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hn0 : n ≠ 0 := prod_prime_pow_ne_zero hp
  have hlast_mem : p last ∈ n.primeFactors := by
    rw [primeFactors_prod_prime_pow hp ha]
    exact Finset.mem_image_of_mem p (Finset.mem_univ last)
  have hn2 : 2 ≤ n := (hp last).two_le.trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hlast_mem))
  rw [Nat.greatestPrimeFactor_eq_iff hn2]
  refine ⟨hlast_mem, fun q hq ↦ ?_⟩
  rw [primeFactors_prod_prime_pow hp ha] at hq
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  exact hmono.monotone (Fin.le_def.mpr (by dsimp only [last]; omega))

/-- Euler product $H(\prod_i p_i^{a_i}) = \prod_i p_i / (p_i - 1)$ for an injective
prime-power product with $a_i \ge 1$. -/
theorem abundancyEulerProd_prod_prime_pow {k : ℕ} {p a : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (ha : ∀ i, 1 ≤ a i) :
    (∏ i : Fin k, p i ^ a i).abundancyEulerProd =
      ∏ i : Fin k, (p i : ℝ) / ((p i : ℝ) - 1) := by
  rw [Nat.abundancyEulerProd_def, primeFactors_prod_prime_pow hp ha,
    Finset.prod_image (fun x _ y _ hxy ↦ hinj hxy)]

/-- `SatisfiesRadicalInequality` for an injective prime-power product $\prod_i p_i^{a_i}$ with
$a_i \ge 1$ holds iff $\exists j,\ p_j^{a_j+1} < 2 \prod_i p_i$. -/
theorem satisfiesRadicalInequality_prod_prime_pow_iff {k : ℕ} {p a : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (ha : ∀ i, 1 ≤ a i) :
    SatisfiesRadicalInequality (∏ i : Fin k, p i ^ a i) ↔
      ∃ j : Fin k, p j ^ (a j + 1) < 2 * (∏ i : Fin k, p i) := by
  have hpos : 0 < ∏ i : Fin k, p i ^ a i := Nat.pos_of_ne_zero (prod_prime_pow_ne_zero hp)
  have hrad : radical (∏ i : Fin k, p i ^ a i) = ∏ i : Fin k, p i :=
    radical_prod_prime_pow hp hinj ha
  have hpf : (∏ i : Fin k, p i ^ a i).primeFactors = Finset.univ.image p :=
    primeFactors_prod_prime_pow hp ha
  rw [satisfiesRadicalInequality_iff_primeFactors, hrad, hpf]
  constructor
  · rintro ⟨_, q, hmem, hlt⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
    rw [factorization_prod_prime_pow_apply hp hinj j] at hlt
    exact ⟨j, hlt⟩
  · rintro ⟨j, hlt⟩
    refine ⟨hpos, p j, Finset.mem_image_of_mem p (Finset.mem_univ j), ?_⟩
    rwa [factorization_prod_prime_pow_apply hp hinj j]

/-- Any nonzero natural number $n$ decomposes as an ordered prime-power product
$n = \prod_{i : \mathrm{Fin}\ \omega(n)} p_i^{a_i}$ with $p_0 < p_1 < \dots$ and $1 \le a_i$. -/
theorem exists_strictMono_prime_pow_prod {n : ℕ} (hn : n ≠ 0) :
    ∃ (p a : Fin n.primeFactors.card → ℕ),
      (∀ i, (p i).Prime) ∧ StrictMono p ∧ (∀ i, 1 ≤ a i) ∧ n = ∏ i, p i ^ a i := by
  let emb := n.primeFactors.orderEmbOfFin rfl
  refine ⟨fun i ↦ emb i, fun i ↦ n.factorization (emb i), ?_, emb.strictMono, ?_, ?_⟩
  · intro i
    exact Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem n.primeFactors rfl i)
  · intro i
    have hmem : emb i ∈ n.factorization.support := by
      rw [Nat.support_factorization]
      exact Finset.orderEmbOfFin_mem n.primeFactors rfl i
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  · have hmap : Finset.univ.map emb.toEmbedding = n.primeFactors := by
      ext q; simp [emb]
    have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    conv_lhs => rw [← hprod, ← hmap, Finset.prod_map]
    rfl

/-- Equivalence between Conjecture 1 (`TightRadicalBoundConjecture`) and its indexed form
`TightRadicalBoundConjectureIndexed`. -/
theorem tightRadicalBoundConjecture_iff_indexed :
    TightRadicalBoundConjecture ↔ TightRadicalBoundConjectureIndexed := by
  rw [tightRadicalBoundConjecture_def, tightRadicalBoundConjectureIndexed_def]
  constructor
  · intro h k p a hp hmono ha hprim
    have hsat := h hprim
    exact (satisfiesRadicalInequality_prod_prime_pow_iff hp hmono.injective ha).mp hsat
  · intro h n hprim
    obtain ⟨p, a, hp, hmono, ha, hn_eq⟩ := exists_strictMono_prime_pow_prod hprim.ne_zero
    have hprim' : (∏ i : Fin n.primeFactors.card, p i ^ a i).PrimitiveNonDeficient := by
      rwa [← hn_eq]
    have hj := h n.primeFactors.card p a hp hmono ha hprim'
    rw [hn_eq]
    exact (satisfiesRadicalInequality_prod_prime_pow_iff hp hmono.injective ha).mpr hj

end IndexedFactorizationBridge

section ElementaryRadicalBounds

private lemma two_mul_card_lt_prod_of_prime {n : ℕ} (hn : 2 ≤ n) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → S.card = n →
      2 * n < ∏ p ∈ S, p ∧ 6 ≤ ∏ p ∈ S, p := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro S hS hcard
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha : 2 ≤ a := (hS a (by simp)).two_le
    have hb : 2 ≤ b := (hS b (by simp)).two_le
    rw [Finset.prod_pair hab]
    have h6 : 6 ≤ a * b := by
      rcases lt_or_gt_of_ne hab with hlt | hlt <;> nlinarith
    exact ⟨by omega, h6⟩
  | succ m hm ih =>
    intro S hS hcard
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hq_ge : 2 ≤ q := (hS q hq).two_le
    have hT_prime : ∀ p ∈ S.erase q, p.Prime := fun p hp ↦ hS p (Finset.mem_of_mem_erase hp)
    have hT_card : (S.erase q).card = m := by
      rw [Finset.card_erase_of_mem hq, hcard]
      omega
    obtain ⟨h1, h2⟩ := ih (S.erase q) hT_prime hT_card
    have hprod : ∏ p ∈ S, p = q * ∏ p ∈ S.erase q, p :=
      (Finset.mul_prod_erase S (fun p ↦ p) hq).symm
    rw [hprod]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Any natural number $n$ with at least two distinct prime factors satisfies
$2 \omega(n) < R(n)$ and $6 \le R(n)$. -/
theorem two_mul_card_lt_radical_of_two_le_card {n : ℕ} (hcard : 2 ≤ n.primeFactors.card) :
    2 * n.primeFactors.card < radical n ∧ 6 ≤ radical n := by
  rw [Nat.radical_eq_prod_primeFactors]
  exact two_mul_card_lt_prod_of_prime hcard n.primeFactors
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) rfl

/-- For $n$ with $2 < H(n)$, we have $H(n) > 2 + 2 / R(n)$. -/
theorem two_mul_one_add_inv_radical_lt_abundancyEulerProd {n : ℕ}
    (hH : 2 < n.abundancyEulerProd) :
    2 + 2 / ((radical n : ℕ) : ℝ) < n.abundancyEulerProd := by
  set P : ℕ := ∏ p ∈ n.primeFactors, p
  set Q : ℕ := ∏ p ∈ n.primeFactors, (p - 1)
  have hP_eq : P = radical n := (Nat.radical_eq_prod_primeFactors).symm
  have hQ_pos : 0 < Q :=
    Finset.prod_pos fun p hp ↦ Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hP_pos : 0 < P := hP_eq ▸ Nat.radical_pos n
  have hH_eq : n.abundancyEulerProd = (P : ℝ) / (Q : ℝ) := by
    rw [Nat.abundancyEulerProd_def, Finset.prod_div_distrib, Finset.prod_natCast]
    congr 1
    have hQ_cast : (Q : ℝ) = ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) := by
      simp only [Q, Nat.cast_prod]
    rw [hQ_cast]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  have hPQ_lt : 2 * Q < P := by
    have hH_r : (2 : ℝ) < (P : ℝ) / (Q : ℝ) := hH_eq ▸ hH
    have hQ_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
    have hmul : (2 : ℝ) * (Q : ℝ) < (P : ℝ) := (lt_div_iff₀ hQ_r).mp hH_r
    exact_mod_cast hmul
  have hH_ge : 2 + 1 / (Q : ℝ) ≤ n.abundancyEulerProd := by
    rw [hH_eq, le_div_iff₀ (Nat.cast_pos.mpr hQ_pos)]
    have hcast : ((2 * Q + 1 : ℕ) : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hPQ_lt
    push_cast at hcast
    have hQ_ne : (Q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hQ_pos).ne'
    calc (2 + 1 / (Q : ℝ)) * (Q : ℝ) = 2 * (Q : ℝ) + 1 := by field_simp [hQ_ne]
      _ ≤ (P : ℝ) := hcast
  have hinv_lt : 2 / (P : ℝ) < 1 / (Q : ℝ) := by
    have hP_r : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
    have hQ_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
    rw [div_lt_div_iff₀ hP_r hQ_r]
    have : (2 : ℝ) * (Q : ℝ) < (P : ℝ) := by exact_mod_cast hPQ_lt
    linarith
  have hP_cast : (P : ℝ) = ((radical n : ℕ) : ℝ) := congrArg Nat.cast hP_eq
  rw [← hP_cast]
  linarith

end ElementaryRadicalBounds

section GrunBound

private lemma two_le_card_primeFactors_of_two_le_abundancyIndex {n : ℕ}
    (hI : 2 ≤ n.abundancyIndex) : 2 ≤ n.primeFactors.card := by
  have hH := Nat.two_lt_abundancyEulerProd_of_two_le_abundancyIndex hI
  by_contra! hlt
  have hle1 : n.primeFactors.card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨p, hsub⟩
  rcases eq_empty_or_nonempty n.primeFactors with hemp | ⟨q, hq⟩
  · rw [Nat.abundancyEulerProd_def, hemp, Finset.prod_empty] at hH; norm_num at hH
  · have hq_eq : n.primeFactors = {q} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hq, fun r hr ↦ by
        have h1 := Finset.mem_singleton.mp (hsub hr)
        have h2 := Finset.mem_singleton.mp (hsub hq)
        omega⟩
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    rw [Nat.abundancyEulerProd_def, hq_eq, Finset.prod_singleton] at hH
    have hqr : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq_pr.two_le
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < (q : ℝ) - 1)] at hH
    linarith

private lemma odd_of_three_le_minFac {n : ℕ} (h3 : 3 ≤ n.minFac) : Odd n := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h2
  omega

private lemma sq_div_pred_lt_div_sub_two {x : ℝ} (hx : 2 < x) :
    (x / (x - 1)) ^ 2 < x / (x - 2) := by
  have hx1 : 0 < x - 1 := by linarith
  have hx2 : 0 < x - 2 := by linarith
  rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hx1) hx2]
  nlinarith

private lemma prod_Ico_two_telescope (p₀ : ℝ) (hp0 : 0 < p₀) (k : ℕ) (hk : 2 ≤ k) :
    ∏ i ∈ Finset.Ico 2 k, (p₀ + 2 * (i : ℝ) + 2) / (p₀ + 2 * (i : ℝ)) =
      (p₀ + 2 * (k : ℝ)) / (p₀ + 4) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.prod_empty, Nat.cast_ofNat]
    have : p₀ + 2 * 2 = p₀ + 4 := by ring
    rw [this, div_self (by linarith)]
  | succ m hm ih =>
    rw [Finset.prod_Ico_succ_top hm, ih]
    have hpos1 : p₀ + 4 ≠ 0 := by linarith
    have hpos2 : p₀ + 2 * (m : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpos1, hpos2]
    ring

private lemma emb_ge_step_two {k : ℕ} {f : Fin k → ℕ} (hf_mono : StrictMono f)
    (hf_odd : ∀ i, Odd (f i)) (i : Fin k) :
    f ⟨0, Fin.pos i⟩ + 2 * i.1 ≤ f i := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => simp
  | succ r ih =>
    have hprev := ih (by omega)
    have hlt : f ⟨r, by omega⟩ < f ⟨r + 1, hm⟩ := hf_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
    rcases hf_odd ⟨r, by omega⟩ with ⟨a, ha⟩
    rcases hf_odd ⟨r + 1, hm⟩ with ⟨b, hb⟩
    dsimp only at hprev ⊢
    omega

private lemma emb_ge_step_two_add_two {k : ℕ} {f : Fin k → ℕ} (hf_mono : StrictMono f)
    (hf_pr : ∀ i, (f i).Prime) (hf5 : ∀ i, 5 ≤ f i) (i : Fin k) (hi : 2 ≤ i.1) :
    f ⟨0, by omega⟩ + 2 * i.1 + 2 ≤ f i := by
  have hf_odd : ∀ j, Odd (f j) := fun j ↦
    (hf_pr j).eq_two_or_odd.resolve_left (by have := hf5 j; omega) |> Nat.odd_iff.mpr
  have hnot3 : ∀ j, f j % 3 ≠ 0 := fun j h3 ↦ by
    have hd : 3 ∣ f j := Nat.dvd_of_mod_eq_zero h3
    rcases (hf_pr j).eq_one_or_self_of_dvd 3 hd with h | h <;> have := hf5 j <;> omega
  rcases i with ⟨m, hm⟩
  dsimp only at hi ⊢
  revert hm
  induction m, hi using Nat.le_induction with
  | base =>
    intro hm
    have h01 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hf_mono (Fin.mk_lt_mk.mpr (by decide))
    have h12 : f ⟨1, by omega⟩ < f ⟨2, hm⟩ := hf_mono (Fin.mk_lt_mk.mpr (by decide))
    rcases hf_odd ⟨0, by omega⟩ with ⟨a, ha⟩
    rcases hf_odd ⟨1, by omega⟩ with ⟨b, hb⟩
    rcases hf_odd ⟨2, hm⟩ with ⟨c, hc⟩
    have h0 := hnot3 ⟨0, by omega⟩; rw [ha] at h0
    have h1 := hnot3 ⟨1, by omega⟩; rw [hb] at h1
    have h2 := hnot3 ⟨2, hm⟩; rw [hc] at h2
    by_contra! hlt
    have hb_eq : b = a + 1 := by omega
    have hc_eq : c = a + 2 := by omega
    subst hb_eq; subst hc_eq
    have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hmod with h | h | h <;> omega
  | succ r hr ih =>
    intro hm
    have hprev := ih (by omega)
    have hlt : f ⟨r, by omega⟩ < f ⟨r + 1, hm⟩ := hf_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
    rcases hf_odd ⟨r, by omega⟩ with ⟨a, ha⟩
    rcases hf_odd ⟨r + 1, hm⟩ with ⟨b, hb⟩
    omega

private lemma prime_gt_ge_next {p a b : ℕ} (hp : p.Prime) (hlt : a < p)
    (hcomp : ∀ m < b, a < m → ¬ m.Prime) : b ≤ p := by
  by_contra! hpb
  exact hcomp p hpb hlt hp

/-- **Lemma 5, Equation (5)** (Grün's bound): every positive non-deficient integer $n$ with
smallest prime factor $p_1 = n.\mathrm{minFac}$ and $k = \omega(n)$ distinct prime factors
satisfies $\frac{3}{2} p_1 - 2 < k$. -/
theorem grun_minFac_bound_of_not_deficient {n : ℕ} (hn : 0 < n) (hnd : ¬ n.Deficient) :
    (3 / 2 : ℝ) * (n.minFac : ℝ) - 2 < (n.primeFactors.card : ℝ) := by
  have hI : 2 ≤ n.abundancyIndex := (Nat.not_deficient_iff_two_le_abundancyIndex hn).mp hnd
  have hn2 : 2 ≤ n := Nat.two_le_of_two_le_abundancyIndex hI
  have hp1_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hk2 : 2 ≤ n.primeFactors.card := two_le_card_primeFactors_of_two_le_abundancyIndex hI
  by_cases hp1_2 : n.minFac = 2
  · rw [hp1_2]; have : (2 : ℝ) ≤ (n.primeFactors.card : ℝ) := Nat.ofNat_le_cast.mpr hk2; linarith
  by_cases hp1_3 : n.minFac = 3
  · have hodd : Odd n := odd_of_three_le_minFac (by omega)
    have hk3 := Nat.three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex hodd hI
    rw [hp1_3]; have : (3 : ℝ) ≤ (n.primeFactors.card : ℝ) := Nat.ofNat_le_cast.mpr hk3; linarith
  have hp1_5 : 5 ≤ n.minFac := by
    have h2 := hp1_pr.two_le
    by_contra! hlt
    have hm4 : n.minFac = 4 := by omega
    rw [hm4] at hp1_pr
    exact absurd hp1_pr (by decide)
  have hodd : Odd n := odd_of_three_le_minFac (by omega)
  have hk3 : 3 ≤ n.primeFactors.card :=
    Nat.three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex hodd hI
  set k : ℕ := n.primeFactors.card
  set p₀ : ℕ := n.minFac
  have hH_gt : 2 < n.abundancyEulerProd :=
    Nat.two_lt_abundancyEulerProd_of_two_le_abundancyIndex hI
  let emb := n.primeFactors.orderEmbOfFin (rfl : n.primeFactors.card = k)
  have hemb_pr : ∀ i : Fin k, (emb i).Prime := fun i ↦
    Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem n.primeFactors rfl i)
  have hemb0 : emb ⟨0, by omega⟩ = p₀ := Nat.orderEmbOfFin_primeFactors_zero rfl (by omega)
  have hemb5 : ∀ i : Fin k, 5 ≤ emb i := fun i ↦
    hp1_5.trans (hemb0 ▸ emb.monotone (Nat.zero_le i.1))
  have hemb_odd : ∀ i : Fin k, Odd (emb i) := fun i ↦
    (hemb_pr i).eq_two_or_odd.resolve_left (by have := hemb5 i; omega) |> Nat.odd_iff.mpr
  have hH_eq : n.abundancyEulerProd = ∏ i : Fin k, (emb i : ℝ) / ((emb i : ℝ) - 1) := by
    rw [Nat.abundancyEulerProd_def]
    have hmap : Finset.univ.map emb.toEmbedding = n.primeFactors := by ext q; simp [emb]
    conv_lhs => rw [← hmap, Finset.prod_map]
    rfl
  have hH_sq_gt : (4 : ℝ) < ∏ i : Fin k, ((emb i : ℝ) / ((emb i : ℝ) - 1)) ^ 2 := by
    have hsq : n.abundancyEulerProd ^ 2 = ∏ i : Fin k, ((emb i : ℝ) / ((emb i : ℝ) - 1)) ^ 2 := by
      rw [hH_eq, Finset.prod_pow]
    nlinarith
  have hterm_le : ∀ (a b : ℕ), 2 ≤ a → a ≤ b →
      ((b : ℝ) / ((b : ℝ) - 1)) ^ 2 ≤ ((a : ℝ) / ((a : ℝ) - 1)) ^ 2 := fun a b ha hab ↦ by
    have h := Nat.nat_div_pred_le ha hab
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast ha.trans hab
    have hnn : 0 ≤ (b : ℝ) / ((b : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    nlinarith
  have hprod_split :
      (∏ i : Fin k, ((emb i : ℝ) / ((emb i : ℝ) - 1)) ^ 2) =
        ((emb ⟨0, by omega⟩ : ℝ) / ((emb ⟨0, by omega⟩ : ℝ) - 1)) ^ 2 *
        ((emb ⟨1, by omega⟩ : ℝ) / ((emb ⟨1, by omega⟩ : ℝ) - 1)) ^ 2 *
        ∏ j ∈ Finset.Ico 2 k,
          if hj : j < k then ((emb ⟨j, hj⟩ : ℝ) / ((emb ⟨j, hj⟩ : ℝ) - 1)) ^ 2 else 1 := by
    have hrange : (∏ i : Fin k, ((emb i : ℝ) / ((emb i : ℝ) - 1)) ^ 2) =
        ∏ j ∈ Finset.range k,
          if hj : j < k then ((emb ⟨j, hj⟩ : ℝ) / ((emb ⟨j, hj⟩ : ℝ) - 1)) ^ 2 else 1 := by
      rw [← Fin.prod_univ_eq_prod_range (fun j ↦
        if hj : j < k then ((emb ⟨j, hj⟩ : ℝ) / ((emb ⟨j, hj⟩ : ℝ) - 1)) ^ 2 else 1)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [i.2]
    rw [hrange]
    have hset : Finset.range k = insert 0 (insert 1 (Finset.Ico 2 k)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    simp only [show (0 : ℕ) < k by omega, show (1 : ℕ) < k by omega, ↓reduceDIte]
    ring
  have hp0_r : (5 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp1_5
  have h1_lt : ((emb ⟨1, by omega⟩ : ℝ) / ((emb ⟨1, by omega⟩ : ℝ) - 1)) ^ 2 <
      ((p₀ : ℝ) + 2) / (p₀ : ℝ) := by
    have hge := emb_ge_step_two emb.strictMono hemb_odd ⟨1, by omega⟩
    rw [hemb0] at hge
    have hle := hterm_le (p₀ + 2) (emb ⟨1, by omega⟩) (by omega) hge
    have hlt := sq_div_pred_lt_div_sub_two (x := (p₀ : ℝ) + 2) (by linarith)
    have hcast : ((p₀ + 2 : ℕ) : ℝ) = (p₀ : ℝ) + 2 := by push_cast; rfl
    rw [hcast] at hle
    have hsub : ((p₀ : ℝ) + 2) - 2 = (p₀ : ℝ) := by ring
    rw [hsub] at hlt
    exact hle.trans_lt hlt
  have htail_le :
      (∏ j ∈ Finset.Ico 2 k,
          if hj : j < k then ((emb ⟨j, hj⟩ : ℝ) / ((emb ⟨j, hj⟩ : ℝ) - 1)) ^ 2 else 1) ≤
        ((p₀ : ℝ) + 2 * (k : ℝ)) / ((p₀ : ℝ) + 4) := by
    rw [← prod_Ico_two_telescope (p₀ : ℝ) (by linarith) k (by omega)]
    refine Finset.prod_le_prod₀ (fun j _ ↦ by split_ifs <;> positivity) fun j hj ↦ ?_
    have hj_lt : j < k := (Finset.mem_Ico.mp hj).2
    have hj_ge : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [dite_eq_left hj_lt]
    have hge := emb_ge_step_two_add_two emb.strictMono hemb_pr hemb5 ⟨j, hj_lt⟩ hj_ge
    rw [hemb0] at hge
    have hle := hterm_le (p₀ + 2 * j + 2) (emb ⟨j, hj_lt⟩) (by omega) hge
    have hlt := sq_div_pred_lt_div_sub_two (x := (p₀ : ℝ) + 2 * (j : ℝ) + 2)
      (by have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith)
    have hcast : ((p₀ + 2 * j + 2 : ℕ) : ℝ) = (p₀ : ℝ) + 2 * (j : ℝ) + 2 := by push_cast; rfl
    rw [hcast] at hle
    have hsub : (p₀ : ℝ) + 2 * (j : ℝ) + 2 - 2 = (p₀ : ℝ) + 2 * (j : ℝ) := by ring
    rw [hsub] at hlt
    exact (hle.trans_lt hlt).le
  have h0_pos : 0 < ((emb ⟨0, by omega⟩ : ℝ) / ((emb ⟨0, by omega⟩ : ℝ) - 1)) ^ 2 := by
    rw [hemb0]
    exact sq_pos_of_pos (div_pos (by linarith) (by linarith))
  have htail_pos : 0 < ∏ j ∈ Finset.Ico 2 k,
      if hj : j < k then ((emb ⟨j, hj⟩ : ℝ) / ((emb ⟨j, hj⟩ : ℝ) - 1)) ^ 2 else 1 :=
    Finset.prod_pos fun j hj ↦ by
      rw [dite_eq_left (Finset.mem_Ico.mp hj).2]
      have h5 : (5 : ℝ) ≤ (emb ⟨j, (Finset.mem_Ico.mp hj).2⟩ : ℝ) :=
        by exact_mod_cast hemb5 ⟨j, (Finset.mem_Ico.mp hj).2⟩
      exact sq_pos_of_pos (div_pos (by linarith) (by linarith))
  have hbound : (4 : ℝ) <
      ((p₀ : ℝ) / ((p₀ : ℝ) - 1)) ^ 2 * (((p₀ : ℝ) + 2) / (p₀ : ℝ)) *
        (((p₀ : ℝ) + 2 * (k : ℝ)) / ((p₀ : ℝ) + 4)) := by
    rw [hprod_split] at hH_sq_gt
    have hstep1 :
        ((emb ⟨0, by omega⟩ : ℝ) / ((emb ⟨0, by omega⟩ : ℝ) - 1)) ^ 2 *
          ((emb ⟨1, by omega⟩ : ℝ) / ((emb ⟨1, by omega⟩ : ℝ) - 1)) ^ 2 <
          ((p₀ : ℝ) / ((p₀ : ℝ) - 1)) ^ 2 * (((p₀ : ℝ) + 2) / (p₀ : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_left h1_lt h0_pos
      simpa only [hemb0] using hmul
    have hstep2 := mul_lt_mul_of_pos_right hstep1 htail_pos
    have hstep3 := mul_le_mul_of_nonneg_left htail_le
      (show 0 ≤ ((p₀ : ℝ) / ((p₀ : ℝ) - 1)) ^ 2 * (((p₀ : ℝ) + 2) / (p₀ : ℝ)) by positivity)
    exact hH_sq_gt.trans (hstep2.trans_le hstep3)
  have hsimp : ((p₀ : ℝ) / ((p₀ : ℝ) - 1)) ^ 2 * (((p₀ : ℝ) + 2) / (p₀ : ℝ)) *
      (((p₀ : ℝ) + 2 * (k : ℝ)) / ((p₀ : ℝ) + 4)) =
      (p₀ : ℝ) * ((p₀ : ℝ) + 2) * ((p₀ : ℝ) + 2 * (k : ℝ)) /
        (((p₀ : ℝ) - 1) ^ 2 * ((p₀ : ℝ) + 4)) := by
    field_simp [show (p₀ : ℝ) ≠ 0 by linarith, show (p₀ : ℝ) - 1 ≠ 0 by linarith,
      show (p₀ : ℝ) + 4 ≠ 0 by linarith]
  have hden_pos : 0 < ((p₀ : ℝ) - 1) ^ 2 * ((p₀ : ℝ) + 4) :=
    mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  rw [hsimp, lt_div_iff₀ hden_pos] at hbound
  by_contra! hle
  have hlin : (p₀ : ℝ) + 2 * (k : ℝ) ≤ 4 * ((p₀ : ℝ) - 1) := by linarith
  have hmul : (p₀ : ℝ) * ((p₀ : ℝ) + 2) * ((p₀ : ℝ) + 2 * (k : ℝ)) ≤
      (p₀ : ℝ) * ((p₀ : ℝ) + 2) * (4 * ((p₀ : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hlin (by positivity)
  nlinarith

/-- Indexed form of **Lemma 5, Equation (5)** (Grün's bound). -/
theorem grun_minFac_bound_indexed {k : ℕ} (hk : 0 < k) {p a : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (ha : ∀ i, 1 ≤ a i)
    (hnd : ¬ (∏ i : Fin k, p i ^ a i).Deficient) :
    (3 / 2 : ℝ) * (p ⟨0, hk⟩ : ℝ) - 2 < (k : ℝ) := by
  have hpos : 0 < ∏ i : Fin k, p i ^ a i := Nat.pos_of_ne_zero (prod_prime_pow_ne_zero hp)
  have h := grun_minFac_bound_of_not_deficient hpos hnd
  rwa [minFac_prod_prime_pow hk hp hmono ha,
    card_primeFactors_prod_prime_pow hp hmono.injective ha] at h

private lemma euler_prod_le_of_fin_ge {k : ℕ} {f g : Fin k → ℕ}
    (hg : ∀ i, 2 ≤ g i) (hfg : ∀ i, g i ≤ f i) :
    (∏ i : Fin k, (f i : ℝ) / ((f i : ℝ) - 1)) ≤
      ∏ i : Fin k, (g i : ℝ) / ((g i : ℝ) - 1) :=
  Finset.prod_le_prod₀ (fun i _ ↦ by
    have hf2 : (2 : ℝ) ≤ (f i : ℝ) := by exact_mod_cast (hg i).trans (hfg i)
    exact div_nonneg (by linarith) (by linarith)) fun i _ ↦ Nat.nat_div_pred_le (hg i) (hfg i)

private lemma one_le_prod_real {ι : Type*} {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.prod_cons]
    have ha : 1 ≤ f a := hf a (Finset.mem_cons_self a t)
    have ht : 1 ≤ ∏ i ∈ t, f i := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    nlinarith

private lemma prod_le_prod_of_subset_real {ι : Type*} {s t : Finset ι}
    {f : ι → ℝ} (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi ↦ zero_le_one.trans (hf i (hst hi))
  have hdiff_ge : 1 ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_real fun i hi ↦ hf i (Finset.mem_sdiff.mp hi).1
  nlinarith

/-- **Lemma 5, Equation (6)**: every positive non-deficient integer $n$ with smallest prime
factor $p_1 \ge 5$ satisfies $p_1 + 2 \le \omega(n)$. -/
theorem minFac_add_two_le_card_primeFactors_of_not_deficient {n : ℕ} (hn : 0 < n)
    (hnd : ¬ n.Deficient) (h5 : 5 ≤ n.minFac) :
    n.minFac + 2 ≤ n.primeFactors.card := by
  have hgrun := grun_minFac_bound_of_not_deficient hn hnd
  have hI : 2 ≤ n.abundancyIndex := (Nat.not_deficient_iff_two_le_abundancyIndex hn).mp hnd
  have hn2 : 2 ≤ n := Nat.two_le_of_two_le_abundancyIndex hI
  have hp1_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
  by_cases h11 : 11 ≤ n.minFac
  · have hnat : 3 * n.minFac - 4 < 2 * n.primeFactors.card := by
      have : (3 * (n.minFac : ℝ) - 4) < 2 * (n.primeFactors.card : ℝ) := by linarith
      have h34 : 4 ≤ 3 * n.minFac := by omega
      have hcast : ((3 * n.minFac - 4 : ℕ) : ℝ) < ((2 * n.primeFactors.card : ℕ) : ℝ) := by
        rw [Nat.cast_sub h34]; push_cast; linarith
      exact_mod_cast hcast
    omega
  have h5_or_7 : n.minFac = 5 ∨ n.minFac = 7 := by
    by_contra! hne
    have hlt11 : n.minFac < 11 := by omega
    interval_cases n.minFac <;> first | exact absurd hp1_pr (by decide) | omega
  have hH_gt : 2 < n.abundancyEulerProd :=
    Nat.two_lt_abundancyEulerProd_of_two_le_abundancyIndex hI
  set k : ℕ := n.primeFactors.card
  let emb := n.primeFactors.orderEmbOfFin (rfl : n.primeFactors.card = k)
  have hemb_pr : ∀ i : Fin k, (emb i).Prime := fun i ↦
    Nat.prime_of_mem_primeFactors (Finset.orderEmbOfFin_mem n.primeFactors rfl i)
  have hH_eq : n.abundancyEulerProd = ∏ i : Fin k, (emb i : ℝ) / ((emb i : ℝ) - 1) := by
    rw [Nat.abundancyEulerProd_def]
    have hmap : Finset.univ.map emb.toEmbedding = n.primeFactors := by ext q; simp [emb]
    conv_lhs => rw [← hmap, Finset.prod_map]
    rfl
  have hk_pos : 0 < k := by
    have := two_le_card_primeFactors_of_two_le_abundancyIndex hI; omega
  have hemb0 : emb ⟨0, hk_pos⟩ = n.minFac := Nat.orderEmbOfFin_primeFactors_zero rfl hk_pos
  rcases h5_or_7 with hEq5 | hEq7
  · rw [hEq5]
    by_contra! hle6
    let b : Fin 6 → ℕ := ![5, 7, 11, 13, 17, 19]
    have hb2 : ∀ j : Fin 6, 2 ≤ b j := fun j ↦ by fin_cases j <;> decide
    have hge : ∀ i : Fin k, b ⟨i.1, by omega⟩ ≤ emb i := by
      intro ⟨m, hm⟩
      have hm6 : m < 6 := by omega
      induction m with
      | zero => simp [b, hemb0, hEq5]
      | succ r ih =>
        have hprev := ih (by omega) (by omega)
        have hlt : b ⟨r, by omega⟩ < emb ⟨r + 1, hm⟩ :=
          lt_of_le_of_lt hprev (emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
        have hpr := hemb_pr ⟨r + 1, hm⟩
        have hr5 : r < 5 := by omega
        interval_cases r <;> norm_num [b] at hlt ⊢ <;>
          exact prime_gt_ge_next hpr hlt (by decide)
    have hprod_le : n.abundancyEulerProd ≤
        ∏ i : Fin 6, (b i : ℝ) / ((b i : ℝ) - 1) := by
      rw [hH_eq]
      have h1 := euler_prod_le_of_fin_ge (f := fun i : Fin k ↦ emb i)
        (g := fun i : Fin k ↦ b ⟨i.1, by omega⟩) (fun i ↦ hb2 ⟨i.1, by omega⟩) hge
      refine h1.trans ?_
      have hsub :
          (Finset.univ.image (Fin.castLE (by omega : k ≤ 6))) ⊆ (Finset.univ : Finset (Fin 6)) :=
        Finset.subset_univ _
      calc (∏ i : Fin k, (b ⟨i.1, by omega⟩ : ℝ) / ((b ⟨i.1, by omega⟩ : ℝ) - 1))
          = ∏ j ∈ Finset.univ.image (Fin.castLE (by omega : k ≤ 6)),
              (b j : ℝ) / ((b j : ℝ) - 1) := by
            rw [Finset.prod_image (fun x _ y _ h ↦ Fin.castLE_injective _ h)]
            rfl
        _ ≤ ∏ j : Fin 6, (b j : ℝ) / ((b j : ℝ) - 1) :=
            prod_le_prod_of_subset_real hsub fun j _ ↦ by
              have h2 : (2 : ℝ) ≤ (b j : ℝ) := by exact_mod_cast hb2 j
              rw [le_div_iff₀ (by linarith)]; linarith
    have hnum : (∏ i : Fin 6, (b i : ℝ) / ((b i : ℝ) - 1)) < 2 := by
      rw [Fin.prod_univ_six]; norm_num [b]
    linarith
  · rw [hEq7]
    by_contra! hle8
    let b : Fin 8 → ℕ := ![7, 11, 13, 17, 19, 23, 29, 31]
    have hb2 : ∀ j : Fin 8, 2 ≤ b j := fun j ↦ by fin_cases j <;> decide
    have hge : ∀ i : Fin k, b ⟨i.1, by omega⟩ ≤ emb i := by
      intro ⟨m, hm⟩
      have hm8 : m < 8 := by omega
      induction m with
      | zero => simp [b, hemb0, hEq7]
      | succ r ih =>
        have hprev := ih (by omega) (by omega)
        have hlt : b ⟨r, by omega⟩ < emb ⟨r + 1, hm⟩ :=
          lt_of_le_of_lt hprev (emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
        have hpr := hemb_pr ⟨r + 1, hm⟩
        have hr7 : r < 7 := by omega
        interval_cases r <;> norm_num [b] at hlt ⊢ <;>
          exact prime_gt_ge_next hpr hlt (by decide)
    have hprod_le : n.abundancyEulerProd ≤
        ∏ i : Fin 8, (b i : ℝ) / ((b i : ℝ) - 1) := by
      rw [hH_eq]
      have h1 := euler_prod_le_of_fin_ge (f := fun i : Fin k ↦ emb i)
        (g := fun i : Fin k ↦ b ⟨i.1, by omega⟩) (fun i ↦ hb2 ⟨i.1, by omega⟩) hge
      refine h1.trans ?_
      have hsub :
          (Finset.univ.image (Fin.castLE (by omega : k ≤ 8))) ⊆ (Finset.univ : Finset (Fin 8)) :=
        Finset.subset_univ _
      calc (∏ i : Fin k, (b ⟨i.1, by omega⟩ : ℝ) / ((b ⟨i.1, by omega⟩ : ℝ) - 1))
          = ∏ j ∈ Finset.univ.image (Fin.castLE (by omega : k ≤ 8)),
              (b j : ℝ) / ((b j : ℝ) - 1) := by
            rw [Finset.prod_image (fun x _ y _ h ↦ Fin.castLE_injective _ h)]
            rfl
        _ ≤ ∏ j : Fin 8, (b j : ℝ) / ((b j : ℝ) - 1) :=
            prod_le_prod_of_subset_real hsub fun j _ ↦ by
              have h2 : (2 : ℝ) ≤ (b j : ℝ) := by exact_mod_cast hb2 j
              rw [le_div_iff₀ (by linarith)]; linarith
    have hnum : (∏ i : Fin 8, (b i : ℝ) / ((b i : ℝ) - 1)) < 2 := by
      rw [Fin.prod_univ_eight]; norm_num [b]
    linarith

/-- Indexed form of **Lemma 5, Equation (6)**. -/
theorem minFac_add_two_le_card_primeFactors_indexed {k : ℕ} (hk : 0 < k) {p a : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (ha : ∀ i, 1 ≤ a i)
    (hnd : ¬ (∏ i : Fin k, p i ^ a i).Deficient) (h5 : 5 ≤ p ⟨0, hk⟩) :
    p ⟨0, hk⟩ + 2 ≤ k := by
  have hpos : 0 < ∏ i : Fin k, p i ^ a i := Nat.pos_of_ne_zero (prod_prime_pow_ne_zero hp)
  have h := minFac_add_two_le_card_primeFactors_of_not_deficient hpos hnd
    (by rwa [minFac_prod_prime_pow hk hp hmono ha])
  rwa [minFac_prod_prime_pow hk hp hmono ha,
    card_primeFactors_prod_prime_pow hp hmono.injective ha] at h

end GrunBound

section KMAndAbundancyRatio

/-- **Lemma 7** (Equation (9)): for real $k \ge 2$ and $0 < m < \frac{1}{k(k+1)}$,
$$\frac{1}{1 - k m} < 1 + (k + 1) m.$$ -/
theorem one_div_one_sub_mul_lt_one_add_succ_mul {k m : ℝ} (hk : 2 ≤ k)
    (hm0 : 0 < m) (hm : m < 1 / (k * (k + 1))) :
    1 / (1 - k * m) < 1 + (k + 1) * m := by
  have hkk1_pos : 0 < k * (k + 1) := by positivity
  have hm_kk1 : k * (k + 1) * m < 1 := by
    have := (lt_div_iff₀ hkk1_pos).mp hm
    linarith
  have h1km_pos : 0 < 1 - k * m := by nlinarith
  rw [div_lt_iff₀ h1km_pos]
  nlinarith

/-- **Lemma 8** (`primeFactors` form): for every $p \in n.\mathrm{primeFactors}$ with
$a = v_p(n)$, $h(n) / h(n / p) \le 1 + 1 / p^a$. -/
theorem abundancyIndex_div_div_prime_le {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (n.abundancyIndex : ℝ) / ((n / p).abundancyIndex : ℝ) ≤
      1 + 1 / (p : ℝ) ^ n.factorization p := by
  set a : ℕ := n.factorization p
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  have hdiv_pos : 0 < n / p :=
    Nat.div_pos (Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors hp)) hp_pr.pos
  have hdiv_I_pos : (0 : ℝ) < ((n / p).abundancyIndex : ℝ) := by
    exact_mod_cast Nat.abundancyIndex_pos hdiv_pos
  have hpa_pos : (0 : ℝ) < ((p ^ (a - 1)).abundancyIndex : ℝ) := by
    exact_mod_cast Nat.abundancyIndex_pos (pow_pos hp_pr.pos (a - 1))
  have hmul_eq : ((p ^ (a - 1)).abundancyIndex : ℝ) * (n.abundancyIndex : ℝ) =
      ((p ^ a).abundancyIndex : ℝ) * ((n / p).abundancyIndex : ℝ) := by
    exact_mod_cast Nat.abundancyIndex_mul_div_prime hp
  have hratio_eq : (n.abundancyIndex : ℝ) / ((n / p).abundancyIndex : ℝ) =
      ((p ^ a).abundancyIndex : ℝ) / ((p ^ (a - 1)).abundancyIndex : ℝ) := by
    rw [div_eq_div_iff hdiv_I_pos.ne' hpa_pos.ne']; linarith
  rw [hratio_eq]
  have hsum_eq : ((p ^ a).abundancyIndex : ℝ) =
      ((p ^ (a - 1)).abundancyIndex : ℝ) + 1 / (p : ℝ) ^ a := by
    rw [hp_pr.cast_abundancyIndex_pow_eq_geom_sum_real a,
      hp_pr.cast_abundancyIndex_pow_eq_geom_sum_real (a - 1),
      show a - 1 + 1 = a by omega, Finset.sum_range_succ]
  have hpa_ge1 : (1 : ℝ) ≤ ((p ^ (a - 1)).abundancyIndex : ℝ) := by
    rw [hp_pr.cast_abundancyIndex_pow_eq_geom_sum_real (a - 1)]
    have h0 : (0 : ℕ) ∈ Finset.range (a - 1 + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hle := Finset.single_le_sum (f := fun i ↦ (1 : ℝ) / (p : ℝ) ^ i)
      (fun _ _ ↦ by positivity) h0
    simpa using hle
  rw [hsum_eq, add_div, div_self hpa_pos.ne']
  have hdiv_le : (1 / (p : ℝ) ^ a) / ((p ^ (a - 1)).abundancyIndex : ℝ) ≤ 1 / (p : ℝ) ^ a :=
    div_le_self (by positivity) hpa_ge1
  linarith

/-- **Lemma 8** (`isExactComponent` form): if $p^a \parallel n$, then
$h(n) / h(n / p) \le 1 + 1 / p^a$. -/
theorem abundancyIndex_div_div_prime_le_of_isExactComponent {n p a : ℕ}
    (h : isExactComponent p a n) :
    (n.abundancyIndex : ℝ) / ((n / p).abundancyIndex : ℝ) ≤ 1 + 1 / (p : ℝ) ^ a := by
  obtain ⟨hp_mem, rfl⟩ := (isExactComponent_iff_mem_primeFactors h.ne_zero).mp h
  exact abundancyIndex_div_div_prime_le hp_mem

end KMAndAbundancyRatio

section GeneralizedPuchta

/-- **Lemma 9** (Generalized Puchta / Heath-Brown lemma, canonical form): if $n$ is primitive
non-deficient and $H(n) \ge 2 + \alpha$ for $\alpha > 0$, then there exists
$p \in n.\mathrm{primeFactors}$ with
$$p^{v_p(n)+1} < \max\!\left(\frac{2(\omega(n) + 2 + n.\mathrm{minFac})}{\alpha},\,
\omega(n)(\omega(n) + 1)\right).$$
This generalizes the manuscript by removing the unneeded $(p_1, k) \ne (3, 3)$ and $\alpha < 1$
restrictions. -/
theorem generalized_puchta_bound {n : ℕ} (hn : n.PrimitiveNonDeficient) {α : ℝ}
    (hα : 0 < α) (hH : 2 + α ≤ n.abundancyEulerProd) :
    ∃ p ∈ n.primeFactors,
      ((p ^ (n.factorization p + 1) : ℕ) : ℝ) <
        max (2 * ((n.primeFactors.card : ℝ) + 2 + n.minFac) / α)
          ((n.primeFactors.card : ℝ) * (n.primeFactors.card + 1)) := by
  have hS : α ≤ n.abundancySurplus := by rw [Nat.abundancySurplus_def]; linarith
  exact hn.exists_prime_pow_factorization_succ_lt hα hS

/-- **Lemma 9** (Generalized Puchta / Heath-Brown lemma, indexed prime-power form). -/
theorem generalized_puchta_bound_indexed {k : ℕ} (hk : 0 < k) {p a : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (ha : ∀ i, 1 ≤ a i)
    (hprim : (∏ i : Fin k, p i ^ a i).PrimitiveNonDeficient)
    {α : ℝ} (hα : 0 < α) (hH : 2 + α ≤ ∏ i : Fin k, (p i : ℝ) / ((p i : ℝ) - 1)) :
    ∃ j : Fin k,
      ((p j ^ (a j + 1) : ℕ) : ℝ) <
        max (2 * ((k : ℝ) + 2 + (p ⟨0, hk⟩ : ℝ)) / α) ((k : ℝ) * ((k : ℝ) + 1)) := by
  have hH' : 2 + α ≤ (∏ i : Fin k, p i ^ a i).abundancyEulerProd := by
    rwa [abundancyEulerProd_prod_prime_pow hp hmono.injective ha]
  obtain ⟨q, hq_mem, hq_lt⟩ := generalized_puchta_bound hprim hα hH'
  rw [primeFactors_prod_prime_pow hp ha] at hq_mem
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq_mem
  rw [factorization_prod_prime_pow_apply hp hmono.injective j,
    card_primeFactors_prod_prime_pow hp hmono.injective ha,
    minFac_prod_prime_pow hk hp hmono ha] at hq_lt
  exact ⟨j, hq_lt⟩

end GeneralizedPuchta

end Papers.arxiv_2005_12115
