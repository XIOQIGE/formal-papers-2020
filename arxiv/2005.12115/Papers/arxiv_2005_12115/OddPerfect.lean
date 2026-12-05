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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd Primitive Non-Deficient Dichotomy and Concrete Witnesses (`arXiv:2005.12115v5`)

Secondary headline theorem, Nielsen corollary, and concrete examples from Joshua Zelinsky's
*Must a Primitive Non-Deficient Number Always Have a Small Component?* (`arXiv:2005.12115v5`,
`namespace Papers.arxiv_2005_12115`):
* **Proposition 16** (secondary headline, Equations (14)–(15)): for every odd primitive
  non-deficient number $n$, either $p_k < \sqrt{R(n)}$ or some prime factor $p \mid n$ satisfies
  $p^{v_p(n)+1} < (k + 2 + p_1)(p_k - 1)$ (canonical and indexed forms);
* **Section 1 Nielsen corollary** (Equations (2)–(3)): $n < R(n)^{2^k - 1}$ implies
  $p^{v_p(n)+1} < R(n)^{2^k / k}$ for some $p \mid n$;
* **Concrete examples & remark audit**:
  - `counterexample_without_factor_two`: $n = 3^7 \cdot 7^4 \cdot 13^3 \cdot 19^2 = 4164647056479$
    is odd primitive non-deficient with $R(n) = 5187 < 6561 = \min_i p_i^{a_i+1}$ (Section 1);
  - `nine_hundred_forty_five_satisfies_both_dichotomy_bounds`: $945 = 3^3 \cdot 5 \cdot 7 \in D$
    satisfies **both** Equations (14) and (15) (noting that the passing remark after
    Proposition 16 overlooks $5^2 = 25 < 48$);
  - `seven_thousand_four_hundred_twenty_five_satisfies_first_not_second`:
    $7425 = 3^3 \cdot 5^2 \cdot 11$ satisfies Equation (14) and fails Equation (15);
  - `four_thousand_ninety_five_satisfies_both`: $4095 \in D$;
  - `witness_31873_fails_first_satisfies_second`:
    $3^2 \cdot 5^4 \cdot 11^3 \cdot 137^2 \cdot 31873$ fails Equation (14) and satisfies
    Equation (15).

## Main declarations

- `Papers.arxiv_2005_12115.odd_primitiveNonDeficient_dichotomy`,
  `Papers.arxiv_2005_12115.odd_primitiveNonDeficient_greatestPrimeFactor_or_small_component`,
  `Papers.arxiv_2005_12115.odd_primitiveNonDeficient_dichotomy_indexed`.
- `Papers.arxiv_2005_12115.exists_prime_pow_lt_radical_rpow_of_lt_radical_pow`.
- `Papers.arxiv_2005_12115.counterexample_without_factor_two`,
  `Papers.arxiv_2005_12115.nine_hundred_forty_five_satisfies_both_dichotomy_bounds`,
  `Papers.arxiv_2005_12115.seven_thousand_four_hundred_twenty_five_satisfies_first_not_second`,
  `Papers.arxiv_2005_12115.four_thousand_ninety_five_satisfies_both`,
  `Papers.arxiv_2005_12115.witness_31873_fails_first_satisfies_second`.

## Source correspondence (`main.tex`)

- Section 1 counterexample (`main.tex:105`): `counterexample_without_factor_two`.
- Section 1 Equations (2)–(3) (`main.tex:126-135`):
  `exists_prime_pow_lt_radical_rpow_of_lt_radical_pow`.
- Proposition 16 / Equations (14)–(15) (`main.tex:327-372`):
  `odd_primitiveNonDeficient_dichotomy`,
  `odd_primitiveNonDeficient_greatestPrimeFactor_or_small_component`,
  `odd_primitiveNonDeficient_dichotomy_indexed`.
- Section 3 examples after Proposition 16 (`main.tex:376`):
  `nine_hundred_forty_five_satisfies_both_dichotomy_bounds`,
  `seven_thousand_four_hundred_twenty_five_satisfies_first_not_second`,
  `four_thousand_ninety_five_satisfies_both`,
  `witness_31873_fails_first_satisfies_second`.
-/

public section

namespace Papers.arxiv_2005_12115

open Finset UniqueFactorizationMonoid

section Proposition16

private lemma odd_strictMono_ge_two_mul_add {k : ℕ} {f : Fin k → ℕ}
    (hmono : StrictMono f) (hodd : ∀ i, Odd (f i)) (i : Fin k) :
    f ⟨0, Fin.pos i⟩ + 2 * i.1 ≤ f i := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => simp
  | succ r ih =>
    have hprev := ih (by omega)
    have hlt : f ⟨r, by omega⟩ < f ⟨r + 1, hm⟩ := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
    rcases hodd ⟨r, by omega⟩ with ⟨a, ha⟩
    rcases hodd ⟨r + 1, hm⟩ with ⟨b, hb⟩
    dsimp only at hprev ⊢
    omega

private lemma two_mul_card_add_one_le_greatestPrimeFactor_of_odd {n : ℕ}
    (hOdd : Odd n) (hn2 : 2 ≤ n) :
    2 * n.primeFactors.card + 1 ≤ n.greatestPrimeFactor := by
  set k : ℕ := n.primeFactors.card
  have hk_pos : 0 < k := by
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    exact Finset.card_pos.mpr ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, by omega⟩⟩
  let emb := n.primeFactors.orderEmbOfFin (rfl : n.primeFactors.card = k)
  have hemb_odd : ∀ i : Fin k, Odd (emb i) := fun i ↦
    (Nat.odd_and_three_le_of_odd_of_mem_primeFactors hOdd
      (Finset.orderEmbOfFin_mem n.primeFactors rfl i)).1
  have h0_ge3 : 3 ≤ emb ⟨0, hk_pos⟩ :=
    (Nat.odd_and_three_le_of_odd_of_mem_primeFactors hOdd
      (Finset.orderEmbOfFin_mem n.primeFactors rfl ⟨0, hk_pos⟩)).2
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
  have hlast_eq : emb last = n.greatestPrimeFactor :=
    Nat.orderEmbOfFin_primeFactors_of_add_one_eq rfl last (by dsimp only [last]; omega)
  have hge := odd_strictMono_ge_two_mul_add emb.strictMono hemb_odd last
  rw [hlast_eq] at hge
  dsimp only [last] at hge
  omega

/-- **Proposition 16** (secondary headline, Equations (14)–(15)): every odd primitive
non-deficient number $n$ satisfies either `SatisfiesSmallGreatestPrime n`
($p_k < \sqrt{R(n)}$) or `SatisfiesSmallComponentRelGreatest n`
($\exists p \mid n,\ p^{v_p(n)+1} < (k + 2 + p_1)(p_k - 1)$). -/
theorem odd_primitiveNonDeficient_dichotomy {n : ℕ}
    (hOdd : Odd n) (hn : n.PrimitiveNonDeficient) :
    SatisfiesSmallGreatestPrime n ∨ SatisfiesSmallComponentRelGreatest n := by
  set k : ℕ := n.primeFactors.card
  set pk : ℕ := n.greatestPrimeFactor
  set R : ℕ := radical n
  have hk3 : 3 ≤ k :=
    Nat.three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex hOdd hn.two_le_abundancyIndex
  have hpk_mem : pk ∈ n.primeFactors := Nat.greatestPrimeFactor_mem_primeFactors hn.two_le
  have hpk_pr : pk.Prime := Nat.greatestPrimeFactor_prime hn.two_le
  have hpk_ge : 2 * k + 1 ≤ pk := two_mul_card_add_one_le_greatestPrimeFactor_of_odd hOdd hn.two_le
  set Q : ℕ := ∏ p ∈ n.primeFactors, (p - 1)
  set Q' : ℕ := ∏ p ∈ n.primeFactors.erase pk, (p - 1)
  set M : ℕ := ∏ p ∈ n.primeFactors.erase pk, p
  have hR_eq : R = pk * M := by
    dsimp only [R, M]
    rw [Nat.radical_eq_prod_primeFactors]
    exact (Finset.mul_prod_erase n.primeFactors (fun p ↦ p) hpk_mem).symm
  have hQ_eq : Q = Q' * (pk - 1) := by
    dsimp only [Q, Q']
    rw [mul_comm]
    exact (Finset.mul_prod_erase n.primeFactors (fun p ↦ p - 1) hpk_mem).symm
  have hQ'_pos : 0 < Q' := Finset.prod_pos fun p hp ↦
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_lt
  have hQ_pos : 0 < Q := by rw [hQ_eq]; exact mul_pos hQ'_pos (by omega)
  have hH_gt : 2 < n.abundancyEulerProd :=
    Nat.two_lt_abundancyEulerProd_of_two_le_abundancyIndex hn.two_le_abundancyIndex
  have hH_eq : n.abundancyEulerProd = (R : ℝ) / (Q : ℝ) := by
    rw [Nat.abundancyEulerProd_def, Finset.prod_div_distrib]
    have hR_prod : (R : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      dsimp only [R]; rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod]
    have hQ_prod : (Q : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
      dsimp only [Q]; rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
    rw [← hR_prod, ← hQ_prod]
  have h2Q_lt_R : 2 * Q < R := by
    rw [hH_eq, lt_div_iff₀ (Nat.cast_pos.mpr hQ_pos)] at hH_gt
    exact_mod_cast hH_gt
  set x : ℕ := R - 2 * Q
  have hx_eq : R = 2 * Q + x := by omega
  by_cases hx_lt : x < 2 * Q'
  · left
    rw [satisfiesSmallGreatestPrime_iff_sq_lt]
    refine ⟨hn.pos, ?_⟩
    set y : ℕ := 2 * Q' - x
    have hy_pos : 0 < y := by omega
    have hsum : R + y = 2 * Q' * pk := by
      have h1 : 2 * Q' * (pk - 1) + 2 * Q' = 2 * Q' * pk := by
        calc 2 * Q' * (pk - 1) + 2 * Q'
            = 2 * Q' * ((pk - 1) + 1) := by ring
          _ = 2 * Q' * pk := by rw [Nat.sub_add_cancel (by omega)]
      have hQ2 : 2 * Q = 2 * Q' * (pk - 1) := by rw [hQ_eq]; ring
      omega
    have hpk_dvd_y : pk ∣ y := by
      have hdvd_sum : pk ∣ R + y := by rw [hsum]; exact dvd_mul_left pk (2 * Q')
      have hdvd_R : pk ∣ R := by rw [hR_eq]; exact dvd_mul_right pk M
      exact (Nat.dvd_add_right hdvd_R).mp hdvd_sum
    have hpk_le_y : pk ≤ y := Nat.le_of_dvd hy_pos hpk_dvd_y
    have hpk_lt_2Q' : pk < 2 * Q' := by omega
    have hpk_mul_lt_R : pk * (pk - 1) < R := by
      calc pk * (pk - 1) < 2 * Q' * (pk - 1) :=
            Nat.mul_lt_mul_of_pos_right hpk_lt_2Q' (by omega)
        _ = 2 * Q := by rw [hQ_eq]; ring
        _ < R := h2Q_lt_R
    have hpk_le_M : pk ≤ M := by
      rw [hR_eq] at hpk_mul_lt_R
      have hlt : pk - 1 < M := Nat.lt_of_mul_lt_mul_left hpk_mul_lt_R
      omega
    have hpk_ne_M : pk ≠ M := by
      intro heq
      have hdvd_M : pk ∣ M := heq ▸ dvd_rfl
      dsimp only [M] at hdvd_M
      have hdvd_exists : ∀ s : Finset ℕ, pk ∣ ∏ p ∈ s, p → ∃ q ∈ s, pk ∣ q := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => intro h; exact absurd (Nat.dvd_one.mp h) hpk_pr.ne_one
        | cons a s _ ih =>
          rw [Finset.prod_cons]
          intro h
          rcases hpk_pr.dvd_mul.mp h with h1 | h2
          · exact ⟨a, Finset.mem_cons_self a s, h1⟩
          · obtain ⟨q, hqs, hq⟩ := ih h2
            exact ⟨q, Finset.mem_cons_of_mem hqs, hq⟩
      obtain ⟨q, hq_er, hpk_dvd_q⟩ := hdvd_exists _ hdvd_M
      have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_er)
      have hne := (Finset.mem_erase.mp hq_er).1
      exact hne ((Nat.prime_dvd_prime_iff_eq hpk_pr hq_pr).mp hpk_dvd_q).symm
    have hpk_lt_M : pk < M := lt_of_le_of_ne hpk_le_M hpk_ne_M
    change pk ^ 2 < R
    rw [hR_eq, sq]
    exact Nat.mul_lt_mul_of_pos_left hpk_lt_M hpk_pr.pos
  · right
    rw [satisfiesSmallComponentRelGreatest_def]
    have h2Q'_le_x : 2 * Q' ≤ x := by omega
    have hR_ge : 2 * Q + 2 * Q' ≤ R := by omega
    set α : ℝ := 2 / ((pk - 1 : ℕ) : ℝ)
    have hpk1_pos : (0 : ℝ) < ((pk - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < pk - 1)
    have hα_pos : 0 < α := div_pos two_pos hpk1_pos
    have hH_ge : 2 + α ≤ n.abundancyEulerProd := by
      rw [hH_eq]
      have hQ_r : (Q : ℝ) = (Q' : ℝ) * ((pk - 1 : ℕ) : ℝ) := by exact_mod_cast hQ_eq
      have hR_ge_r : 2 * (Q : ℝ) + 2 * (Q' : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
      have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
      have hQ'_pos_r : (0 : ℝ) < (Q' : ℝ) := Nat.cast_pos.mpr hQ'_pos
      rw [le_div_iff₀ hQ_pos_r]
      dsimp only [α]
      have hmul : (2 + 2 / ((pk - 1 : ℕ) : ℝ)) * (Q : ℝ) = 2 * (Q : ℝ) + 2 * (Q' : ℝ) := by
        rw [hQ_r]; field_simp [hpk1_pos.ne']
      linarith
    obtain ⟨p, hp_mem, hp_lt⟩ := generalized_puchta_bound hn hα_pos hH_ge
    have hterm1 : 2 * ((k : ℝ) + 2 + (n.minFac : ℝ)) / α =
        ((k + 2 + n.minFac : ℕ) : ℝ) * ((pk - 1 : ℕ) : ℝ) := by
      dsimp only [α]; push_cast; field_simp [hpk1_pos.ne']
    have hterm2 : (k : ℝ) * ((k : ℝ) + 1) ≤
        ((k + 2 + n.minFac : ℕ) : ℝ) * ((pk - 1 : ℕ) : ℝ) := by
      have hk_le_pk1 : (k : ℝ) + 1 ≤ ((pk - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + 1 ≤ pk - 1)
      have hk_le_lhs : (k : ℝ) ≤ ((k + 2 + n.minFac : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k ≤ k + 2 + n.minFac)
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have hlhs_nn : (0 : ℝ) ≤ ((k + 2 + n.minFac : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul hk_le_lhs hk_le_pk1 hk1_nn hlhs_nn
    have hmax_eq : max (2 * ((k : ℝ) + 2 + (n.minFac : ℝ)) / α) ((k : ℝ) * ((k : ℝ) + 1)) =
        ((k + 2 + n.minFac : ℕ) : ℝ) * ((pk - 1 : ℕ) : ℝ) := by
      rw [hterm1]
      exact max_eq_left hterm2
    rw [hmax_eq] at hp_lt
    refine ⟨hn.pos, p, hp_mem, ?_⟩
    have hlt_r : ((p ^ (n.factorization p + 1) : ℕ) : ℝ) <
        (((k + 2 + n.minFac) * (pk - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact hp_lt
    exact Nat.cast_lt.mp hlt_r

/-- **Proposition 16** (unfolded canonical form, Equations (14)–(15)). -/
theorem odd_primitiveNonDeficient_greatestPrimeFactor_or_small_component {n : ℕ}
    (hOdd : Odd n) (hn : n.PrimitiveNonDeficient) :
    (n.greatestPrimeFactor : ℝ) < Real.sqrt ((radical n : ℕ) : ℝ) ∨
      ∃ p ∈ n.primeFactors,
        p ^ (n.factorization p + 1) <
          (n.primeFactors.card + 2 + n.minFac) * (n.greatestPrimeFactor - 1) := by
  rcases odd_primitiveNonDeficient_dichotomy hOdd hn with h1 | h2
  · exact Or.inl ((satisfiesSmallGreatestPrime_def n).mp h1).2
  · exact Or.inr ((satisfiesSmallComponentRelGreatest_def n).mp h2).2

/-- **Proposition 16** (indexed prime-power form, Equations (14)–(15)). -/
theorem odd_primitiveNonDeficient_dichotomy_indexed {k : ℕ} (hk : 0 < k)
    {p a : Fin k → ℕ} (hp : ∀ i, (p i).Prime) (hmono : StrictMono p) (ha : ∀ i, 1 ≤ a i)
    (hOdd : Odd (∏ i : Fin k, p i ^ a i))
    (hprim : (∏ i : Fin k, p i ^ a i).PrimitiveNonDeficient) :
    (p ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : ℝ) < Real.sqrt ((∏ i : Fin k, p i : ℕ) : ℝ) ∨
      ∃ j : Fin k,
        p j ^ (a j + 1) <
          (k + 2 + p ⟨0, hk⟩) * (p ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ - 1) := by
  rcases odd_primitiveNonDeficient_greatestPrimeFactor_or_small_component hOdd hprim with h1 | h2
  · left
    rwa [greatestPrimeFactor_prod_prime_pow hk hp hmono ha,
      radical_prod_prime_pow hp hmono.injective ha] at h1
  · right
    obtain ⟨q, hq_mem, hq_lt⟩ := h2
    rw [primeFactors_prod_prime_pow hp ha] at hq_mem
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq_mem
    rw [factorization_prod_prime_pow_apply hp hmono.injective j,
      card_primeFactors_prod_prime_pow hp hmono.injective ha,
      minFac_prod_prime_pow hk hp hmono ha,
      greatestPrimeFactor_prod_prime_pow hk hp hmono ha] at hq_lt
    exact ⟨j, hq_lt⟩

end Proposition16

section NielsenCorollary

/-- **Section 1, Equations (2)–(3)**: if $n > 0$ has $k = \omega(n) > 0$ distinct prime factors
and satisfies Nielsen's bound $n < R(n)^{2^k - 1}$, then some prime factor $p \mid n$ satisfies
$p^{v_p(n)+1} < R(n)^{2^k / k}$. -/
theorem exists_prime_pow_lt_radical_rpow_of_lt_radical_pow {n : ℕ} (hn : n ≠ 0)
    (hk : 0 < n.primeFactors.card) (hn_lt : n < radical n ^ (2 ^ n.primeFactors.card - 1)) :
    ∃ p ∈ n.primeFactors,
      ((p ^ (n.factorization p + 1) : ℕ) : ℝ) <
        ((radical n : ℕ) : ℝ) ^
          (((2 ^ n.primeFactors.card : ℕ) : ℝ) / (n.primeFactors.card : ℝ)) := by
  set k : ℕ := n.primeFactors.card
  set R : ℕ := radical n
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1) = n * R := by
    have h1 : ∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1) =
        (∏ p ∈ n.primeFactors, p ^ n.factorization p) * (∏ p ∈ n.primeFactors, p) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ pow_succ p (n.factorization p)
    have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    rw [h1, hfac, ← Nat.radical_eq_prod_primeFactors]
  have hprod_lt : ∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1) < R ^ (2 ^ k) := by
    rw [hprod_eq]
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hR_pos : 0 < R := Nat.radical_pos n
    calc n * R < R ^ (2 ^ k - 1) * R := Nat.mul_lt_mul_of_pos_right hn_lt hR_pos
      _ = R ^ (2 ^ k - 1 + 1) := (pow_succ R (2 ^ k - 1)).symm
      _ = R ^ (2 ^ k) := by rw [Nat.sub_add_cancel h2k_pos]
  set B : ℝ := ((R : ℕ) : ℝ) ^ (((2 ^ k : ℕ) : ℝ) / (k : ℝ))
  have hR_pos_r : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.radical_pos n)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hR_pos_r _
  have hBk_eq : B ^ k = ((R ^ (2 ^ k) : ℕ) : ℝ) := by
    dsimp only [B]
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos_r.le, div_mul_cancel₀ _ hk_ne,
      Real.rpow_natCast, Nat.cast_pow]
  by_contra! hall
  have hprod_ge : B ^ k ≤ ∏ p ∈ n.primeFactors, ((p ^ (n.factorization p + 1) : ℕ) : ℝ) := by
    rw [show B ^ k = ∏ _p ∈ n.primeFactors, B by rw [Finset.prod_const]]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hB_pos.le) hall
  rw [← Nat.cast_prod, hBk_eq] at hprod_ge
  have hprod_lt_r : ((∏ p ∈ n.primeFactors, p ^ (n.factorization p + 1) : ℕ) : ℝ) <
      ((R ^ (2 ^ k) : ℕ) : ℝ) := Nat.cast_lt.mpr hprod_lt
  linarith

end NielsenCorollary

section ConcreteWitnesses

private lemma abundancyIndex_mul_three_pow {p1 p2 p3 a1 a2 a3 : ℕ}
    (h12 : p1.Coprime p2) (h13 : p1.Coprime p3) (h23 : p2.Coprime p3) :
    (p1 ^ a1 * p2 ^ a2 * p3 ^ a3).abundancyIndex =
      (p1 ^ a1).abundancyIndex * (p2 ^ a2).abundancyIndex * (p3 ^ a3).abundancyIndex := by
  have c12 : (p1 ^ a1).Coprime (p2 ^ a2) := h12.pow a1 a2
  have c12_3 : (p1 ^ a1 * p2 ^ a2).Coprime (p3 ^ a3) := (h13.pow a1 a3).mul_left (h23.pow a2 a3)
  rw [c12_3.abundancyIndex_mul, c12.abundancyIndex_mul]

private lemma abundancyIndex_mul_four {a b c d : ℕ}
    (h1 : a.Coprime b) (h2 : a.Coprime c) (h3 : a.Coprime d)
    (h4 : b.Coprime c) (h5 : b.Coprime d) (h6 : c.Coprime d) :
    (a * b * c * d).abundancyIndex =
      a.abundancyIndex * b.abundancyIndex * c.abundancyIndex * d.abundancyIndex := by
  have hab_c : (a * b).Coprime c := h2.mul_left h4
  have habc_d : (a * b * c).Coprime d := (h3.mul_left h5).mul_left h6
  rw [habc_d.abundancyIndex_mul, hab_c.abundancyIndex_mul, h1.abundancyIndex_mul]

private lemma abundancyIndex_mul_four_pow {p1 p2 p3 p4 a1 a2 a3 a4 : ℕ}
    (h12 : p1.Coprime p2) (h13 : p1.Coprime p3) (h14 : p1.Coprime p4)
    (h23 : p2.Coprime p3) (h24 : p2.Coprime p4) (h34 : p3.Coprime p4) :
    (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).abundancyIndex =
      (p1 ^ a1).abundancyIndex * (p2 ^ a2).abundancyIndex * (p3 ^ a3).abundancyIndex *
        (p4 ^ a4).abundancyIndex :=
  abundancyIndex_mul_four (h12.pow a1 a2) (h13.pow a1 a3) (h14.pow a1 a4)
    (h23.pow a2 a3) (h24.pow a2 a4) (h34.pow a3 a4)

private lemma abundancyIndex_mul_five_pow {p1 p2 p3 p4 p5 a1 a2 a3 a4 a5 : ℕ}
    (h12 : p1.Coprime p2) (h13 : p1.Coprime p3) (h14 : p1.Coprime p4) (h15 : p1.Coprime p5)
    (h23 : p2.Coprime p3) (h24 : p2.Coprime p4) (h25 : p2.Coprime p5)
    (h34 : p3.Coprime p4) (h35 : p3.Coprime p5) (h45 : p4.Coprime p5) :
    (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).abundancyIndex =
      (p1 ^ a1).abundancyIndex * (p2 ^ a2).abundancyIndex * (p3 ^ a3).abundancyIndex *
        (p4 ^ a4).abundancyIndex * (p5 ^ a5).abundancyIndex := by
  have c1234_5 : (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Coprime (p5 ^ a5) :=
    (((h15.pow a1 a5).mul_left (h25.pow a2 a5)).mul_left (h35.pow a3 a5)).mul_left (h45.pow a4 a5)
  rw [c1234_5.abundancyIndex_mul, abundancyIndex_mul_four_pow h12 h13 h14 h23 h24 h34]

/-- **Section 1 counterexample (`main.tex:105`)**: $n = 3^7 \cdot 7^4 \cdot 13^3 \cdot 19^2 =
4164647056479$ is an odd primitive non-deficient number with $R(n) = 5187$, while every prime
factor $p \mid n$ satisfies $p^{v_p(n)+1} \ge 6561 > R(n)$ (showing $2R$ cannot be replaced by
$R$ in Conjecture 1). -/
theorem counterexample_without_factor_two :
    let n : ℕ := 3 ^ 7 * 7 ^ 4 * 13 ^ 3 * 19 ^ 2
    n = 4164647056479 ∧ Odd n ∧ n.PrimitiveNonDeficient ∧ radical n = 5187 ∧
      ∀ p ∈ n.primeFactors, radical n < p ^ (n.factorization p + 1) := by
  set n : ℕ := 3 ^ 7 * 7 ^ 4 * 13 ^ 3 * 19 ^ 2
  have hn_eq : n = 4164647056479 := by norm_num [n]
  have hn_odd : Odd n := by rw [hn_eq]; exact ⟨2082323528239, by norm_num⟩
  have hn_pos : 0 < n := by omega
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hpf : n.primeFactors = {3, 7, 13, 19} := by
    have h1 : n = ∏ i : Fin 4, (![3, 7, 13, 19] i) ^ (![7, 4, 3, 2] i) := by
      rw [Fin.prod_univ_four]; rfl
    rw [h1, primeFactors_prod_prime_pow (fun i ↦ by fin_cases i <;> decide)
      (fun i ↦ by fin_cases i <;> decide)]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hrad : radical n = 5187 := by
    rw [Nat.radical_eq_prod_primeFactors, hpf,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide)]
    norm_num
  have hfac : n.factorization 3 = 7 ∧ n.factorization 7 = 4 ∧
      n.factorization 13 = 3 ∧ n.factorization 19 = 2 := by
    have h1 : n = ∏ i : Fin 4, (![3, 7, 13, 19] i) ^ (![7, 4, 3, 2] i) := by
      rw [Fin.prod_univ_four]; rfl
    have hp : ∀ i : Fin 4, (![3, 7, 13, 19] i).Prime := fun i ↦ by fin_cases i <;> decide
    have hinj : Function.Injective (![3, 7, 13, 19] : Fin 4 → ℕ) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [h1] using factorization_prod_prime_pow_apply (a := ![7, 4, 3, 2]) hp hinj 0
    · simpa [h1] using factorization_prod_prime_pow_apply (a := ![7, 4, 3, 2]) hp hinj 1
    · simpa [h1] using factorization_prod_prime_pow_apply (a := ![7, 4, 3, 2]) hp hinj 2
    · simpa [h1] using factorization_prod_prime_pow_apply (a := ![7, 4, 3, 2]) hp hinj 3
  have hI_ge2 : 2 ≤ n.abundancyIndex := by
    dsimp only [n]
    rw [abundancyIndex_mul_four (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
      hp3.abundancyIndex_pow_eq_sub_div 7, hp7.abundancyIndex_pow_eq_sub_div 4,
      hp13.abundancyIndex_pow_eq_sub_div 3, hp19.abundancyIndex_pow_eq_sub_div 2]
    norm_num
  have hprim : n.PrimitiveNonDeficient := by
    rw [Nat.primitiveNonDeficient_iff_div_primeFactors]
    refine ⟨hI_ge2, fun q hq ↦ ?_⟩
    rw [hpf] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · have hdiv : n / 3 = 3 ^ 6 * 7 ^ 4 * 13 ^ 3 * 19 ^ 2 := by rw [hn_eq]; norm_num
      rw [hdiv, Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
        abundancyIndex_mul_four (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide),
        hp3.abundancyIndex_pow_eq_sub_div 6, hp7.abundancyIndex_pow_eq_sub_div 4,
        hp13.abundancyIndex_pow_eq_sub_div 3, hp19.abundancyIndex_pow_eq_sub_div 2]
      norm_num
    · have hdiv : n / 7 = 3 ^ 7 * 7 ^ 3 * 13 ^ 3 * 19 ^ 2 := by rw [hn_eq]; norm_num
      rw [hdiv, Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
        abundancyIndex_mul_four (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide),
        hp3.abundancyIndex_pow_eq_sub_div 7, hp7.abundancyIndex_pow_eq_sub_div 3,
        hp13.abundancyIndex_pow_eq_sub_div 3, hp19.abundancyIndex_pow_eq_sub_div 2]
      norm_num
    · have hdiv : n / 13 = 3 ^ 7 * 7 ^ 4 * 13 ^ 2 * 19 ^ 2 := by rw [hn_eq]; norm_num
      rw [hdiv, Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
        abundancyIndex_mul_four (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide),
        hp3.abundancyIndex_pow_eq_sub_div 7, hp7.abundancyIndex_pow_eq_sub_div 4,
        hp13.abundancyIndex_pow_eq_sub_div 2, hp19.abundancyIndex_pow_eq_sub_div 2]
      norm_num
    · have hdiv : n / 19 = 3 ^ 7 * 7 ^ 4 * 13 ^ 3 * 19 ^ 1 := by rw [hn_eq]; norm_num
      rw [hdiv, Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
        abundancyIndex_mul_four (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide),
        hp3.abundancyIndex_pow_eq_sub_div 7, hp7.abundancyIndex_pow_eq_sub_div 4,
        hp13.abundancyIndex_pow_eq_sub_div 3, hp19.abundancyIndex_pow_eq_sub_div 1]
      norm_num
  refine ⟨hn_eq, hn_odd, hprim, hrad, fun p hp ↦ ?_⟩
  rw [hpf] at hp; rw [hrad]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [hfac.1]; norm_num
  · rw [hfac.2.1]; norm_num
  · rw [hfac.2.2.1]; norm_num
  · rw [hfac.2.2.2]; norm_num

/-- **Section 3 remark audit (`main.tex:376`)**: $945 = 3^3 \cdot 5 \cdot 7$ is odd primitive
non-deficient and satisfies **both** Equation (14) ($7 < \sqrt{105}$) and Equation (15)
($5^2 = 25 < (3 + 2 + 3)(7 - 1) = 48$), refuting the passing remark at `main.tex:376` that $945$
fails Equation (15). -/
theorem nine_hundred_forty_five_satisfies_both_dichotomy_bounds :
    945 ∈ setD := by
  have h945 : (945 : ℕ) = ∏ i : Fin 3, (![3, 5, 7] i) ^ (![3, 1, 1] i) := by
    rw [Fin.prod_univ_three]; norm_num
  have hp : ∀ i : Fin 3, (![3, 5, 7] i).Prime := fun i ↦ by fin_cases i <;> decide
  have hmono : StrictMono (![3, 5, 7] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have ha : ∀ i : Fin 3, 1 ≤ (![3, 1, 1] i) := fun i ↦ by fin_cases i <;> decide
  have hpf : (945 : ℕ).primeFactors = {3, 5, 7} := by
    rw [h945, primeFactors_prod_prime_pow hp ha]
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hcard : (945 : ℕ).primeFactors.card = 3 := by
    rw [h945, card_primeFactors_prod_prime_pow hp hmono.injective ha]
  have hrad : radical 945 = 105 := by
    rw [h945, radical_prod_prime_pow hp hmono.injective ha, Fin.prod_univ_three]; norm_num
  have hmf : (945 : ℕ).minFac = 3 := by
    rw [h945, minFac_prod_prime_pow (by decide : 0 < 3) hp hmono ha]; rfl
  have hg : (945 : ℕ).greatestPrimeFactor = 7 := by
    rw [h945, greatestPrimeFactor_prod_prime_pow (by decide : 0 < 3) hp hmono ha]; rfl
  have hfac5 : (945 : ℕ).factorization 5 = 1 := by
    simpa [h945] using factorization_prod_prime_pow_apply (a := ![3, 1, 1]) hp hmono.injective 1
  rw [mem_setD_iff, mem_setCOdd_iff, satisfiesSmallGreatestPrime_iff_sq_lt,
    satisfiesSmallComponentRelGreatest_def]
  refine ⟨⟨by decide, Nat.primitiveNonDeficient_945⟩, ⟨by decide, by rw [hg, hrad]; norm_num⟩,
    ⟨by decide, 5, by rw [hpf]; simp, ?_⟩⟩
  rw [hfac5, hcard, hmf, hg]; norm_num

/-- **Section 3 repair witness**: $7425 = 3^3 \cdot 5^2 \cdot 11$ is an odd primitive
non-deficient number that satisfies Equation (14) ($11 < \sqrt{165}$) and fails Equation (15)
(all components satisfy $p^{a+1} \ge 81 > 80 = (3 + 2 + 3)(11 - 1)$). -/
theorem seven_thousand_four_hundred_twenty_five_satisfies_first_not_second :
    7425 ∈ setCOdd ∧ SatisfiesSmallGreatestPrime 7425 ∧
      ¬ SatisfiesSmallComponentRelGreatest 7425 := by
  have h7425 : (7425 : ℕ) = ∏ i : Fin 3, (![3, 5, 11] i) ^ (![3, 2, 1] i) := by
    rw [Fin.prod_univ_three]; norm_num
  have hp : ∀ i : Fin 3, (![3, 5, 11] i).Prime := fun i ↦ by fin_cases i <;> decide
  have hmono : StrictMono (![3, 5, 11] : Fin 3 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have ha : ∀ i : Fin 3, 1 ≤ (![3, 2, 1] i) := fun i ↦ by fin_cases i <;> decide
  have hpf : (7425 : ℕ).primeFactors = {3, 5, 11} := by
    rw [h7425, primeFactors_prod_prime_pow hp ha]
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hcard : (7425 : ℕ).primeFactors.card = 3 := by
    rw [h7425, card_primeFactors_prod_prime_pow hp hmono.injective ha]
  have hrad : radical 7425 = 165 := by
    rw [h7425, radical_prod_prime_pow hp hmono.injective ha, Fin.prod_univ_three]; norm_num
  have hmf : (7425 : ℕ).minFac = 3 := by
    rw [h7425, minFac_prod_prime_pow (by decide : 0 < 3) hp hmono ha]; rfl
  have hg : (7425 : ℕ).greatestPrimeFactor = 11 := by
    rw [h7425, greatestPrimeFactor_prod_prime_pow (by decide : 0 < 3) hp hmono ha]; rfl
  have hfac3 : (7425 : ℕ).factorization 3 = 3 := by
    simpa [h7425] using factorization_prod_prime_pow_apply (a := ![3, 2, 1]) hp hmono.injective 0
  have hfac5 : (7425 : ℕ).factorization 5 = 2 := by
    simpa [h7425] using factorization_prod_prime_pow_apply (a := ![3, 2, 1]) hp hmono.injective 1
  have hfac11 : (7425 : ℕ).factorization 11 = 1 := by
    simpa [h7425] using factorization_prod_prime_pow_apply (a := ![3, 2, 1]) hp hmono.injective 2
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hprim : (7425 : ℕ).PrimitiveNonDeficient := by
    rw [Nat.primitiveNonDeficient_iff_div_primeFactors]
    have c3_5 : Nat.Coprime 3 5 := by decide
    have c3_11 : Nat.Coprime 3 11 := by decide
    have c5_11 : Nat.Coprime 5 11 := by decide
    refine ⟨?_, fun q hq ↦ ?_⟩
    · rw [show (7425 : ℕ) = 3 ^ 3 * 5 ^ 2 * 11 ^ 1 by norm_num,
        abundancyIndex_mul_three_pow c3_5 c3_11 c5_11,
        hp3.abundancyIndex_pow_eq_sub_div 3, hp5.abundancyIndex_pow_eq_sub_div 2,
        hp11.abundancyIndex_pow_eq_sub_div 1]
      norm_num
    · rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · rw [show (7425 : ℕ) / 3 = 3 ^ 2 * 5 ^ 2 * 11 ^ 1 by norm_num,
          Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
          abundancyIndex_mul_three_pow c3_5 c3_11 c5_11,
          hp3.abundancyIndex_pow_eq_sub_div 2, hp5.abundancyIndex_pow_eq_sub_div 2,
          hp11.abundancyIndex_pow_eq_sub_div 1]
        norm_num
      · rw [show (7425 : ℕ) / 5 = 3 ^ 3 * 5 ^ 1 * 11 ^ 1 by norm_num,
          Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
          abundancyIndex_mul_three_pow c3_5 c3_11 c5_11,
          hp3.abundancyIndex_pow_eq_sub_div 3, hp5.abundancyIndex_pow_eq_sub_div 1,
          hp11.abundancyIndex_pow_eq_sub_div 1]
        norm_num
      · rw [show (7425 : ℕ) / 11 = 3 ^ 3 * 5 ^ 2 by norm_num,
          Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
          (c3_5.pow 3 2).abundancyIndex_mul,
          hp3.abundancyIndex_pow_eq_sub_div 3, hp5.abundancyIndex_pow_eq_sub_div 2]
        norm_num
  refine ⟨mem_setCOdd_iff.mpr ⟨by decide, hprim⟩,
    satisfiesSmallGreatestPrime_iff_sq_lt.mpr ⟨by decide, by rw [hg, hrad]; norm_num⟩, ?_⟩
  rw [satisfiesSmallComponentRelGreatest_def]
  rintro ⟨_, p, hp_mem, hlt⟩
  rw [hpf] at hp_mem; rw [hcard, hmf, hg] at hlt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl
  · rw [hfac3] at hlt; norm_num at hlt
  · rw [hfac5] at hlt; norm_num at hlt
  · rw [hfac11] at hlt; norm_num at hlt

/-- **Section 3 example (`main.tex:376`)**: $4095 = 3^2 \cdot 5 \cdot 7 \cdot 13 \in D$ satisfies
both Equations (14) and (15). -/
theorem four_thousand_ninety_five_satisfies_both : 4095 ∈ setD := by
  have h4095 : (4095 : ℕ) = ∏ i : Fin 4, (![3, 5, 7, 13] i) ^ (![2, 1, 1, 1] i) := by
    rw [Fin.prod_univ_four]; norm_num
  have hp : ∀ i : Fin 4, (![3, 5, 7, 13] i).Prime := fun i ↦ by fin_cases i <;> decide
  have hmono : StrictMono (![3, 5, 7, 13] : Fin 4 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have ha : ∀ i : Fin 4, 1 ≤ (![2, 1, 1, 1] i) := fun i ↦ by fin_cases i <;> decide
  have hpf : (4095 : ℕ).primeFactors = {3, 5, 7, 13} := by
    rw [h4095, primeFactors_prod_prime_pow hp ha]
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hcard : (4095 : ℕ).primeFactors.card = 4 := by
    rw [h4095, card_primeFactors_prod_prime_pow hp hmono.injective ha]
  have hrad : radical 4095 = 1365 := by
    rw [h4095, radical_prod_prime_pow hp hmono.injective ha, Fin.prod_univ_four]; norm_num
  have hmf : (4095 : ℕ).minFac = 3 := by
    rw [h4095, minFac_prod_prime_pow (by decide : 0 < 4) hp hmono ha]; rfl
  have hg : (4095 : ℕ).greatestPrimeFactor = 13 := by
    rw [h4095, greatestPrimeFactor_prod_prime_pow (by decide : 0 < 4) hp hmono ha]; rfl
  have hfac5 : (4095 : ℕ).factorization 5 = 1 := by
    simpa [h4095] using factorization_prod_prime_pow_apply (a := ![2, 1, 1, 1]) hp hmono.injective 1
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hprim : (4095 : ℕ).PrimitiveNonDeficient := by
    rw [Nat.primitiveNonDeficient_iff_div_primeFactors]
    refine ⟨?_, fun q hq ↦ ?_⟩
    · rw [show (4095 : ℕ) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 13 ^ 1 by norm_num,
        abundancyIndex_mul_four (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide),
        hp3.abundancyIndex_pow_eq_sub_div 2, hp5.abundancyIndex_pow_eq_sub_div 1,
        hp7.abundancyIndex_pow_eq_sub_div 1, hp13.abundancyIndex_pow_eq_sub_div 1]
      norm_num
    · rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [show (4095 : ℕ) / 3 = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 13 ^ 1 by norm_num,
          Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
          abundancyIndex_mul_four (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide),
          hp3.abundancyIndex_pow_eq_sub_div 1, hp5.abundancyIndex_pow_eq_sub_div 1,
          hp7.abundancyIndex_pow_eq_sub_div 1, hp13.abundancyIndex_pow_eq_sub_div 1]
        norm_num
      · rw [show (4095 : ℕ) / 5 = 3 ^ 2 * 1 * 7 ^ 1 * 13 ^ 1 by norm_num,
          Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
          abundancyIndex_mul_four (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide),
          hp3.abundancyIndex_pow_eq_sub_div 2, Nat.abundancyIndex_one,
          hp7.abundancyIndex_pow_eq_sub_div 1, hp13.abundancyIndex_pow_eq_sub_div 1]
        norm_num
      · rw [show (4095 : ℕ) / 7 = 3 ^ 2 * 5 ^ 1 * 1 * 13 ^ 1 by norm_num,
          Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
          abundancyIndex_mul_four (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide),
          hp3.abundancyIndex_pow_eq_sub_div 2, hp5.abundancyIndex_pow_eq_sub_div 1,
          Nat.abundancyIndex_one, hp13.abundancyIndex_pow_eq_sub_div 1]
        norm_num
      · rw [show (4095 : ℕ) / 13 = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 1 by norm_num,
          Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
          abundancyIndex_mul_four (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide),
          hp3.abundancyIndex_pow_eq_sub_div 2, hp5.abundancyIndex_pow_eq_sub_div 1,
          hp7.abundancyIndex_pow_eq_sub_div 1, Nat.abundancyIndex_one]
        norm_num
  rw [mem_setD_iff, mem_setCOdd_iff, satisfiesSmallGreatestPrime_iff_sq_lt,
    satisfiesSmallComponentRelGreatest_def]
  refine ⟨⟨by decide, hprim⟩, ⟨by decide, by rw [hg, hrad]; norm_num⟩,
    ⟨by decide, 5, by rw [hpf]; simp, ?_⟩⟩
  rw [hfac5, hcard, hmf, hg]; norm_num

/-- **Section 3 example (`main.tex:376`)**: $n = 3^2 \cdot 5^4 \cdot 11^3 \cdot 137^2 \cdot 31873$
is an odd primitive non-deficient number failing Equation (14) ($31873 > \sqrt{R(n)}$) and
satisfying Equation (15). -/
theorem witness_31873_fails_first_satisfies_second :
    let n : ℕ := 3 ^ 2 * 5 ^ 4 * 11 ^ 3 * 137 ^ 2 * 31873
    n ∈ setCOdd ∧ ¬ SatisfiesSmallGreatestPrime n ∧ SatisfiesSmallComponentRelGreatest n := by
  set n : ℕ := 3 ^ 2 * 5 ^ 4 * 11 ^ 3 * 137 ^ 2 * 31873
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp137 : Nat.Prime 137 := by norm_num
  have hp31873 : Nat.Prime 31873 := by norm_num
  have c3_5 : Nat.Coprime 3 5 := (Nat.coprime_primes hp3 hp5).mpr (by decide)
  have c3_11 : Nat.Coprime 3 11 := (Nat.coprime_primes hp3 hp11).mpr (by decide)
  have c3_137 : Nat.Coprime 3 137 := (Nat.coprime_primes hp3 hp137).mpr (by decide)
  have c3_31873 : Nat.Coprime 3 31873 := (Nat.coprime_primes hp3 hp31873).mpr (by decide)
  have c5_11 : Nat.Coprime 5 11 := (Nat.coprime_primes hp5 hp11).mpr (by decide)
  have c5_137 : Nat.Coprime 5 137 := (Nat.coprime_primes hp5 hp137).mpr (by decide)
  have c5_31873 : Nat.Coprime 5 31873 := (Nat.coprime_primes hp5 hp31873).mpr (by decide)
  have c11_137 : Nat.Coprime 11 137 := (Nat.coprime_primes hp11 hp137).mpr (by decide)
  have c11_31873 : Nat.Coprime 11 31873 := (Nat.coprime_primes hp11 hp31873).mpr (by decide)
  have c137_31873 : Nat.Coprime 137 31873 := (Nat.coprime_primes hp137 hp31873).mpr (by decide)
  have hn_prod : n = ∏ i : Fin 5, (![3, 5, 11, 137, 31873] i) ^ (![2, 4, 3, 2, 1] i) := by
    rw [Fin.prod_univ_five]; dsimp only [n]; norm_num
  have hp : ∀ i : Fin 5, (![3, 5, 11, 137, 31873] i).Prime := fun i ↦ by
    fin_cases i
    · exact hp3
    · exact hp5
    · exact hp11
    · exact hp137
    · exact hp31873
  have hmono : StrictMono (![3, 5, 11, 137, 31873] : Fin 5 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have ha : ∀ i : Fin 5, 1 ≤ (![2, 4, 3, 2, 1] i) := fun i ↦ by fin_cases i <;> decide
  have hpf : n.primeFactors = {3, 5, 11, 137, 31873} := by
    rw [hn_prod, primeFactors_prod_prime_pow hp ha]
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  have hcard : n.primeFactors.card = 5 := by
    rw [hn_prod, card_primeFactors_prod_prime_pow hp hmono.injective ha]
  have hrad : radical n = 720489165 := by
    rw [hn_prod, radical_prod_prime_pow hp hmono.injective ha, Fin.prod_univ_five]; norm_num
  have hmf : n.minFac = 3 := by
    rw [hn_prod, minFac_prod_prime_pow (by decide : 0 < 5) hp hmono ha]; rfl
  have hg : n.greatestPrimeFactor = 31873 := by
    rw [hn_prod, greatestPrimeFactor_prod_prime_pow (by decide : 0 < 5) hp hmono ha]; rfl
  have hfac3 : n.factorization 3 = 2 := by
    simpa [hn_prod] using factorization_prod_prime_pow_apply (a := ![2, 4, 3, 2, 1]) hp
      hmono.injective 0
  have hn_odd : Odd n := by
    dsimp only [n]
    exact (((Odd.mul (by decide : Odd (3 ^ 2)) (by decide : Odd (5 ^ 4))).mul
      (by decide : Odd (11 ^ 3))).mul (by decide : Odd (137 ^ 2))).mul (by decide : Odd 31873)
  have hprim : n.PrimitiveNonDeficient := by
    rw [Nat.primitiveNonDeficient_iff_div_primeFactors]
    refine ⟨?_, fun q hq ↦ ?_⟩
    · dsimp only [n]
      rw [show (31873 : ℕ) = 31873 ^ 1 by ring,
        abundancyIndex_mul_five_pow c3_5 c3_11 c3_137 c3_31873 c5_11 c5_137 c5_31873
          c11_137 c11_31873 c137_31873,
        hp3.abundancyIndex_pow_eq_sub_div 2, hp5.abundancyIndex_pow_eq_sub_div 4,
        hp11.abundancyIndex_pow_eq_sub_div 3, hp137.abundancyIndex_pow_eq_sub_div 2,
        hp31873.abundancyIndex_pow_eq_sub_div 1]
      norm_num
    · rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · have hdiv : n / 3 = 3 ^ 1 * 5 ^ 4 * 11 ^ 3 * 137 ^ 2 * 31873 ^ 1 := by
          dsimp only [n]; norm_num
        rw [hdiv, Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
          abundancyIndex_mul_five_pow c3_5 c3_11 c3_137 c3_31873 c5_11 c5_137 c5_31873
            c11_137 c11_31873 c137_31873,
          hp3.abundancyIndex_pow_eq_sub_div 1, hp5.abundancyIndex_pow_eq_sub_div 4,
          hp11.abundancyIndex_pow_eq_sub_div 3, hp137.abundancyIndex_pow_eq_sub_div 2,
          hp31873.abundancyIndex_pow_eq_sub_div 1]
        norm_num
      · have hdiv : n / 5 = 3 ^ 2 * 5 ^ 3 * 11 ^ 3 * 137 ^ 2 * 31873 ^ 1 := by
          dsimp only [n]; norm_num
        rw [hdiv, Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
          abundancyIndex_mul_five_pow c3_5 c3_11 c3_137 c3_31873 c5_11 c5_137 c5_31873
            c11_137 c11_31873 c137_31873,
          hp3.abundancyIndex_pow_eq_sub_div 2, hp5.abundancyIndex_pow_eq_sub_div 3,
          hp11.abundancyIndex_pow_eq_sub_div 3, hp137.abundancyIndex_pow_eq_sub_div 2,
          hp31873.abundancyIndex_pow_eq_sub_div 1]
        norm_num
      · have hdiv : n / 11 = 3 ^ 2 * 5 ^ 4 * 11 ^ 2 * 137 ^ 2 * 31873 ^ 1 := by
          dsimp only [n]; norm_num
        rw [hdiv, Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
          abundancyIndex_mul_five_pow c3_5 c3_11 c3_137 c3_31873 c5_11 c5_137 c5_31873
            c11_137 c11_31873 c137_31873,
          hp3.abundancyIndex_pow_eq_sub_div 2, hp5.abundancyIndex_pow_eq_sub_div 4,
          hp11.abundancyIndex_pow_eq_sub_div 2, hp137.abundancyIndex_pow_eq_sub_div 2,
          hp31873.abundancyIndex_pow_eq_sub_div 1]
        norm_num
      · have hdiv : n / 137 = 3 ^ 2 * 5 ^ 4 * 11 ^ 3 * 137 ^ 1 * 31873 ^ 1 := by
          dsimp only [n]; norm_num
        rw [hdiv, Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
          abundancyIndex_mul_five_pow c3_5 c3_11 c3_137 c3_31873 c5_11 c5_137 c5_31873
            c11_137 c11_31873 c137_31873,
          hp3.abundancyIndex_pow_eq_sub_div 2, hp5.abundancyIndex_pow_eq_sub_div 4,
          hp11.abundancyIndex_pow_eq_sub_div 3, hp137.abundancyIndex_pow_eq_sub_div 1,
          hp31873.abundancyIndex_pow_eq_sub_div 1]
        norm_num
      · have hdiv : n / 31873 = 3 ^ 2 * 5 ^ 4 * 11 ^ 3 * 137 ^ 2 := by
          dsimp only [n]; norm_num
        rw [hdiv, Nat.deficient_iff_abundancyIndex_lt_two (by positivity),
          abundancyIndex_mul_four_pow c3_5 c3_11 c3_137 c5_11 c5_137 c11_137,
          hp3.abundancyIndex_pow_eq_sub_div 2, hp5.abundancyIndex_pow_eq_sub_div 4,
          hp11.abundancyIndex_pow_eq_sub_div 3, hp137.abundancyIndex_pow_eq_sub_div 2]
        norm_num
  refine ⟨mem_setCOdd_iff.mpr ⟨hn_odd, hprim⟩, ?_, ?_⟩
  · rw [satisfiesSmallGreatestPrime_iff_sq_lt]; rintro ⟨_, hlt⟩
    rw [hg, hrad] at hlt; norm_num at hlt
  · rw [satisfiesSmallComponentRelGreatest_def]
    refine ⟨by positivity, 3, by rw [hpf]; simp, ?_⟩
    rw [hfac3, hcard, hmf, hg]; norm_num

end ConcreteWitnesses

end Papers.arxiv_2005_12115
