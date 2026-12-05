module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mizan R. Khan, Riaz R. Khan, "To count
   clean triangles we count on $imph(n)$", arXiv:2012.11081, https://arxiv.org/abs/2012.11081.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11081.Defs
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Quadratic Congruences and Fixed-Point Counts for Clean Triangles

This module formalizes Section 3.3 ("A pleasant sojourn in the isles of quadratic congruences")
of Mizan R. Khan and Riaz R. Khan, *"To count clean triangles we count on $imph(n)$"*
(`arXiv:2012.11081`):

1. **Solutions to $x^2 \equiv 1 \pmod{n}$**: counts on `Finset.Icc 1 n`
   (all `Odd n`) and `Finset.Ico 1 n` (`Odd n` with `3 ≤ n`), for prime powers `p ^ k` and
   general odd `n`.
2. **Legendre symbol $(-3 / p)$**: evaluation for primes `p > 3` modulo `6`.
3. **Solutions to $x^2 - x + 1 \equiv 0 \pmod{n}$**: elementary Hensel lifting via $4(x^2 - x +
1) = (2x - 1)^2 + 3$ and
   the Chinese Remainder Theorem across all three cases of `Odd n`.
4. **Equivalence with `ipFinset` and `#Fix(g₂, n) = 1`**: equality of `x^2 - x + 1` filter sets
   on `Icc 1 n` and `ipFinset n`, and uniqueness of solutions to `x^2 ≡ 1 [MOD n]` in
   `ipFinset n`.

## Source correspondence

* `main.tex` (`arXiv:2012.11081`):
  - Lemma (, `main.tex:362-372`): `card_sq_eq_one_mod_prime_pow`,
    `card_sq_eq_one_mod_prime_pow_Ico`, `card_sq_eq_one_mod_odd`, `card_sq_eq_one_mod_odd_Ico`.
  - Lemma (`main.tex:404-409`): `legendreSym_neg_three_of_mod_six_eq_one`,
    `legendreSym_neg_three_of_mod_six_eq_five`, `legendreSym_neg_three`.
  - Lemma (, , `main.tex:374-398`):
    `quadCongCountPrimePow`, `card_quadCong_prime_pow`, `card_quadCong_prime_pow_Ico`,
    `card_quadCong_odd_case_i`, `card_quadCong_odd_case_ii`, `card_quadCong_odd_case_iii`,
    plus `Ico` variants for `3 ≤ n`.
  - `IP(n)` equivalence (`main.tex:399-403`): `filter_quadCong_Icc_eq_filter_ipFinset`,
    `filter_quadCong_Ico_eq_filter_ipFinset`.
  - `#Fix(g₂, p^k) = 1` and `#Fix(g₂, n) = 1` (`main.tex:411-419`):
    `card_sq_eq_one_ipFinset_prime_pow`, `card_sq_eq_one_ipFinset_odd`.

## Formalization Notes

In `main.tex:369, 387, 400`, the half-open interval `1 ≤ x < n` is empty at `n = 1` (yielding
`0` rather than `2 ^ ω(1) = 1` and `ipFinset 1 = {1}`). General `Odd n` statements therefore use
`Finset.Icc 1 n` (`1 ≤ x ≤ n`), with `Finset.Ico 1 n` variants proved under `3 ≤ n`.
-/

public section

namespace Papers.arxiv_2012_11081

/-! ### `ZMod` Bridge and Chinese Remainder Multiplicativity -/

section ZModBridge

private lemma card_filter_Icc_eq_card_zmod {n : ℕ} [NeZero n]
    {Q : ℕ → Prop} [DecidablePred Q] (P : ZMod n → Prop) [DecidablePred P]
    (hQP : ∀ x : ℕ, Q x ↔ P (x : ZMod n)) :
    ((Finset.Icc 1 n).filter Q).card = (Finset.univ.filter P).card := by
  have hn : 1 ≤ n := NeZero.pos n
  refine Finset.card_bij (fun x _ ↦ (x : ZMod n)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQP x).mp (Finset.mem_filter.mp hx).2⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂
    have hmod : x₁ % n = x₂ % n := (ZMod.natCast_eq_natCast_iff' x₁ x₂ n).mp heq
    rcases lt_or_eq_of_le hx₁.1.2 with hlt₁ | hx₁eq
    · have hne0 : x₂ % n ≠ 0 := by rw [← hmod, Nat.mod_eq_of_lt hlt₁]; omega
      have hlt₂ : x₂ < n := lt_of_le_of_ne hx₂.1.2 (fun h ↦ hne0 (by simp [h]))
      rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
    · rw [hx₁eq, Nat.mod_self] at hmod
      have hdvd : n ∣ x₂ := Nat.dvd_of_mod_eq_zero hmod.symm
      exact hx₁eq.trans (Nat.le_antisymm hx₂.1.2 (Nat.le_of_dvd (by omega) hdvd)).symm
  · intro u hu
    have huP : P u := (Finset.mem_filter.mp hu).2
    let x : ℕ := if u.val = 0 then n else u.val
    have hval : u.val < n := ZMod.val_lt u
    have hxmem : x ∈ Finset.Icc 1 n := by
      simp only [x, Finset.mem_Icc]
      split_ifs with h0
      · exact ⟨hn, le_rfl⟩
      · exact ⟨Nat.pos_of_ne_zero h0, hval.le⟩
    have hxcast : (x : ZMod n) = u := by
      simp only [x]
      split_ifs with h0
      · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val u, h0, Nat.cast_zero]
      · exact ZMod.natCast_zmod_val u
    exact ⟨x, Finset.mem_filter.mpr ⟨hxmem, (hQP x).mpr (hxcast ▸ huP)⟩, hxcast⟩

private lemma card_filter_equiv_prod {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (e : A ≃ B × C) {P : A → Prop} {Q : B → Prop} {R : C → Prop}
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : ∀ x : A, P x ↔ Q (e x).1 ∧ R (e x).2) :
    (Finset.univ.filter P).card =
      (Finset.univ.filter Q).card * (Finset.univ.filter R).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ hx ↦ e.injective hx) ?_
  · intro x hx
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((h x).mp (Finset.mem_filter.mp hx).2).1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((h x).mp (Finset.mem_filter.mp hx).2).2⟩⟩
  · rintro ⟨b, c⟩ hbc
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hbc
    exact ⟨e.symm (b, c),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h _).mpr (by simpa using hbc)⟩,
      e.apply_symm_apply (b, c)⟩

private lemma filter_sq_eq_one_Ico_eq_Icc {n : ℕ} (hn : 2 ≤ n) :
    (Finset.Ico 1 n).filter (fun x ↦ x ^ 2 ≡ 1 [MOD n]) =
      (Finset.Icc 1 n).filter (fun x ↦ x ^ 2 ≡ 1 [MOD n]) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hx1, hxn⟩, hsq⟩ ↦ ⟨⟨hx1, hxn.le⟩, hsq⟩, fun ⟨⟨hx1, hxn⟩, hsq⟩ ↦ ?_⟩
  refine ⟨⟨hx1, lt_of_le_of_ne hxn ?_⟩, hsq⟩
  intro hxeq
  rw [hxeq] at hsq
  have h01 : 0 ≡ 1 [MOD n] :=
    ((dvd_pow_self n (by decide : 2 ≠ 0)).modEq_zero_nat).symm.trans hsq
  have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos (Nat.modEq_zero_iff_dvd.mp h01.symm)
  omega

private lemma filter_quadCong_Ico_eq_Icc {n : ℕ} (hn : 2 ≤ n) :
    (Finset.Ico 1 n).filter (fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]) =
      (Finset.Icc 1 n).filter (fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hx1, hxn⟩, hq⟩ ↦ ⟨⟨hx1, hxn.le⟩, hq⟩, fun ⟨⟨hx1, hxn⟩, hq⟩ ↦ ?_⟩
  refine ⟨⟨hx1, lt_of_le_of_ne hxn ?_⟩, hq⟩
  intro hxeq
  rw [hxeq] at hq
  have hdvd : (n : ℤ) ∣ (n : ℤ) ^ 2 - n + 1 := Int.modEq_zero_iff_dvd.mp hq
  have hdvd1 : (n : ℤ) ∣ 1 := by
    have hsub := dvd_sub hdvd (dvd_mul_right (n : ℤ) ((n : ℤ) - 1))
    rwa [show ((n : ℤ) ^ 2 - n + 1) - (n : ℤ) * (n - 1) = 1 by ring] at hsub
  have hle : n ≤ 1 := by exact_mod_cast Int.le_of_dvd zero_lt_one hdvd1
  omega

private lemma odd_prime_pow_mul_split {a p k : ℕ} (hn : Odd (p ^ k * a)) (hp : p.Prime)
    (hpa : ¬ p ∣ a) (hk : 0 < k) :
    Odd a ∧ 3 ≤ p ∧ Nat.Coprime (p ^ k) a ∧
      (p ^ k * a).primeFactors = insert p a.primeFactors ∧ p ∉ a.primeFactors := by
  rcases Nat.odd_mul.mp hn with ⟨hpk, ha⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [Nat.odd_iff, Nat.pow_mod] at hpk
    simp [hk.ne'] at hpk
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hcop : Nat.Coprime (p ^ k) a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
  have hpf : (p ^ k * a).primeFactors = insert p a.primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) ha.pos.ne',
      Nat.primeFactors_prime_pow hk.ne' hp, Finset.singleton_union]
  exact ⟨ha, hp3, hcop, hpf, fun hm ↦ hpa (Nat.dvd_of_mem_primeFactors hm)⟩

end ZModBridge

/-! ### Roots of $x^2 \equiv 1 \pmod{n}$ (, `main.tex:362-372`) -/

section RootsOfOne

private lemma zmod_sq_eq_one_iff_natModEq (n x : ℕ) :
    x ^ 2 ≡ 1 [MOD n] ↔ (x : ZMod n) ^ 2 = 1 := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]

private lemma card_sq_eq_one_Icc_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    ((Finset.Icc 1 (a * b)).filter fun x ↦ x ^ 2 ≡ 1 [MOD a * b]).card =
      ((Finset.Icc 1 a).filter fun x ↦ x ^ 2 ≡ 1 [MOD a]).card *
        ((Finset.Icc 1 b).filter fun x ↦ x ^ 2 ≡ 1 [MOD b]).card := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  rw [card_filter_Icc_eq_card_zmod (fun u : ZMod (a * b) ↦ u ^ 2 = 1)
      (zmod_sq_eq_one_iff_natModEq (a * b)),
    card_filter_Icc_eq_card_zmod (fun u : ZMod a ↦ u ^ 2 = 1) (zmod_sq_eq_one_iff_natModEq a),
    card_filter_Icc_eq_card_zmod (fun u : ZMod b ↦ u ^ 2 = 1) (zmod_sq_eq_one_iff_natModEq b)]
  refine card_filter_equiv_prod (ZMod.chineseRemainder hcop).toEquiv fun u ↦ ?_
  constructor
  · intro hu
    have hpow := congrArg (ZMod.chineseRemainder hcop) hu
    rw [map_pow, map_one] at hpow
    exact ⟨congrArg Prod.fst hpow, congrArg Prod.snd hpow⟩
  · rintro ⟨hu1, hu2⟩
    apply (ZMod.chineseRemainder hcop).injective
    ext <;> simpa [map_pow, map_one] using ‹_›

private lemma card_zmod_sq_eq_one_prime_pow {p k : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) :
    (Finset.univ.filter fun u : ZMod (p ^ k) ↦ u ^ 2 = 1).card = 2 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hfilter : (Finset.univ.filter fun u : ZMod (p ^ k) ↦ u ^ 2 = 1) = {1, -1} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hu
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective u
      have hdvd : (p : ℤ) ^ k ∣ (x - 1) * (x + 1) := by
        have h0 : ((x ^ 2 - 1 : ℤ) : ZMod (p ^ k)) = 0 := by push_cast; exact sub_eq_zero.mpr hu
        simpa [Nat.cast_pow, show x ^ 2 - 1 = (x - 1) * (x + 1) by ring] using
          (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - 1) (p ^ k)).mp h0
      by_cases h1 : (p : ℤ) ∣ x - 1
      · have hnot : ¬ (p : ℤ) ∣ x + 1 := fun h2 ↦ by
          have htwo : (p : ℤ) ∣ 2 := by
            simpa [show (x + 1) - (x - 1) = (2 : ℤ) by ring] using dvd_sub h2 h1
          have hle : p ≤ 2 := by exact_mod_cast Int.le_of_dvd (by decide) htwo
          omega
        left
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 1) (p ^ k)).mpr
          (by simpa [Nat.cast_pow] using hpZ.pow_dvd_of_dvd_mul_right k hnot hdvd)
        push_cast at hz
        exact sub_eq_zero.mp hz
      · right
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (x + 1) (p ^ k)).mpr
          (by simpa [Nat.cast_pow] using hpZ.pow_dvd_of_dvd_mul_left k h1 hdvd)
        push_cast at hz
        exact eq_neg_of_add_eq_zero_left hz
    · rintro (rfl | rfl) <;> norm_num
  have hne : (1 : ZMod (p ^ k)) ≠ -1 := fun heq ↦ by
    have h2 : ((2 : ℤ) : ZMod (p ^ k)) = 0 := by
      have hadd : (1 : ZMod (p ^ k)) + 1 = 0 := by nth_rw 2 [heq]; ring
      simpa [one_add_one_eq_two] using hadd
    have hle : p ^ k ≤ 2 := by
      exact_mod_cast Int.le_of_dvd (by decide)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 (p ^ k)).mp h2)
    have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    omega
  rw [hfilter, Finset.card_pair hne]

/-- For an odd prime `p ≥ 3` and `k ≥ 1`, there are `2` solutions to `x ^ 2 ≡ 1 [MOD p ^ k]`
in `1 ≤ x ≤ p ^ k` (, `main.tex:362-366`). -/
theorem card_sq_eq_one_mod_prime_pow {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) :
    ((Finset.Icc 1 (p ^ k)).filter fun x ↦ x ^ 2 ≡ 1 [MOD p ^ k]).card = 2 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [card_filter_Icc_eq_card_zmod (fun u : ZMod (p ^ k) ↦ u ^ 2 = 1)
    (zmod_sq_eq_one_iff_natModEq (p ^ k))]
  exact card_zmod_sq_eq_one_prime_pow hp hp3 hk

/-- Half-open interval `1 ≤ x < p ^ k` version of `card_sq_eq_one_mod_prime_pow`
(`main.tex:365`). -/
theorem card_sq_eq_one_mod_prime_pow_Ico {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) :
    ((Finset.Ico 1 (p ^ k)).filter fun x ↦ x ^ 2 ≡ 1 [MOD p ^ k]).card = 2 := by
  have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
  rw [filter_sq_eq_one_Ico_eq_Icc (by omega)]
  exact card_sq_eq_one_mod_prime_pow hp hp3 hk

/-- For any odd `n`, the number of solutions to `x ^ 2 ≡ 1 [MOD n]` in `1 ≤ x ≤ n` equals
`2 ^ n.primeFactors.card` (, `main.tex:367-372`). -/
theorem card_sq_eq_one_mod_odd {n : ℕ} (hn : Odd n) :
    ((Finset.Icc 1 n).filter fun x ↦ x ^ 2 ≡ 1 [MOD n]).card = 2 ^ n.primeFactors.card := by
  induction n using Nat.recOnPrimePow with
  | zero => simp at hn
  | one =>
    have hfilt : (Finset.Icc 1 1).filter (fun x ↦ x ^ 2 ≡ 1 [MOD 1]) = {1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ by omega, fun hx ↦ by subst hx; simp [Nat.modEq_one]⟩
    rw [hfilt, Finset.card_singleton, Nat.primeFactors_one, Finset.card_empty, pow_zero]
  | prime_pow_mul a p k hp hpa hk ih =>
    obtain ⟨ha_odd, hp3, hcop, hpf, hp_not_mem⟩ := odd_prime_pow_mul_split hn hp hpa hk
    rw [card_sq_eq_one_Icc_mul (Nat.one_le_pow k p hp.pos) ha_odd.pos hcop,
      card_sq_eq_one_mod_prime_pow hp hp3 hk, ih ha_odd,
      hpf, Finset.card_insert_of_notMem hp_not_mem, pow_succ']

/-- Half-open interval `1 ≤ x < n` version of `card_sq_eq_one_mod_odd` for odd `n ≥ 3`
(`main.tex:369`). -/
theorem card_sq_eq_one_mod_odd_Ico {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    ((Finset.Ico 1 n).filter fun x ↦ x ^ 2 ≡ 1 [MOD n]).card = 2 ^ n.primeFactors.card := by
  rw [filter_sq_eq_one_Ico_eq_Icc (by omega)]
  exact card_sq_eq_one_mod_odd hn

end RootsOfOne

/-! ### Legendre Symbol `(-3 / p)` (`main.tex:404-409`) -/

section LegendreNegThree

/-- For a prime `p > 3`, `legendreSym p (-3) = legendreSym 3 p`. -/
theorem legendreSym_neg_three_eq_three {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    legendreSym p (-3) = legendreSym 3 p := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp2)
  have hneg : legendreSym p (-3) = ZMod.χ₄ p * legendreSym p 3 := by
    simpa using legendreSym.at_neg (p := p) hp2 3
  have hqr : legendreSym p 3 = (-1) ^ (3 / 2 * (p / 2)) * legendreSym 3 p :=
    legendreSym.quadratic_reciprocity' (by decide : 3 ≠ 2) hp2
  have hchi : ZMod.χ₄ p = (-1) ^ (p / 2) := ZMod.χ₄_eq_neg_one_pow hp_mod2
  rw [hneg, hqr, hchi, show 3 / 2 * (p / 2) = p / 2 by omega, ← mul_assoc, ← pow_two,
    ← pow_mul, mul_comm (p / 2) 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- For a prime `p > 3` with `p % 6 = 1`, `legendreSym p (-3) = 1` (`main.tex:407`). -/
theorem legendreSym_neg_three_of_mod_six_eq_one {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (h : p % 6 = 1) :
    legendreSym p (-3) = 1 := by
  rw [legendreSym_neg_three_eq_three hp, legendreSym.mod,
    show (p : ℤ) % ((3 : ℕ) : ℤ) = 1 by omega, legendreSym.at_one]

/-- For a prime `p > 3` with `p % 6 = 5`, `legendreSym p (-3) = -1` (`main.tex:407`). -/
theorem legendreSym_neg_three_of_mod_six_eq_five {p : ℕ} [Fact p.Prime]
    (hp : 3 < p) (h : p % 6 = 5) :
    legendreSym p (-3) = -1 := by
  rw [legendreSym_neg_three_eq_three hp, legendreSym.mod,
    show (p : ℤ) % ((3 : ℕ) : ℤ) = 2 by omega, legendreSym.eq_neg_one_iff]
  decide

/-- Combined evaluation of `legendreSym p (-3)` for primes `p > 3` (`main.tex:404-409`). -/
theorem legendreSym_neg_three {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    legendreSym p (-3) = if p % 6 = 1 then 1 else -1 := by
  have hp_prime : p.Prime := Fact.out
  have hndvd2 : ¬ 2 ∣ p := fun h ↦ by have := hp_prime.eq_one_or_self_of_dvd 2 h; omega
  have hndvd3 : ¬ 3 ∣ p := fun h ↦ by have := hp_prime.eq_one_or_self_of_dvd 3 h; omega
  have h6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases h6 with h1 | h5
  · simp [h1, legendreSym_neg_three_of_mod_six_eq_one hp h1]
  · simp [h5, legendreSym_neg_three_of_mod_six_eq_five hp h5]

end LegendreNegThree

/-! ### Roots of $x^2 - x + 1 \equiv 0 \pmod{n}$
-/

section QuadraticCongruence

/-- Number of solutions `x` with `1 ≤ x ≤ p ^ k` to `x ^ 2 - x + 1 ≡ 0 [ZMOD p ^ k]`
(`N_{p^k}(x^2 - x + 1)` in `main.tex:376`). -/
def quadCongCountPrimePow (p k : ℕ) : ℕ :=
  ((Finset.Icc 1 (p ^ k)).filter fun x : ℕ ↦
    ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (p ^ k : ℤ)]).card

/-- Definitional unfolding of `quadCongCountPrimePow`. -/
theorem quadCongCountPrimePow_def (p k : ℕ) :
    quadCongCountPrimePow p k =
      ((Finset.Icc 1 (p ^ k)).filter fun x : ℕ ↦
        ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (p ^ k : ℤ)]).card := by
  rfl

private lemma quadCongCountPrimePow_eq_Icc (p k : ℕ) :
    quadCongCountPrimePow p k =
      ((Finset.Icc 1 (p ^ k)).filter fun x : ℕ ↦
        ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD ((p ^ k : ℕ) : ℤ)]).card := by
  rw [quadCongCountPrimePow_def]
  simp only [Nat.cast_pow]

private lemma zmod_quadCong_iff_intModEq (n x : ℕ) :
    ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)] ↔ (x : ZMod n) ^ 2 - (x : ZMod n) + 1 = 0 := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp

private lemma pow_dvd_quad_iff {p k : ℕ} (z : ℤ) :
    (p : ℤ) ^ k ∣ z ^ 2 - z + 1 ↔ (z : ZMod (p ^ k)) ^ 2 - (z : ZMod (p ^ k)) + 1 = 0 := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

private lemma card_quadCong_Icc_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    ((Finset.Icc 1 (a * b)).filter fun x : ℕ ↦
      ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD ((a * b : ℕ) : ℤ)]).card =
        ((Finset.Icc 1 a).filter fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (a : ℤ)]).card *
          ((Finset.Icc 1 b).filter fun x : ℕ ↦
            ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (b : ℤ)]).card := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  rw [card_filter_Icc_eq_card_zmod (fun u : ZMod (a * b) ↦ u ^ 2 - u + 1 = 0)
      (zmod_quadCong_iff_intModEq (a * b)),
    card_filter_Icc_eq_card_zmod (fun u : ZMod a ↦ u ^ 2 - u + 1 = 0)
      (zmod_quadCong_iff_intModEq a),
    card_filter_Icc_eq_card_zmod (fun u : ZMod b ↦ u ^ 2 - u + 1 = 0)
      (zmod_quadCong_iff_intModEq b)]
  refine card_filter_equiv_prod (ZMod.chineseRemainder hcop).toEquiv fun u ↦ ?_
  constructor
  · intro hu
    have hmap := congrArg (ZMod.chineseRemainder hcop) hu
    simp only [map_add, map_sub, map_pow, map_one, map_zero] at hmap
    exact ⟨congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩
  · rintro ⟨hu1, hu2⟩
    apply (ZMod.chineseRemainder hcop).injective
    ext <;> simpa [map_add, map_sub, map_pow, map_one, map_zero] using ‹_›

private lemma not_dvd_two_mul_sub_one_of_dvd_quad {p : ℕ} (hp3 : 3 < p)
    {x : ℤ} (hx : (p : ℤ) ∣ x ^ 2 - x + 1) : ¬ (p : ℤ) ∣ 2 * x - 1 := fun hdvd ↦ by
  have h4 : (p : ℤ) ∣ (2 * x - 1) ^ 2 + 3 := by
    rw [show (2 * x - 1) ^ 2 + 3 = 4 * (x ^ 2 - x + 1) by ring]
    exact dvd_mul_of_dvd_right hx 4
  have h3 : (p : ℤ) ∣ 3 := by simpa using dvd_sub h4 (dvd_pow hdvd (by decide : 2 ≠ 0))
  have hle : p ≤ 3 := by exact_mod_cast Int.le_of_dvd (by decide) h3
  omega

private lemma quadCongCountPrimePow_three_pow_ge_two {k : ℕ} (hk : 2 ≤ k) :
    quadCongCountPrimePow 3 k = 0 := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  rw [quadCongCountPrimePow_eq_Icc,
    card_filter_Icc_eq_card_zmod (fun u : ZMod (3 ^ k) ↦ u ^ 2 - u + 1 = 0)
      (zmod_quadCong_iff_intModEq (3 ^ k)),
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ hu
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective u
  have h9 : (9 : ℤ) ∣ x ^ 2 - x + 1 :=
    (show (9 : ℤ) ∣ (3 : ℤ) ^ k by exact_mod_cast pow_dvd_pow 3 hk).trans
      ((pow_dvd_quad_iff x).mpr hu)
  have h4 : (9 : ℤ) ∣ (2 * x - 1) ^ 2 + 3 := by
    rw [show (2 * x - 1) ^ 2 + 3 = 4 * (x ^ 2 - x + 1) by ring]
    exact dvd_mul_of_dvd_right h9 4
  have h3lin : (3 : ℤ) ∣ 2 * x - 1 := by
    have h3sq : (3 : ℤ) ∣ (2 * x - 1) ^ 2 := by
      simpa using dvd_sub ((by decide : (3 : ℤ) ∣ 9).trans h4) (dvd_refl (3 : ℤ))
    have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
    exact (hp3.dvd_or_dvd (by simpa [sq] using h3sq)).elim id id
  have h9sq : (9 : ℤ) ∣ (2 * x - 1) ^ 2 := by
    simpa [sq, show (9 : ℤ) = 3 * 3 by norm_num] using mul_dvd_mul h3lin h3lin
  exact False.elim (by simpa using dvd_sub h4 h9sq)

private lemma card_zmod_quadCong_prime {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (Finset.univ.filter fun u : ZMod p ↦ u ^ 2 - u + 1 = 0).card =
      if p % 6 = 1 then 2 else 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := fun h2z ↦ by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h2z)
    omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2ne h2ne
  let f : ZMod p → ZMod p := fun u ↦ 2 * u - 1
  have hf_bij : Function.Bijective f :=
    Function.bijective_iff_has_inverse.mpr ⟨fun v ↦ (v + 1) * (2 : ZMod p)⁻¹,
      fun u ↦ by
        simp only [f]
        rw [sub_add_cancel, mul_comm (2 : ZMod p) u, mul_assoc,
          ZMod.mul_inv_of_unit _ (isUnit_iff_ne_zero.mpr h2ne), mul_one],
      fun v ↦ by
        simp only [f]
        rw [mul_left_comm, ZMod.mul_inv_of_unit _ (isUnit_iff_ne_zero.mpr h2ne), mul_one,
          add_sub_cancel_right]⟩
  have hcard_eq :
      (Finset.univ.filter fun u : ZMod p ↦ u ^ 2 - u + 1 = 0).card =
        (Finset.univ.filter fun v : ZMod p ↦ v ^ 2 = ((-3 : ℤ) : ZMod p)).card := by
    refine Finset.card_bij (fun u _ ↦ f u) ?_ (fun _ _ _ _ h ↦ hf_bij.1 h) ?_
    · intro u hu
      have h4 : (4 : ZMod p) * (u ^ 2 - u + 1) = (f u) ^ 2 + 3 := by simp only [f]; ring
      rw [(Finset.mem_filter.mp hu).2, mul_zero] at h4
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      push_cast
      exact eq_neg_of_add_eq_zero_left h4.symm
    · intro v hv
      obtain ⟨u, rfl⟩ := hf_bij.2 v
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have h4 : (4 : ZMod p) * (u ^ 2 - u + 1) = (f u) ^ 2 + 3 := by simp only [f]; ring
      rw [(Finset.mem_filter.mp hv).2] at h4
      have h4z : (4 : ZMod p) * (u ^ 2 - u + 1) = 0 := by rw [h4]; push_cast; ring
      exact (mul_eq_zero.mp h4z).resolve_left h4ne
  have hset_eq :
      (Finset.univ.filter fun v : ZMod p ↦ v ^ 2 = ((-3 : ℤ) : ZMod p)) =
        {v : ZMod p | v ^ 2 = ((-3 : ℤ) : ZMod p)}.toFinset := by ext v; simp
  have hls := legendreSym.card_sqrts p hp2 (-3)
  rw [← hset_eq, legendreSym_neg_three hp3] at hls
  rw [hcard_eq]
  by_cases h6 : p % 6 = 1 <;> simp only [h6, ite_true, ite_false] at hls ⊢
  · exact_mod_cast (by linarith :
      ((Finset.univ.filter fun v : ZMod p ↦ v ^ 2 = ((-3 : ℤ) : ZMod p)).card : ℤ) = 2)
  · exact_mod_cast (by linarith :
      ((Finset.univ.filter fun v : ZMod p ↦ v ^ 2 = ((-3 : ℤ) : ZMod p)).card : ℤ) = 0)

private lemma card_zmod_quadCong_prime_pow_succ {p k : ℕ} [Fact p.Prime]
    [NeZero (p ^ (k + 1))] [NeZero (p ^ k)] (hp3 : 3 < p) (hk : 1 ≤ k) :
    (Finset.univ.filter fun u : ZMod (p ^ (k + 1)) ↦ u ^ 2 - u + 1 = 0).card =
      (Finset.univ.filter fun u : ZMod (p ^ k) ↦ u ^ 2 - u + 1 = 0).card := by
  have hp : p.Prime := Fact.out
  let π : ZMod (p ^ (k + 1)) →+* ZMod (p ^ k) :=
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
  refine Finset.card_bij (fun y _ ↦ π y) ?_ ?_ ?_
  · intro y hy
    have hy0 := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    calc π y ^ 2 - π y + 1 = π (y ^ 2 - y + 1) := by simp [map_add, map_sub, map_pow, map_one]
      _ = 0 := by rw [hy0, map_zero]
  · intro y₁ hy₁ y₂ hy₂ hπ
    obtain ⟨z₁, rfl⟩ := ZMod.intCast_surjective y₁
    obtain ⟨z₂, rfl⟩ := ZMod.intCast_surjective y₂
    have hpk_sub : (p : ℤ) ^ k ∣ z₂ - z₁ := by
      have hπeq : (z₁ : ZMod (p ^ k)) = (z₂ : ZMod (p ^ k)) := by
        simpa [π, ZMod.castHom_apply] using hπ
      have hz : ((z₂ - z₁ : ℤ) : ZMod (p ^ k)) = 0 := by
        push_cast
        exact sub_eq_zero.mpr hπeq.symm
      simpa [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd (z₂ - z₁) (p ^ k)).mp hz
    obtain ⟨s, hs⟩ := hpk_sub
    have hz₂ : z₂ = z₁ + s * (p : ℤ) ^ k := by linarith
    have hd1 : (p : ℤ) ^ (k + 1) ∣ z₁ ^ 2 - z₁ + 1 :=
      (pow_dvd_quad_iff z₁).mpr (Finset.mem_filter.mp hy₁).2
    have hd2 : (p : ℤ) ^ (k + 1) ∣ z₂ ^ 2 - z₂ + 1 :=
      (pow_dvd_quad_iff z₂).mpr (Finset.mem_filter.mp hy₂).2
    have hdiff := dvd_sub hd2 hd1
    have hexp : (z₂ ^ 2 - z₂ + 1) - (z₁ ^ 2 - z₁ + 1) =
        s * (2 * z₁ - 1) * (p : ℤ) ^ k + s ^ 2 * (p : ℤ) ^ (2 * k) := by
      have hpow : ((p : ℤ) ^ k) ^ 2 = (p : ℤ) ^ (2 * k) := by rw [← pow_mul]; ring_nf
      rw [hz₂]
      linear_combination -s ^ 2 * hpow
    have hsq_dvd : (p : ℤ) ^ (k + 1) ∣ s ^ 2 * (p : ℤ) ^ (2 * k) :=
      dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (by omega)) (s ^ 2)
    have hlin_dvd : (p : ℤ) * (p : ℤ) ^ k ∣ s * (2 * z₁ - 1) * (p : ℤ) ^ k := by
      rw [← pow_succ']
      rw [hexp] at hdiff
      simpa using dvd_sub hdiff hsq_dvd
    have hp_dvd_prod :=
      (mul_dvd_mul_iff_right (pow_ne_zero k (by exact_mod_cast hp.ne_zero))).mp hlin_dvd
    have hndvd := not_dvd_two_mul_sub_one_of_dvd_quad hp3
      ((dvd_pow_self (p : ℤ) (by omega : k + 1 ≠ 0)).trans hd1)
    have hp_dvd_s : (p : ℤ) ∣ s :=
      ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_dvd_prod).resolve_right hndvd
    have hpk1_dvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ z₂ - z₁ := by
      rw [Nat.cast_pow, hs, pow_succ]
      exact mul_dvd_mul_left ((p : ℤ) ^ k) hp_dvd_s
    have hz : ((z₂ - z₁ : ℤ) : ZMod (p ^ (k + 1))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (z₂ - z₁) (p ^ (k + 1))).mpr hpk1_dvd
    push_cast at hz
    exact (sub_eq_zero.mp hz).symm
  · intro r hr
    obtain ⟨x₀, rfl⟩ := ZMod.intCast_surjective r
    obtain ⟨q, hq⟩ := (pow_dvd_quad_iff x₀).mpr (Finset.mem_filter.mp hr).2
    have hp_dvd_q0 : (p : ℤ) ∣ x₀ ^ 2 - x₀ + 1 := by
      rw [hq]
      exact dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega : k ≠ 0)) q
    have hndvd := not_dvd_two_mul_sub_one_of_dvd_quad hp3 hp_dvd_q0
    have hne_zmod : (2 * (x₀ : ZMod p) - 1) ≠ 0 := fun h0 ↦
      hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (2 * x₀ - 1) p).mp (by push_cast; exact h0))
    let t : ZMod p := -(q : ZMod p) * (2 * (x₀ : ZMod p) - 1)⁻¹
    let s : ℤ := ZMod.cast t
    have hs_eq : ((q + (2 * x₀ - 1) * s : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [ZMod.intCast_zmod_cast t]
      simp only [t]
      rw [mul_comm (2 * (x₀ : ZMod p) - 1) _, mul_assoc, inv_mul_cancel₀ hne_zmod, mul_one,
        add_neg_cancel]
    have hp_dvd_lin := (ZMod.intCast_zmod_eq_zero_iff_dvd (q + (2 * x₀ - 1) * s) p).mp hs_eq
    let y₀ : ℤ := x₀ + s * (p : ℤ) ^ k
    have hy₀_dvd : (p : ℤ) ^ (k + 1) ∣ y₀ ^ 2 - y₀ + 1 := by
      have hexp : y₀ ^ 2 - y₀ + 1 =
          (q + (2 * x₀ - 1) * s) * (p : ℤ) ^ k + s ^ 2 * (p : ℤ) ^ (2 * k) := by
        have hpow : ((p : ℤ) ^ k) ^ 2 = (p : ℤ) ^ (2 * k) := by rw [← pow_mul]; ring_nf
        simp only [y₀]
        linear_combination hq - s ^ 2 * hpow
      rw [hexp]
      refine dvd_add ?_ (dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (by omega)) (s ^ 2))
      rw [pow_succ']
      exact mul_dvd_mul_right hp_dvd_lin ((p : ℤ) ^ k)
    refine ⟨(y₀ : ZMod (p ^ (k + 1))), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (pow_dvd_quad_iff y₀).mp hy₀_dvd
    · simp only [π, ZMod.castHom_apply, ZMod.cast_intCast (pow_dvd_pow p (Nat.le_succ k))]
      have hz : ((y₀ - x₀ : ℤ) : ZMod (p ^ k)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (y₀ - x₀) (p ^ k)).mpr
          (by
            rw [Nat.cast_pow, show y₀ - x₀ = s * (p : ℤ) ^ k by simp [y₀]]
            exact dvd_mul_left _ _)
      push_cast at hz
      exact sub_eq_zero.mp hz

private lemma quadCongCountPrimePow_succ {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk : 1 ≤ k) :
    quadCongCountPrimePow p (k + 1) = quadCongCountPrimePow p k := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [quadCongCountPrimePow_eq_Icc, quadCongCountPrimePow_eq_Icc,
    card_filter_Icc_eq_card_zmod (fun u : ZMod (p ^ (k + 1)) ↦ u ^ 2 - u + 1 = 0)
      (zmod_quadCong_iff_intModEq (p ^ (k + 1))),
    card_filter_Icc_eq_card_zmod (fun u : ZMod (p ^ k) ↦ u ^ 2 - u + 1 = 0)
      (zmod_quadCong_iff_intModEq (p ^ k))]
  exact card_zmod_quadCong_prime_pow_succ hp3 hk

/-- For an odd prime `p ≥ 3` and `k ≥ 1`, `N_{p^k}(x^2 - x + 1)` equals `1` if `p = 3, k = 1`;
`0` if `p = 3, k ≥ 2`; `2` if `p % 6 = 1`; and `0` if `p % 6 = 5`
(, `main.tex:374-381`). -/
theorem card_quadCong_prime_pow {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) :
    quadCongCountPrimePow p k =
      if p = 3 then (if k = 1 then 1 else 0) else if p % 6 = 1 then 2 else 0 := by
  by_cases hp_eq : p = 3
  · subst hp_eq
    simp only [ite_true]
    by_cases hk1 : k = 1
    · subst hk1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), quadCongCountPrimePow_eq_Icc, pow_one,
        card_filter_Icc_eq_card_zmod (fun u : ZMod 3 ↦ u ^ 2 - u + 1 = 0)
          (zmod_quadCong_iff_intModEq 3)]
      decide
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
      exact quadCongCountPrimePow_three_pow_ge_two (by omega)
  · have hp_gt : 3 < p := by omega
    simp only [hp_eq, ite_false]
    induction k, hk using Nat.le_induction with
    | base =>
      have : Fact p.Prime := ⟨hp⟩
      rw [quadCongCountPrimePow_eq_Icc, pow_one,
        card_filter_Icc_eq_card_zmod (fun u : ZMod p ↦ u ^ 2 - u + 1 = 0)
          (zmod_quadCong_iff_intModEq p)]
      exact card_zmod_quadCong_prime hp_gt
    | succ m hm ih => exact (quadCongCountPrimePow_succ hp hp_gt hm).trans ih

/-- Half-open interval `1 ≤ x < p ^ k` version of `card_quadCong_prime_pow`
(`main.tex:376-381`). -/
theorem card_quadCong_prime_pow_Ico {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) :
    ((Finset.Ico 1 (p ^ k)).filter fun x : ℕ ↦
      ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (p ^ k : ℤ)]).card =
        if p = 3 then (if k = 1 then 1 else 0) else if p % 6 = 1 then 2 else 0 := by
  have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
  rw [← Nat.cast_pow, filter_quadCong_Ico_eq_Icc (by omega), ← quadCongCountPrimePow_eq_Icc]
  exact card_quadCong_prime_pow hp hp3 hk

/-- Case (i) of  (`main.tex:385-388`): if all prime divisors `p` of odd `n`
satisfy `p % 6 = 1`, there are `2 ^ n.primeFactors.card` roots in `1 ≤ x ≤ n`. -/
theorem card_quadCong_odd_case_i {n : ℕ} (hn : Odd n)
    (h : ∀ p ∈ n.primeFactors, p % 6 = 1) :
    ((Finset.Icc 1 n).filter fun x : ℕ ↦
      ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]).card = 2 ^ n.primeFactors.card := by
  induction n using Nat.recOnPrimePow with
  | zero => simp at hn
  | one =>
    have hfilt : (Finset.Icc 1 1).filter (fun x : ℕ ↦
        ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD ((1 : ℕ) : ℤ)]) = {1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ by omega, fun hx ↦ by subst hx; simp⟩
    rw [hfilt, Finset.card_singleton, Nat.primeFactors_one, Finset.card_empty, pow_zero]
  | prime_pow_mul a p k hp hpa hk ih =>
    obtain ⟨ha_odd, hp3, hcop, hpf, hp_not_mem⟩ := odd_prime_pow_mul_split hn hp hpa hk
    have hp6 : p % 6 = 1 := h p (hpf ▸ Finset.mem_insert_self p _)
    have hp_ne3 : p ≠ 3 := by omega
    have ha6 : ∀ q ∈ a.primeFactors, q % 6 = 1 := fun q hq ↦
      h q (hpf ▸ Finset.mem_insert_of_mem hq)
    rw [card_quadCong_Icc_mul (Nat.one_le_pow k p hp.pos) ha_odd.pos hcop,
      ← quadCongCountPrimePow_eq_Icc, card_quadCong_prime_pow hp hp3 hk, ih ha_odd ha6]
    simp only [hp_ne3, ite_false, hp6, ite_true, hpf, Finset.card_insert_of_notMem hp_not_mem,
      pow_succ']

/-- Half-open interval `1 ≤ x < n` version of `card_quadCong_odd_case_i` for `3 ≤ n`
(`main.tex:387`). -/
theorem card_quadCong_odd_Ico_case_i {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (h : ∀ p ∈ n.primeFactors, p % 6 = 1) :
    ((Finset.Ico 1 n).filter fun x : ℕ ↦
      ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]).card = 2 ^ n.primeFactors.card := by
  rw [filter_quadCong_Ico_eq_Icc (by omega)]
  exact card_quadCong_odd_case_i hn h

/-- Case (ii) of  (`main.tex:389-392`): if `3 ∣ n`, `¬ 9 ∣ n`, and all
other prime divisors `p` of odd `n` satisfy `p % 6 = 1`, there are `2 ^ (n.primeFactors.card - 1)`
roots in `1 ≤ x ≤ n`. -/
theorem card_quadCong_odd_case_ii {n : ℕ} (hn : Odd n)
    (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) (h : ∀ p ∈ n.primeFactors, p ≠ 3 → p % 6 = 1) :
    ((Finset.Icc 1 n).filter fun x : ℕ ↦
      ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]).card = 2 ^ (n.primeFactors.card - 1) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp at hn
  | one => exfalso; have := Nat.le_of_dvd Nat.one_pos h3; omega
  | prime_pow_mul a p k hp hpa hk ih =>
    obtain ⟨ha_odd, hp3, hcop, hpf, hp_not_mem⟩ := odd_prime_pow_mul_split hn hp hpa hk
    rw [card_quadCong_Icc_mul (Nat.one_le_pow k p hp.pos) ha_odd.pos hcop,
      ← quadCongCountPrimePow_eq_Icc, card_quadCong_prime_pow hp hp3 hk]
    by_cases hp_eq : p = 3
    · subst hp_eq
      have hk1 : k = 1 := by
        by_contra hkne
        exact h9 (dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 2 ≤ k)) a)
      have ha6 : ∀ q ∈ a.primeFactors, q % 6 = 1 := fun q hq ↦
        h q (hpf ▸ Finset.mem_insert_of_mem hq)
          (fun hq3 ↦ hpa (hq3 ▸ Nat.dvd_of_mem_primeFactors hq))
      rw [hpf, Finset.card_insert_of_notMem hp_not_mem, Nat.add_sub_cancel]
      subst hk1
      simp only [ite_true, one_mul, card_quadCong_odd_case_i ha_odd ha6]
    · have hp6 : p % 6 = 1 := h p (hpf ▸ Finset.mem_insert_self p _) hp_eq
      have ha3 : 3 ∣ a := by
        have hp3_cop : Nat.Coprime 3 (p ^ k) :=
          ((Nat.prime_three.coprime_iff_not_dvd).mpr fun hdvd ↦ by
            have := hp.eq_one_or_self_of_dvd 3 hdvd; omega).pow_right k
        exact hp3_cop.dvd_of_dvd_mul_left h3
      have ha9 : ¬ 9 ∣ a := fun hdvd ↦ h9 (dvd_mul_of_dvd_right hdvd (p ^ k))
      have ha_all : ∀ q ∈ a.primeFactors, q ≠ 3 → q % 6 = 1 := fun q hq hq3 ↦
        h q (hpf ▸ Finset.mem_insert_of_mem hq) hq3
      have ha_pos : 1 ≤ a.primeFactors.card :=
        Finset.card_pos.mpr ⟨3, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ha3, ha_odd.pos.ne'⟩⟩
      simp only [hp_eq, ite_false, hp6, ite_true, ih ha_odd ha3 ha9 ha_all, hpf,
        Finset.card_insert_of_notMem hp_not_mem]
      rw [show a.primeFactors.card + 1 - 1 = (a.primeFactors.card - 1) + 1 by omega, pow_succ']

/-- Half-open interval `1 ≤ x < n` version of `card_quadCong_odd_case_ii` for `3 ≤ n`
(`main.tex:391`). -/
theorem card_quadCong_odd_Ico_case_ii {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) (h : ∀ p ∈ n.primeFactors, p ≠ 3 → p % 6 = 1) :
    ((Finset.Ico 1 n).filter fun x : ℕ ↦
      ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]).card = 2 ^ (n.primeFactors.card - 1) := by
  rw [filter_quadCong_Ico_eq_Icc (by omega)]
  exact card_quadCong_odd_case_ii hn h3 h9 h

/-- Case (iii) of  (`main.tex:393-396`): if `9 ∣ n` or `n` has a prime
divisor `p % 6 = 5`, there are `0` roots in `1 ≤ x ≤ n`. -/
theorem card_quadCong_odd_case_iii {n : ℕ} (hn : Odd n)
    (h : 9 ∣ n ∨ ∃ p ∈ n.primeFactors, p % 6 = 5) :
    ((Finset.Icc 1 n).filter fun x : ℕ ↦
      ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]).card = 0 := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  rcases h with h9 | ⟨p, hp_mem, hp5⟩
  · have hsplit := Nat.ordProj_mul_ordCompl_eq_self n 3
    have hcop := (Nat.coprime_ordCompl Nat.prime_three hn0).pow_left (n.factorization 3)
    have hk2 : 2 ≤ n.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9
    have hzero : quadCongCountPrimePow 3 (n.factorization 3) = 0 := by
      rw [card_quadCong_prime_pow Nat.prime_three le_rfl (by omega)]
      simp [show n.factorization 3 ≠ 1 by omega]
    rw [← hsplit, card_quadCong_Icc_mul (Nat.one_le_pow _ _ (by decide))
      (Nat.ordCompl_pos 3 hn0) hcop, ← quadCongCountPrimePow_eq_Icc, hzero, zero_mul]
  · have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hk1 : 1 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn0).mp (by simpa using Nat.dvd_of_mem_primeFactors hp_mem)
    have hsplit := Nat.ordProj_mul_ordCompl_eq_self n p
    have hcop := (Nat.coprime_ordCompl hp hn0).pow_left (n.factorization p)
    have hzero : quadCongCountPrimePow p (n.factorization p) = 0 := by
      rw [card_quadCong_prime_pow hp (by omega) hk1]
      simp [show p ≠ 3 by omega, show p % 6 ≠ 1 by omega]
    rw [← hsplit, card_quadCong_Icc_mul (Nat.one_le_pow _ _ hp.pos)
      (Nat.ordCompl_pos p hn0) hcop, ← quadCongCountPrimePow_eq_Icc, hzero, zero_mul]

/-- Half-open interval `1 ≤ x < n` version of `card_quadCong_odd_case_iii` for `3 ≤ n`
(`main.tex:395`). -/
theorem card_quadCong_odd_Ico_case_iii {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (h : 9 ∣ n ∨ ∃ p ∈ n.primeFactors, p % 6 = 5) :
    ((Finset.Ico 1 n).filter fun x : ℕ ↦
      ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]).card = 0 := by
  rw [filter_quadCong_Ico_eq_Icc (by omega)]
  exact card_quadCong_odd_case_iii hn h

end QuadraticCongruence

/-! ### Equivalence with `ipFinset` and `#Fix(g₂, n) = 1` (`main.tex:399-419`) -/

section IPFinsetFixedPoints

private lemma coprime_of_dvd_quad {n x a : ℕ} (ha : (a : ℤ) ∣ (x : ℤ) * ((x : ℤ) - 1))
    (hcong : ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]) : Nat.Coprime a n := by
  refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ?_)
  have hdvd : (n : ℤ) ∣ (x : ℤ) ^ 2 - x + 1 := Int.modEq_zero_iff_dvd.mp hcong
  have hgz : (Nat.gcd a n : ℤ) ∣ (x : ℤ) ^ 2 - x + 1 :=
    (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right a n)).trans hdvd
  have hga : (Nat.gcd a n : ℤ) ∣ (x : ℤ) * ((x : ℤ) - 1) :=
    (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left a n)).trans ha
  have hg1 : (Nat.gcd a n : ℤ) ∣ 1 := by
    rw [show (1 : ℤ) = ((x : ℤ) ^ 2 - x + 1) - (x : ℤ) * ((x : ℤ) - 1) by ring]
    exact dvd_sub hgz hga
  exact Int.ofNat_dvd.mp hg1

/-- Every root of `x ^ 2 - x + 1 ≡ 0 [ZMOD n]` in `1 ≤ x ≤ n` lies in `ipFinset n`, so the
filtered sets on `Icc 1 n` and `ipFinset n` are equal (`main.tex:399-403`). -/
theorem filter_quadCong_Icc_eq_filter_ipFinset (n : ℕ) :
    (Finset.Icc 1 n).filter (fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]) =
      (ipFinset n).filter (fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_ipFinset]
  refine ⟨fun ⟨⟨hx1, hxn⟩, hcong⟩ ↦ ⟨⟨hx1, hxn, ?_, ?_⟩, hcong⟩,
    fun ⟨⟨hx1, hxn, _, _⟩, hcong⟩ ↦ ⟨⟨hx1, hxn⟩, hcong⟩⟩
  · refine coprime_of_dvd_quad ?_ hcong
    rw [show ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 by omega]
    exact dvd_mul_left _ _
  · exact coprime_of_dvd_quad (dvd_mul_right _ _) hcong

/-- Half-open interval `1 ≤ x < n` version of `filter_quadCong_Icc_eq_filter_ipFinset` for
`3 ≤ n` (`main.tex:400`). -/
theorem filter_quadCong_Ico_eq_filter_ipFinset {n : ℕ} (hn : 3 ≤ n) :
    (Finset.Ico 1 n).filter (fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]) =
      (ipFinset n).filter (fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]) := by
  rw [filter_quadCong_Ico_eq_Icc (by omega), filter_quadCong_Icc_eq_filter_ipFinset]

/-- Case (i) of `#Fix(g₄, n)` on `ipFinset n` (`main.tex:385-403`). -/
theorem card_quadCong_ipFinset_odd_case_i {n : ℕ} (hn : Odd n)
    (h : ∀ p ∈ n.primeFactors, p % 6 = 1) :
    ((ipFinset n).filter fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]).card =
      2 ^ n.primeFactors.card := by
  rw [← filter_quadCong_Icc_eq_filter_ipFinset]
  exact card_quadCong_odd_case_i hn h

/-- Case (ii) of `#Fix(g₄, n)` on `ipFinset n` (`main.tex:389-403`). -/
theorem card_quadCong_ipFinset_odd_case_ii {n : ℕ} (hn : Odd n)
    (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) (h : ∀ p ∈ n.primeFactors, p ≠ 3 → p % 6 = 1) :
    ((ipFinset n).filter fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]).card =
      2 ^ (n.primeFactors.card - 1) := by
  rw [← filter_quadCong_Icc_eq_filter_ipFinset]
  exact card_quadCong_odd_case_ii hn h3 h9 h

/-- Case (iii) of `#Fix(g₄, n)` on `ipFinset n` (`main.tex:393-403`). -/
theorem card_quadCong_ipFinset_odd_case_iii {n : ℕ} (hn : Odd n)
    (h : 9 ∣ n ∨ ∃ p ∈ n.primeFactors, p % 6 = 5) :
    ((ipFinset n).filter fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (n : ℤ)]).card = 0 := by
  rw [← filter_quadCong_Icc_eq_filter_ipFinset]
  exact card_quadCong_odd_case_iii hn h

/-- For odd `n ≥ 3`, the unique element `x ∈ ipFinset n` satisfying `x ^ 2 ≡ 1 [MOD n]` is
`n - 1`. -/
theorem filter_sq_eq_one_ipFinset_eq_singleton {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    (ipFinset n).filter (fun x ↦ x ^ 2 ≡ 1 [MOD n]) = {n - 1} := by
  have : NeZero n := ⟨by omega⟩
  ext x
  simp only [Finset.mem_filter, mem_ipFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hx1, hxn, hcop1, _⟩, hsq⟩
    have hzsq : ((x : ZMod n) - 1) * ((x : ZMod n) + 1) = 0 := by
      have h1 : (x : ZMod n) ^ 2 = 1 := (zmod_sq_eq_one_iff_natModEq n x).mp hsq
      linear_combination h1
    have hunit : IsUnit ((x : ZMod n) - 1) := by
      rw [← show ((x - 1 : ℕ) : ZMod n) = (x : ZMod n) - 1 by rw [Nat.cast_sub hx1, Nat.cast_one]]
      exact (ZMod.isUnit_iff_coprime (x - 1) n).mpr hcop1
    have hxeq : (x : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ZMod.natCast_self, zero_sub]
      exact eq_neg_of_add_eq_zero_left (hunit.mul_right_eq_zero.mp hzsq)
    have hmod : x % n = (n - 1) % n := (ZMod.natCast_eq_natCast_iff' x (n - 1) n).mp hxeq
    rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hmod
    rcases lt_or_eq_of_le hxn with hlt | rfl
    · rwa [Nat.mod_eq_of_lt hlt] at hmod
    · simp at hmod; omega
  · rintro rfl
    refine ⟨⟨by omega, by omega, ?_, ?_⟩, ?_⟩
    · rw [show n - 1 - 1 = n - 2 by omega]
      refine Nat.coprime_iff_gcd_eq_one.mpr ?_
      have h1 : Nat.gcd (n - 2) n ∣ n - 2 := Nat.gcd_dvd_left (n - 2) n
      have h2 : Nat.gcd (n - 2) n ∣ n := Nat.gcd_dvd_right (n - 2) n
      have hsub : Nat.gcd (n - 2) n ∣ 2 := by
        simpa [show n - (n - 2) = 2 by omega] using Nat.dvd_sub h2 h1
      rcases (Nat.dvd_prime Nat.prime_two).mp hsub with h_one | h_two
      · exact h_one
      · exfalso
        have : 2 ∣ n := h_two ▸ h2
        rw [Nat.odd_iff] at hn
        omega
    · rw [show n = (n - 1) + 1 by omega]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    · rw [zmod_sq_eq_one_iff_natModEq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
        ZMod.natCast_self, zero_sub]
      ring

/-- For an odd prime `p ≥ 3` and `k ≥ 1`, `#Fix(g₂, p^k) = 1` (`main.tex:411-415`). -/
theorem card_sq_eq_one_ipFinset_prime_pow {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hk : 1 ≤ k) :
    ((ipFinset (p ^ k)).filter fun x ↦ x ^ 2 ≡ 1 [MOD p ^ k]).card = 1 := by
  have hodd : Odd (p ^ k) := (hp.odd_of_ne_two (by omega)).pow
  have h3 : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow (by omega) p)
  rw [filter_sq_eq_one_ipFinset_eq_singleton hodd h3, Finset.card_singleton]

/-- For any odd `n`, `#Fix(g₂, n) = 1` (`main.tex:416-419`). -/
theorem card_sq_eq_one_ipFinset_odd {n : ℕ} (hn : Odd n) :
    ((ipFinset n).filter fun x ↦ x ^ 2 ≡ 1 [MOD n]).card = 1 := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have hfilt : (ipFinset 1).filter (fun x ↦ x ^ 2 ≡ 1 [MOD 1]) = {1} := by
      rw [ipFinset_one]
      ext x
      simp [Nat.modEq_one]
    rw [hfilt, Finset.card_singleton]
  · have hn3 : 3 ≤ n := by rw [Nat.odd_iff] at hn; omega
    rw [filter_sq_eq_one_ipFinset_eq_singleton hn hn3, Finset.card_singleton]

end IPFinsetFixedPoints

end Papers.arxiv_2012_11081
