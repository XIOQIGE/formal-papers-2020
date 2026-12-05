/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Aled Walker, "Extremal problems
   for GCDs", arXiv:2012.02078, https://arxiv.org/abs/2012.02078, DOI:
   https://doi.org/10.1017/s0963548321000092. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02078.Concentration
public import Papers.arxiv_2012_02078.PrimesAndDefect

import Mathlib.Analysis.PSeries

/-!
# Minimal Counterexamples and $p$-adic Concentration (Section 3 of `arXiv:2012.02078`)

This module defines the concentration constant and small-prime threshold for Green and Walker's
extremal GCD argument, develops prime-rescaling and $p$-adic factorization helpers, and proves both
the shared local/global concentration engines (`local_conc_of_pair_bounds` and
`global_conc_of_local`) and the scale-free $(0, \infty)$ minimal-counterexample propositions with
constant `M = 256` (`minimal_counterexample_p_pos`, `minimal_counterexample_pos`) and exact
constant `1000 ^ (1 + s)` (`minimal_counterexample_p`, `minimal_counterexample`).

## Main declarations

* `Papers.«arxiv-2012.02078».concConst`, `Papers.«arxiv-2012.02078».concConst_def`,
  `Papers.«arxiv-2012.02078».concConst_pos`, `Papers.«arxiv-2012.02078».concConst_spec`:
  concentration constant `C(ε) > 0` extracted from `conc_lem_finset`.
* `Papers.«arxiv-2012.02078».exists_primeThreshold_sum_le`,
  `Papers.«arxiv-2012.02078».smallPrimeThreshold`,
  `Papers.«arxiv-2012.02078».smallPrimeThreshold_def`,
  `Papers.«arxiv-2012.02078».smallPrimeThreshold_spec`: small-prime threshold `p₀(ε)` making
  `concConst ε * ∑ p ∈ P, p ^ (-1 - ε / 3) ≤ 1 / 2` for finite prime sets `P` above `p₀(ε)`.
* `Papers.«arxiv-2012.02078».pow_factorization_dvd`,
  `Papers.«arxiv-2012.02078».div_prime_pow_ne_zero`,
  `Papers.«arxiv-2012.02078».factorization_div_prime_pow_self`,
  `Papers.«arxiv-2012.02078».factorization_div_prime_pow_of_ne`,
  `Papers.«arxiv-2012.02078».mul_gcd_div_prime_pow_eq_gcd`,
  `Papers.«arxiv-2012.02078».gcd_div_prime_pow`,
  `Papers.«arxiv-2012.02078».card_image_div_prime_pow`,
  `Papers.«arxiv-2012.02078».not_mem_finsetSupportPrimes_image_div`,
  `Papers.«arxiv-2012.02078».finsetSupportPrimes_image_div_subset`,
  `Papers.«arxiv-2012.02078».smallPrimes_image_div_card_le`:
  prime-rescaling, GCD, cardinality, and prime-support lemmas under dividing out exact powers
  of `p`.
* `Papers.«arxiv-2012.02078».local_conc_of_pair_bounds`,
  `Papers.«arxiv-2012.02078».global_conc_of_local`:
  shared local and global $p$-adic concentration engines reusable across both the general interval
  theorem and the square-free variant.
* `Papers.«arxiv-2012.02078».minimal_counterexample_p_pos`,
  `Papers.«arxiv-2012.02078».minimal_counterexample_pos`,
  `Papers.«arxiv-2012.02078».minimal_counterexample_p`,
  `Papers.«arxiv-2012.02078».minimal_counterexample`:
  minimal-counterexample concentration propositions.

## Source correspondence

* `main.tex`:
  - Section 1 (Proposition 1.2, lines 139–140): `minimal_counterexample_pos`,
    `minimal_counterexample`.
  - Section 3 (Proposition 3.1, lines 205–238):
    `concConst`, `smallPrimeThreshold`, `local_conc_of_pair_bounds`, `global_conc_of_local`,
    `minimal_counterexample_p_pos`, `minimal_counterexample_p`.

## Formalization notes

The minimality hypothesis `hmin` in `minimal_counterexample_p`, `minimal_counterexample_p_pos`,
`minimal_counterexample`, and `minimal_counterexample_pos` is stated over the rescaling-closed
domain `0 < X', 0 < Y', 0 < D'`. (See `README.md#formalization-notes` for details and for
Lemma 2.1, whose repaired form `conc_lem_finset` is invoked through `concConst`.)
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2012_02078

section Thresholds

/-- Concentration constant `C(ε) > 0` extracted from `conc_lem_finset` for `ε ∈ (0, 1)`,
defaulting to `1` outside `(0, 1)`. -/
noncomputable def concConst (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε < 1 then (conc_lem_finset h.1 h.2).choose else 1

lemma concConst_def (ε : ℝ) :
    concConst ε = if h : 0 < ε ∧ ε < 1 then (conc_lem_finset h.1 h.2).choose else 1 := rfl

/-- The concentration constant `concConst ε` is strictly positive for all `ε : ℝ`. -/
lemma concConst_pos (ε : ℝ) : 0 < concConst ε := by
  by_cases h : 0 < ε ∧ ε < 1
  · rw [concConst_def, dite_eq_left h]
    exact (conc_lem_finset h.1 h.2).choose_spec.1
  · rw [concConst_def, dite_eq_right h]
    norm_num

/-- Specification of `concConst ε` for `0 < ε < 1`: any finitely-supported probability weight `w`
on `S : Finset (ℤ × ℤ)` dominated by `c * lam ^ |i - j| * x i * y j` with `c ≤ 1`,
`0 ≤ lam ≤ 4 / 5`, and unit nonnegative `x, y` in `ℓ^{(2 + ε) / (1 + ε)}` satisfies `1 / 9 ≤ c`
and concentrates near some diagonal `(k, k)` with tail at most `concConst ε * lam ^ ((2 + ε) + ε)`.
-/
theorem concConst_spec {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ {c lam : ℝ} (S : Finset (ℤ × ℤ)) (sx sy : Finset ℤ)
      (w : ℤ × ℤ → ℝ) (x y : ℤ → ℝ),
      c ≤ 1 → 0 ≤ lam → lam ≤ 4 / 5 →
      (∀ z ∈ S, 0 ≤ w z) → ∑ z ∈ S, w z = 1 →
      (∀ i, 0 ≤ x i) → (∀ i ∉ sx, x i = 0) → ∑ i ∈ sx, x i ^ ((2 + ε) / (1 + ε)) = 1 →
      (∀ j, 0 ≤ y j) → (∀ j ∉ sy, y j = 0) → ∑ j ∈ sy, y j ^ ((2 + ε) / (1 + ε)) = 1 →
      (∀ i j : ℤ, (if (i, j) ∈ S then w (i, j) else 0) ≤ c * lam ^ (i - j).natAbs * x i * y j) →
      1 / 9 ≤ c ∧ ∃ k : ℤ, (k = 0 ∨ (0 < x k ∧ 0 < y k)) ∧
        ∑ z ∈ S with 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs, w z ≤
          concConst ε * lam ^ ((2 + ε) + ε) := by
  rw [concConst_def, dite_eq_left ⟨hε0, hε1⟩]
  exact (conc_lem_finset hε0 hε1).choose_spec.2

/-- For every `ε > 0`, there exists a threshold `p₀ : ℕ` such that every finite set `P` of
primes exceeding `p₀` satisfies `concConst ε * ∑ p ∈ P, (p : ℝ) ^ (-1 - ε / 3) ≤ 1 / 2`. -/
theorem exists_primeThreshold_sum_le {ε : ℝ} (hε0 : 0 < ε) :
    ∃ p₀ : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, p₀ < p ∧ p.Prime) →
      concConst ε * ∑ p ∈ P, (p : ℝ) ^ (-1 - ε / 3) ≤ 1 / 2 := by
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-1 - ε / 3)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hC : 0 < concConst ε := concConst_pos ε
  have hδ : 0 < (1 / 2 : ℝ) / concConst ε := by positivity
  rcases hs.vanishing (Iio_mem_nhds hδ) with ⟨s, hs_van⟩
  refine ⟨s.sup id, fun P hP ↦ ?_⟩
  have hdisj : Disjoint P s := Finset.disjoint_left.mpr fun p hpP hps ↦
    not_lt_of_ge (Finset.le_sup (f := id) hps) (hP p hpP).1
  have hlt : ∑ p ∈ P, (p : ℝ) ^ (-1 - ε / 3) < (1 / 2 : ℝ) / concConst ε := hs_van P hdisj
  exact (le_div_iff₀' hC).mp hlt.le

/-- Small-prime threshold `p₀(ε)` chosen so that `concConst ε * ∑ p ∈ P, p ^ (-1 - ε / 3) ≤ 1 / 2`
for every finite set `P` of primes strictly greater than `p₀(ε)`, defaulting to `0` when
`ε ≤ 0`. -/
noncomputable def smallPrimeThreshold (ε : ℝ) : ℕ :=
  if h : 0 < ε then (exists_primeThreshold_sum_le h).choose else 0

lemma smallPrimeThreshold_def (ε : ℝ) :
    smallPrimeThreshold ε =
      if h : 0 < ε then (exists_primeThreshold_sum_le h).choose else 0 := rfl

/-- Tail sum bound for `smallPrimeThreshold ε`: for `0 < ε` and any finite set `P` of primes
strictly larger than `smallPrimeThreshold ε`, `concConst ε * ∑ p ∈ P, p ^ (-1 - ε / 3) ≤ 1 / 2`.
-/
theorem smallPrimeThreshold_spec {ε : ℝ} (hε0 : 0 < ε) {P : Finset ℕ}
    (hP : ∀ p ∈ P, smallPrimeThreshold ε < p ∧ p.Prime) :
    concConst ε * ∑ p ∈ P, (p : ℝ) ^ (-1 - ε / 3) ≤ 1 / 2 := by
  rw [smallPrimeThreshold_def, dite_eq_left hε0] at hP
  exact (exists_primeThreshold_sum_le hε0).choose_spec P hP

end Thresholds

section PrimeRescaling

/-- For nonzero `a : ℕ`, prime `p`, and `i ≤ a.factorization p`, `p ^ i` divides `a`. -/
lemma pow_factorization_dvd {a p i : ℕ} (ha : a ≠ 0) (hp : p.Prime)
    (hi : i ≤ a.factorization p) : p ^ i ∣ a :=
  (hp.pow_dvd_iff_le_factorization ha).mpr hi

/-- Dividing a nonzero natural number `a` by a dividing prime power `p ^ i` yields a nonzero
quotient. -/
lemma div_prime_pow_ne_zero {a p i : ℕ} (ha : a ≠ 0) (hp : p.Prime) (hdvd : p ^ i ∣ a) :
    a / p ^ i ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hdvd) (pow_pos hp.pos i)).ne'

/-- Dividing out the exact `p`-part `p ^ i` (where `a.factorization p = i`) removes `p` from the
prime factorization of `a / p ^ i`. -/
lemma factorization_div_prime_pow_self {a p i : ℕ} (ha : a ≠ 0) (hp : p.Prime)
    (hpi : a.factorization p = i) : (a / p ^ i).factorization p = 0 := by
  have hdvd : p ^ i ∣ a := pow_factorization_dvd ha hp hpi.symm.le
  rw [Nat.factorization_div hdvd, Finsupp.coe_tsub, Pi.sub_apply, hp.factorization_pow,
    Finsupp.single_eq_same, hpi, tsub_self]

/-- Dividing nonzero `a` by `p ^ i` (with `a.factorization p = i`) preserves the `q`-adic
valuation at every `q ≠ p`. -/
lemma factorization_div_prime_pow_of_ne {a p i q : ℕ} (ha : a ≠ 0) (hp : p.Prime)
    (hpi : a.factorization p = i) (hqp : q ≠ p) :
    (a / p ^ i).factorization q = a.factorization q := by
  have hdvd : p ^ i ∣ a := pow_factorization_dvd ha hp hpi.symm.le
  rw [Nat.factorization_div hdvd, Finsupp.coe_tsub, Pi.sub_apply, hp.factorization_pow,
    Finsupp.single_eq_of_ne hqp, tsub_zero]

/-- Exact GCD rescaling identity in `ℕ`: if `a, b ≠ 0` have `v_p(a) = i` and `v_p(b) = j`, then
`p ^ min i j * Nat.gcd (a / p ^ i) (b / p ^ j) = Nat.gcd a b`. -/
lemma mul_gcd_div_prime_pow_eq_gcd {a b p i j : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p.Prime)
    (hpi : a.factorization p = i) (hpj : b.factorization p = j) :
    p ^ min i j * Nat.gcd (a / p ^ i) (b / p ^ j) = Nat.gcd a b := by
  have ha' : a / p ^ i ≠ 0 := div_prime_pow_ne_zero ha hp (pow_factorization_dvd ha hp hpi.symm.le)
  have hb' : b / p ^ j ≠ 0 := div_prime_pow_ne_zero hb hp (pow_factorization_dvd hb hp hpj.symm.le)
  have hgcd' : Nat.gcd (a / p ^ i) (b / p ^ j) ≠ 0 := Nat.gcd_ne_zero_left ha'
  have hpow : p ^ min i j ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hgcd : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  refine Nat.eq_of_factorization_eq (mul_ne_zero hpow hgcd') hgcd fun q ↦ ?_
  rw [Nat.factorization_mul hpow hgcd', Nat.factorization_gcd ha' hb', Nat.factorization_gcd ha hb,
    Finsupp.coe_add, Pi.add_apply, Finsupp.inf_apply, Finsupp.inf_apply, hp.factorization_pow]
  by_cases hqp : q = p
  · subst hqp
    rw [Finsupp.single_eq_same, factorization_div_prime_pow_self ha hp hpi,
      factorization_div_prime_pow_self hb hp hpj, hpi, hpj, min_self, add_zero]
  · rw [Finsupp.single_eq_of_ne hqp, zero_add,
      factorization_div_prime_pow_of_ne ha hp hpi hqp,
      factorization_div_prime_pow_of_ne hb hp hpj hqp]

/-- Real division form of `mul_gcd_div_prime_pow_eq_gcd`:
`(Nat.gcd (a / p ^ i) (b / p ^ j) : ℝ) = (Nat.gcd a b : ℝ) / (p : ℝ) ^ min i j`. -/
lemma gcd_div_prime_pow {a b p i j : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p.Prime)
    (hpi : a.factorization p = i) (hpj : b.factorization p = j) :
    (Nat.gcd (a / p ^ i) (b / p ^ j) : ℝ) = (Nat.gcd a b : ℝ) / (p : ℝ) ^ min i j := by
  have hmul : (p : ℝ) ^ min i j * (Nat.gcd (a / p ^ i) (b / p ^ j) : ℝ) = (Nat.gcd a b : ℝ) := by
    exact_mod_cast mul_gcd_div_prime_pow_eq_gcd ha hb hp hpi hpj
  have hpos : (0 : ℝ) < (p : ℝ) ^ min i j := pow_pos (Nat.cast_pos.mpr hp.pos) _
  rw [mul_comm] at hmul
  exact eq_div_of_mul_eq hpos.ne' hmul

private lemma div_prime_pow_eq_of_div_eq {a b p i : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p.Prime)
    (hai : a.factorization p = i) (hbi : b.factorization p = i) (hab : a / p ^ i = b / p ^ i) :
    a = b := by
  have ha_dvd : p ^ i ∣ a := pow_factorization_dvd ha hp hai.symm.le
  have hb_dvd : p ^ i ∣ b := pow_factorization_dvd hb hp hbi.symm.le
  calc a = a / p ^ i * p ^ i := (Nat.div_mul_cancel ha_dvd).symm
    _ = b / p ^ i * p ^ i := by rw [hab]
    _ = b := Nat.div_mul_cancel hb_dvd

/-- Dividing elements of `S` by `p ^ i` is injective on `S` when every `a ∈ S` is nonzero and
satisfies `a.factorization p = i`, preserving cardinality. -/
lemma card_image_div_prime_pow {S : Finset ℕ} {p i : ℕ} (hp : p.Prime)
    (hS : ∀ a ∈ S, a ≠ 0 ∧ a.factorization p = i) :
    (S.image (· / p ^ i)).card = S.card :=
  Finset.card_image_of_injOn fun a ha b hb hab ↦
    div_prime_pow_eq_of_div_eq (hS a ha).1 (hS b hb).1 hp (hS a ha).2 (hS b hb).2 hab

/-- After dividing `Ai` by `p ^ i` and `Bj` by `p ^ j`, the prime `p` does not belong to the
prime support of the rescaled union. -/
lemma not_mem_finsetSupportPrimes_image_div {Ai Bj : Finset ℕ} {p i j : ℕ} (hp : p.Prime)
    (hAi : ∀ a ∈ Ai, a ≠ 0 ∧ a.factorization p = i)
    (hBj : ∀ b ∈ Bj, b ≠ 0 ∧ b.factorization p = j) :
    p ∉ finsetSupportPrimes (Ai.image (· / p ^ i) ∪ Bj.image (· / p ^ j)) := by
  intro hp_mem
  rw [mem_finsetSupportPrimes_iff] at hp_mem
  rcases hp_mem with ⟨x, hx, _, hpx, hx0⟩
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
  have h1 : 1 ≤ x.factorization p := (hp.dvd_iff_one_le_factorization hx0).mp hpx
  rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [factorization_div_prime_pow_self (hAi a ha).1 hp (hAi a ha).2] at h1
    omega
  · rw [factorization_div_prime_pow_self (hBj b hb).1 hp (hBj b hb).2] at h1
    omega

/-- Prime support of the rescaled union `Ai.image (· / p ^ i) ∪ Bj.image (· / p ^ j)` is
contained in `(finsetSupportPrimes (A ∪ B)).erase p`. -/
lemma finsetSupportPrimes_image_div_subset {A B Ai Bj : Finset ℕ} {p i j : ℕ} (hp : p.Prime)
    (hAiA : Ai ⊆ A) (hBjB : Bj ⊆ B)
    (hAi : ∀ a ∈ Ai, a ≠ 0 ∧ a.factorization p = i)
    (hBj : ∀ b ∈ Bj, b ≠ 0 ∧ b.factorization p = j) :
    finsetSupportPrimes (Ai.image (· / p ^ i) ∪ Bj.image (· / p ^ j)) ⊆
      (finsetSupportPrimes (A ∪ B)).erase p := by
  intro q hq
  have hqp : q ≠ p := fun h ↦ not_mem_finsetSupportPrimes_image_div hp hAi hBj (h ▸ hq)
  rw [Finset.mem_erase]
  refine ⟨hqp, ?_⟩
  rw [mem_finsetSupportPrimes_iff] at hq ⊢
  rcases hq with ⟨x, hx, hq_prime, hqx, _⟩
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
  rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · have ha_dvd : p ^ i ∣ a := pow_factorization_dvd (hAi a ha).1 hp (hAi a ha).2.symm.le
    exact ⟨a, Finset.mem_union_left _ (hAiA ha), hq_prime,
      hqx.trans (Nat.div_dvd_of_dvd ha_dvd), (hAi a ha).1⟩
  · have hb_dvd : p ^ j ∣ b := pow_factorization_dvd (hBj b hb).1 hp (hBj b hb).2.symm.le
    exact ⟨b, Finset.mem_union_right _ (hBjB hb), hq_prime,
      hqx.trans (Nat.div_dvd_of_dvd hb_dvd), (hBj b hb).1⟩

/-- Small-prime count comparison under `p`-rescaling: removing `p` drops the `≤ p₀` prime count
by `1` whenever `p ≤ p₀`. -/
lemma smallPrimes_image_div_card_le {A B Ai Bj : Finset ℕ} {p₀ p i j : ℕ} (hp : p.Prime)
    (hpP : p ∈ finsetSupportPrimes (A ∪ B))
    (hAiA : Ai ⊆ A) (hBjB : Bj ⊆ B)
    (hAi : ∀ a ∈ Ai, a ≠ 0 ∧ a.factorization p = i)
    (hBj : ∀ b ∈ Bj, b ≠ 0 ∧ b.factorization p = j) :
    (smallPrimes p₀ (Ai.image (· / p ^ i) ∪ Bj.image (· / p ^ j))).card +
        (if p ≤ p₀ then 1 else 0) ≤
      (smallPrimes p₀ (A ∪ B)).card := by
  have hsub : smallPrimes p₀ (Ai.image (· / p ^ i) ∪ Bj.image (· / p ^ j)) ⊆
      (smallPrimes p₀ (A ∪ B)).erase p := by
    intro q hq
    rw [mem_smallPrimes_iff] at hq
    have hq_er := finsetSupportPrimes_image_div_subset hp hAiA hBjB hAi hBj hq.1
    rw [Finset.mem_erase] at hq_er ⊢
    exact ⟨hq_er.1, mem_smallPrimes_iff.mpr ⟨hq_er.2, hq.2⟩⟩
  have hcard : (smallPrimes p₀ (Ai.image (· / p ^ i) ∪ Bj.image (· / p ^ j))).card ≤
      ((smallPrimes p₀ (A ∪ B)).erase p).card := Finset.card_le_card hsub
  by_cases hp0 : p ≤ p₀
  · simp only [hp0, ↓reduceIte]
    have heq := Finset.card_erase_add_one (mem_smallPrimes_iff.mpr ⟨hpP, hp0⟩)
    omega
  · simp only [hp0, ↓reduceIte, add_zero]
    exact hcard.trans (Finset.card_le_card (Finset.erase_subset _ _))

end PrimeRescaling

section ConcentrationEngines

private lemma lp_unit_of_factorization_fibers (A : Finset ℕ) (p : ℕ) {q' : ℝ}
    (hq' : 0 < q') (hA : 0 < (A.card : ℝ)) :
    let sx : Finset ℤ := (A.image (·.factorization p)).image Int.ofNat
    let x : ℤ → ℝ := fun i ↦ if 0 ≤ i then
      (((A.filter (·.factorization p = i.toNat)).card : ℝ) / (A.card : ℝ)) ^ (1 / q') else 0
    (∀ i, 0 ≤ x i) ∧ (∀ i ∉ sx, x i = 0) ∧ ∑ i ∈ sx, x i ^ q' = 1 := by
  intro sx x
  have h1q_pos : 0 < 1 / q' := one_div_pos.mpr hq'
  refine ⟨fun i ↦ by dsimp [x]; split_ifs <;> positivity, fun i hi ↦ ?_, ?_⟩
  · dsimp [x]
    split_ifs with hi0
    · have hnot : i.toNat ∉ A.image (·.factorization p) := fun hm ↦
        hi (Finset.mem_image.mpr ⟨i.toNat, hm, Int.toNat_of_nonneg hi0⟩)
      have hfilt : A.filter (·.factorization p = i.toNat) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun a ha heq ↦ hnot (Finset.mem_image.mpr ⟨a, ha, heq⟩)
      rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div, Real.zero_rpow h1q_pos.ne']
    · rfl
  · have hterm : ∀ i ∈ sx, x i ^ q' =
        ((A.filter (·.factorization p = i.toNat)).card : ℝ) / (A.card : ℝ) := fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨n, _, rfl⟩
      dsimp [x]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq'.ne', Real.rpow_one]
    rw [Finset.sum_congr rfl hterm]
    dsimp [sx]
    rw [Finset.sum_image fun a _ b _ h ↦ Int.ofNat.inj h]
    have htoNat : ∀ n ∈ A.image (·.factorization p),
        ((A.filter (·.factorization p = (Int.ofNat n).toNat)).card : ℝ) / (A.card : ℝ) =
          ((A.filter (·.factorization p = n)).card : ℝ) / (A.card : ℝ) := fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl htoNat, ← Finset.sum_div]
    have hfib : A.card = ∑ n ∈ A.image (·.factorization p),
        (A.filter (·.factorization p = n)).card :=
      Finset.card_eq_sum_card_fiberwise fun a ha ↦ Finset.mem_image_of_mem _ ha
    have hfibR : ∑ n ∈ A.image (·.factorization p),
        ((A.filter (·.factorization p = n)).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hfib.symm
    rw [hfibR, div_self hA.ne']

private lemma rpow_inv_three_le_four_fifths : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 4 / 5 := by
  have hneg : (2 : ℝ) ^ (-(1 / 3 : ℝ)) = ((2 : ℝ)⁻¹) ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num)]
  have hpow : ((2 : ℝ)⁻¹) ^ (1 / 3 : ℝ) ≤ ((4 / 5 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have hcancel : ((4 / 5 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = 4 / 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith [hneg, hpow, hcancel]

private lemma inv_thousand_rpow_le {q : ℝ} (hq_pos : 0 < q) (hq3 : q ≤ 3) :
    ((1000 : ℝ)⁻¹) ^ (1 / q) ≤ 1 / 10 := by
  have h1 : ((1000 : ℝ)⁻¹) ^ (1 / q) ≤ ((1000 : ℝ)⁻¹) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (one_div_le_one_div_of_le hq_pos hq3)
  have h2 : ((1000 : ℝ)⁻¹) ^ (1 / 3 : ℝ) = 1 / 10 := by
    rw [show (1000 : ℝ)⁻¹ = (1 / 10 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  exact h1.trans_eq h2

private lemma nonneg_of_mem_prod_image_natCast {A B : Finset ℕ} {p : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ (A.image (·.factorization p)).image Int.ofNat ×ˢ
      (B.image (·.factorization p)).image Int.ofNat) :
    0 ≤ z.1 ∧ 0 ≤ z.2 := by
  rcases Finset.mem_product.mp hz with ⟨hz1, hz2⟩
  rcases Finset.mem_image.mp hz1 with ⟨n1, _, hn1⟩
  rcases Finset.mem_image.mp hz2 with ⟨n2, _, hn2⟩
  exact ⟨hn1 ▸ Int.natCast_nonneg n1, hn2 ▸ Int.natCast_nonneg n2⟩

private lemma pair_fiber_rpow_bound {ε M R δ μ α β AB : ℝ} {p s sbar ind d : ℕ}
    (hε0 : 0 < ε) (hM : 0 < M) (hR : 0 < R) (hδ0 : 0 < δ)
    (hμ : 0 < μ) (hα : 0 < α) (hβ : 0 < β) (hsm : sbar + ind ≤ s)
    (hbig : M * (1000 : ℝ) ^ s * δ ^ (-2 - ε) * R < AB)
    (hpair : (α * β) * AB ≤ M * (1000 : ℝ) ^ sbar *
      (δ * μ / (α * β)) ^ (-2 - ε) * (R * (p : ℝ) ^ (-(d : ℝ)))) :
    μ ≤ (((1000 : ℝ) ^ ind)⁻¹) ^ (1 / (2 + ε)) *
      ((p : ℝ) ^ (-(1 / (2 + ε)))) ^ d *
      α ^ ((1 + ε) / (2 + ε)) * β ^ ((1 + ε) / (2 + ε)) := by
  let q : ℝ := 2 + ε
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hαβ_pos : 0 < α * β := mul_pos hα hβ
  have h1000_le : (1000 : ℝ) ^ sbar * (1000 : ℝ) ^ ind ≤ (1000 : ℝ) ^ s := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hsm
  have h1000_div : (1000 : ℝ) ^ sbar ≤ (1000 : ℝ) ^ s / (1000 : ℝ) ^ ind :=
    (le_div_iff₀ (by positivity)).mpr h1000_le
  have hδij_rpow : (δ * μ / (α * β)) ^ (-2 - ε) =
      δ ^ (-2 - ε) * μ ^ (-2 - ε) * (α * β) ^ (2 + ε) := by
    rw [Real.div_rpow (mul_pos hδ0 hμ).le hαβ_pos.le, Real.mul_rpow hδ0.le hμ.le,
      show (-2 - ε : ℝ) = -(2 + ε) by ring, Real.rpow_neg hαβ_pos.le, div_inv_eq_mul]
  have hcommon_pos : 0 < M * (1000 : ℝ) ^ s * δ ^ (-2 - ε) * R := by positivity
  have hcomb : (α * β) * (M * (1000 : ℝ) ^ s * δ ^ (-2 - ε) * R) <
      (M * (1000 : ℝ) ^ s * δ ^ (-2 - ε) * R) *
        (((1000 : ℝ) ^ ind)⁻¹ * μ ^ (-2 - ε) * (α * β) ^ (2 + ε) * (p : ℝ) ^ (-(d : ℝ))) := by
    refine (mul_lt_mul_of_pos_left hbig hαβ_pos).trans_le (hpair.trans ?_)
    rw [hδij_rpow]
    have hrest_nn : 0 ≤ M * (δ ^ (-2 - ε) * μ ^ (-2 - ε) * (α * β) ^ (2 + ε)) *
        (R * (p : ℝ) ^ (-(d : ℝ))) := by positivity
    calc M * (1000 : ℝ) ^ sbar * (δ ^ (-2 - ε) * μ ^ (-2 - ε) * (α * β) ^ (2 + ε)) *
          (R * (p : ℝ) ^ (-(d : ℝ)))
        = (1000 : ℝ) ^ sbar * (M * (δ ^ (-2 - ε) * μ ^ (-2 - ε) * (α * β) ^ (2 + ε)) *
            (R * (p : ℝ) ^ (-(d : ℝ)))) := by ring
      _ ≤ ((1000 : ℝ) ^ s / (1000 : ℝ) ^ ind) *
            (M * (δ ^ (-2 - ε) * μ ^ (-2 - ε) * (α * β) ^ (2 + ε)) *
              (R * (p : ℝ) ^ (-(d : ℝ)))) := mul_le_mul_of_nonneg_right h1000_div hrest_nn
      _ = _ := by ring
  rw [mul_comm (α * β)] at hcomb
  have hcancel := lt_of_mul_lt_mul_left hcomb hcommon_pos.le
  rw [show (2 + ε : ℝ) = (1 + ε) + 1 by ring, Real.rpow_add_one hαβ_pos.ne',
    show (-2 - ε : ℝ) = -q by dsimp [q]; ring, Real.rpow_neg hμ.le] at hcancel
  have hμq_pos : 0 < μ ^ q := Real.rpow_pos_of_pos hμ q
  have hmul := mul_lt_mul_of_pos_left hcancel hμq_pos
  have hcancel_inv : μ ^ q * (((1000 : ℝ) ^ ind)⁻¹ * (μ ^ q)⁻¹ *
      ((α * β) ^ (1 + ε) * (α * β)) * (p : ℝ) ^ (-(d : ℝ))) =
      ((1000 : ℝ) ^ ind)⁻¹ * (α * β) ^ (1 + ε) * (p : ℝ) ^ (-(d : ℝ)) * (α * β) := by
    field_simp [hμq_pos.ne']
  rw [hcancel_inv] at hmul
  have hμq_le : μ ^ q ≤ ((1000 : ℝ) ^ ind)⁻¹ * (α * β) ^ (1 + ε) * (p : ℝ) ^ (-(d : ℝ)) :=
    (lt_of_mul_lt_mul_right hmul hαβ_pos.le).le
  have hraise := Real.rpow_le_rpow (by positivity) hμq_le (one_div_pos.mpr hq_pos).le
  have hLHS : (μ ^ q) ^ (1 / q) = μ := by
    rw [← Real.rpow_mul hμ.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp_fac : ((p : ℝ) ^ (-(d : ℝ))) ^ (1 / q) = ((p : ℝ) ^ (-(1 / q))) ^ d := by
    rw [← Real.rpow_mul hp_nn, ← Real.rpow_natCast, ← Real.rpow_mul hp_nn]; congr 1; ring
  have hαβ_fac : ((α * β) ^ (1 + ε)) ^ (1 / q) =
      α ^ ((1 + ε) / (2 + ε)) * β ^ ((1 + ε) / (2 + ε)) := by
    rw [← Real.rpow_mul hαβ_pos.le, Real.mul_rpow hα.le hβ.le,
      show (1 + ε) * (1 / q) = (1 + ε) / (2 + ε) by dsimp [q]; ring]
  rw [hLHS, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), hp_fac, hαβ_fac] at hraise
  exact hraise.trans_eq (by dsimp [q]; ring)

/-- Shared local concentration engine at a prime `p`: given a large pair set `Ω ⊆ A ×ˢ B`
violating the `M * 1000 ^ s * δ ^ (-2 - ε) * R` bound and upper bounds on all nonempty
`(i, j)`-valuation fibers `(Abar, Bbar)` with scale `R * p ^ (-|i - j|)`, proves `p₀ < p` and
local diagonal concentration around some `k : ℕ` (either `0` or attained in both `A` and `B`).
-/
theorem local_conc_of_pair_bounds {ε R M δ : ℝ} {p₀ p : ℕ} {A B : Finset ℕ}
    {Ω : Finset (ℕ × ℕ)}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hp : p.Prime) (hpP : p ∈ finsetSupportPrimes (A ∪ B))
    (hR : 0 < R) (hM : 0 < M) (hδ0 : 0 < δ)
    (hA0 : ∀ a ∈ A, a ≠ 0) (hB0 : ∀ b ∈ B, b ≠ 0) (hΩ : Ω ⊆ A ×ˢ B)
    (hsize : δ * (A.card : ℝ) * (B.card : ℝ) ≤ (Ω.card : ℝ))
    (hbig : M * (1000 : ℝ) ^ (smallPrimes p₀ (A ∪ B)).card * δ ^ (-2 - ε) * R <
      (A.card : ℝ) * (B.card : ℝ))
    (hpair : ∀ i j : ℕ,
      let Ai := A.filter (·.factorization p = i)
      let Bj := B.filter (·.factorization p = j)
      let Abar := Ai.image (· / p ^ i)
      let Bbar := Bj.image (· / p ^ j)
      let Ωij := Ω ∩ (Ai ×ˢ Bj)
      let δij := δ * ((Ωij.card : ℝ) / (Ω.card : ℝ)) /
        (((Ai.card : ℝ) / (A.card : ℝ)) * ((Bj.card : ℝ) / (B.card : ℝ)))
      Ωij.Nonempty → 0 < δij → δij ≤ 1 →
        (Abar.card : ℝ) * (Bbar.card : ℝ) ≤
          M * (1000 : ℝ) ^ (smallPrimes p₀ (Abar ∪ Bbar)).card * δij ^ (-2 - ε) *
            (R * (p : ℝ) ^ (-(((i : ℤ) - (j : ℤ)).natAbs : ℝ)))) :
    p₀ < p ∧ ∃ k : ℕ,
      (k = 0 ∨ ((A.filter (·.factorization p = k)).Nonempty ∧
        (B.filter (·.factorization p = k)).Nonempty)) ∧
      ((Ω.filter fun ab ↦
        2 ≤ ((ab.1.factorization p : ℤ) - (k : ℤ)).natAbs +
            ((ab.2.factorization p : ℤ) - (k : ℤ)).natAbs).card : ℝ) ≤
        concConst ε * (p : ℝ) ^ (-1 - ε / 3) * (Ω.card : ℝ) := by
  classical
  have hLHS_pos : 0 < M * (1000 : ℝ) ^ (smallPrimes p₀ (A ∪ B)).card * δ ^ (-2 - ε) * R := by
    positivity
  have hAB_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := hLHS_pos.trans hbig
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := pos_of_mul_pos_left hAB_pos (Nat.cast_nonneg _)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := pos_of_mul_pos_right hAB_pos (Nat.cast_nonneg _)
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) :=
    (mul_pos (mul_pos hδ0 hA_pos) hB_pos).trans_le hsize
  let q : ℝ := 2 + ε
  let q' : ℝ := (2 + ε) / (1 + ε)
  have hq_pos : 0 < q := by linarith
  have hq3 : q ≤ 3 := by dsimp [q]; linarith
  have hq'_pos : 0 < q' := by positivity
  let Ai : ℕ → Finset ℕ := fun i ↦ A.filter (·.factorization p = i)
  let Bj : ℕ → Finset ℕ := fun j ↦ B.filter (·.factorization p = j)
  let Ωij : ℕ → ℕ → Finset (ℕ × ℕ) := fun i j ↦ Ω ∩ (Ai i ×ˢ Bj j)
  let α : ℕ → ℝ := fun i ↦ ((Ai i).card : ℝ) / (A.card : ℝ)
  let β : ℕ → ℝ := fun j ↦ ((Bj j).card : ℝ) / (B.card : ℝ)
  let sx : Finset ℤ := (A.image (·.factorization p)).image Int.ofNat
  let sy : Finset ℤ := (B.image (·.factorization p)).image Int.ofNat
  let S : Finset (ℤ × ℤ) := sx ×ˢ sy
  let w : ℤ × ℤ → ℝ := fun z ↦
    if 0 ≤ z.1 ∧ 0 ≤ z.2 then ((Ωij z.1.toNat z.2.toNat).card : ℝ) / (Ω.card : ℝ) else 0
  let x : ℤ → ℝ := fun i ↦ if 0 ≤ i then (α i.toNat) ^ (1 / q') else 0
  let y : ℤ → ℝ := fun j ↦ if 0 ≤ j then (β j.toNat) ^ (1 / q') else 0
  let c : ℝ := if p ≤ p₀ then 1 / 10 else 1
  let lam : ℝ := (p : ℝ) ^ (-(1 / q))
  have hc1 : c ≤ 1 := by dsimp [c]; split_ifs <;> norm_num
  have hlam0 : 0 ≤ lam := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hlam45 : lam ≤ 4 / 5 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have h1 : lam ≤ (2 : ℝ) ^ (-(1 / q)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith [one_div_pos.mpr hq_pos])
    have h2 : (2 : ℝ) ^ (-(1 / q)) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (one_div_le_one_div_of_le hq_pos hq3))
    exact h1.trans (h2.trans rpow_inv_three_le_four_fifths)
  have hw0 : ∀ z ∈ S, 0 ≤ w z := fun z _ ↦ by dsimp [w]; split_ifs <;> positivity
  let f : ℕ × ℕ → ℤ × ℤ := fun ab ↦ ((ab.1.factorization p : ℤ), (ab.2.factorization p : ℤ))
  have hfiber : ∀ z : ℤ × ℤ, 0 ≤ z.1 ∧ 0 ≤ z.2 →
      Ω.filter (fun ab ↦ f ab = z) = Ωij z.1.toNat z.2.toNat := by
    intro z ⟨hz1, hz2⟩
    ext ab
    simp only [Ωij, Ai, Bj, f, Finset.mem_filter, Finset.mem_inter, Finset.mem_product]
    constructor
    · rintro ⟨habΩ, hfab⟩
      have habAB := Finset.mem_product.mp (hΩ habΩ)
      have h1 : ab.1.factorization p = z.1.toNat := by have := congrArg Prod.fst hfab; omega
      have h2 : ab.2.factorization p = z.2.toNat := by have := congrArg Prod.snd hfab; omega
      exact ⟨habΩ, ⟨habAB.1, h1⟩, ⟨habAB.2, h2⟩⟩
    · rintro ⟨habΩ, ⟨_, h1⟩, ⟨_, h2⟩⟩
      exact ⟨habΩ, Prod.ext (by change (ab.1.factorization p : ℤ) = z.1; omega)
        (by change (ab.2.factorization p : ℤ) = z.2; omega)⟩
  have hw1 : ∑ z ∈ S, w z = 1 := by
    have hterm : ∀ z ∈ S, w z = ((Ω.filter fun ab ↦ f ab = z).card : ℝ) / (Ω.card : ℝ) := by
      intro z hz
      have h0 := nonneg_of_mem_prod_image_natCast hz
      dsimp [w]
      rw [ite_eq_left h0, hfiber z h0]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hmaps : Set.MapsTo f (Ω : Set (ℕ × ℕ)) (S : Set (ℤ × ℤ)) := fun ab hab ↦ by
      have habAB := Finset.mem_product.mp (hΩ hab)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ habAB.1),
         Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ habAB.2)⟩
    have hfibR : ∑ z ∈ S, ((Ω.filter fun ab ↦ f ab = z).card : ℝ) = (Ω.card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps).symm
    rw [hfibR, div_self hΩ_pos.ne']
  have hx_prop := lp_unit_of_factorization_fibers A p hq'_pos hA_pos
  have hy_prop := lp_unit_of_factorization_fibers B p hq'_pos hB_pos
  have hbd : ∀ i j : ℤ,
      (if (i, j) ∈ S then w (i, j) else 0) ≤ c * lam ^ (i - j).natAbs * x i * y j := by
    intro i j
    by_cases hij : (i, j) ∈ S
    · simp only [hij, ↓reduceIte]
      have hij_nn := nonneg_of_mem_prod_image_natCast hij
      set i' : ℕ := i.toNat
      set j' : ℕ := j.toNat
      have hi'_eq : (i' : ℤ) = i := Int.toNat_of_nonneg hij_nn.1
      have hj'_eq : (j' : ℤ) = j := Int.toNat_of_nonneg hij_nn.2
      dsimp [w]
      rw [ite_eq_left hij_nn]
      by_cases hΩij : (Ωij i' j').Nonempty
      · rcases hΩij with ⟨ab0, hab0⟩
        have hab0_prod := Finset.mem_product.mp (Finset.mem_inter.mp hab0).2
        have hAi_pos : (0 : ℝ) < ((Ai i').card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ab0.1, hab0_prod.1⟩)
        have hBj_pos : (0 : ℝ) < ((Bj j').card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ab0.2, hab0_prod.2⟩)
        have hΩij_pos : (0 : ℝ) < ((Ωij i' j').card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ab0, hab0⟩)
        have hα_pos : 0 < α i' := div_pos hAi_pos hA_pos
        have hβ_pos : 0 < β j' := div_pos hBj_pos hB_pos
        let μij : ℝ := ((Ωij i' j').card : ℝ) / (Ω.card : ℝ)
        have hμ_pos : 0 < μij := div_pos hΩij_pos hΩ_pos
        let δij : ℝ := δ * μij / (α i' * β j')
        have hδij_pos : 0 < δij := by positivity
        have hδij_le : δij ≤ 1 := by
          have hsub_R : ((Ωij i' j').card : ℝ) ≤ ((Ai i').card : ℝ) * ((Bj j').card : ℝ) := by
            exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq
              (Finset.card_product _ _)
          have hnum : δ * ((Ωij i' j').card : ℝ) * (A.card : ℝ) * (B.card : ℝ) ≤
              (Ω.card : ℝ) * ((Ai i').card : ℝ) * ((Bj j').card : ℝ) := by
            calc δ * ((Ωij i' j').card : ℝ) * (A.card : ℝ) * (B.card : ℝ)
                = (δ * (A.card : ℝ) * (B.card : ℝ)) * ((Ωij i' j').card : ℝ) := by ring
              _ ≤ (Ω.card : ℝ) * (((Ai i').card : ℝ) * ((Bj j').card : ℝ)) :=
                  mul_le_mul hsize hsub_R (Nat.cast_nonneg _) hΩ_pos.le
              _ = (Ω.card : ℝ) * ((Ai i').card : ℝ) * ((Bj j').card : ℝ) := by ring
          rw [show δij = (δ * μij) / (α i' * β j') from rfl,
            div_le_one (mul_pos hα_pos hβ_pos)]
          dsimp [μij, α, β]
          rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ hΩ_pos (mul_pos hA_pos hB_pos)]
          linarith
        have hpair_bd := hpair i' j' ⟨ab0, hab0⟩ hδij_pos hδij_le
        have hAi_prop : ∀ a ∈ Ai i', a ≠ 0 ∧ a.factorization p = i' := fun a ha ↦
          ⟨hA0 a (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
        have hBj_prop : ∀ b ∈ Bj j', b ≠ 0 ∧ b.factorization p = j' := fun b hb ↦
          ⟨hB0 b (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩
        have hLHS_bar : (((Ai i').image (· / p ^ i')).card : ℝ) *
            (((Bj j').image (· / p ^ j')).card : ℝ) =
            (α i' * β j') * ((A.card : ℝ) * (B.card : ℝ)) := by
          rw [card_image_div_prime_pow hp hAi_prop, card_image_div_prime_pow hp hBj_prop]
          dsimp [α, β]
          field_simp [hA_pos.ne', hB_pos.ne']
        rw [hLHS_bar] at hpair_bd
        have hsm_le := smallPrimes_image_div_card_le hp hpP (Finset.filter_subset _ A)
          (Finset.filter_subset _ B) hAi_prop hBj_prop (p₀ := p₀)
        have hμ_bd := pair_fiber_rpow_bound hε0 hM hR hδ0 hμ_pos hα_pos hβ_pos hsm_le
          hbig hpair_bd
        have hc_fac : (((1000 : ℝ) ^ (if p ≤ p₀ then 1 else 0))⁻¹) ^ (1 / (2 + ε)) ≤ c := by
          by_cases hp0 : p ≤ p₀
          · simp only [c, hp0, ↓reduceIte, pow_one]
            exact inv_thousand_rpow_le hq_pos hq3
          · simp only [c, hp0, ↓reduceIte, pow_zero, inv_one, Real.one_rpow, le_refl]
        have hnat : ((i' : ℤ) - (j' : ℤ)).natAbs = (i - j).natAbs := by rw [hi'_eq, hj'_eq]
        have hxy_eq : α i' ^ ((1 + ε) / (2 + ε)) * β j' ^ ((1 + ε) / (2 + ε)) = x i * y j := by
          dsimp [x, y, q']
          rw [ite_eq_left hij_nn.1, ite_eq_left hij_nn.2, one_div_div]
        rw [hnat] at hμ_bd
        refine hμ_bd.trans ?_
        calc (((1000 : ℝ) ^ (if p ≤ p₀ then 1 else 0))⁻¹) ^ (1 / (2 + ε)) *
              ((p : ℝ) ^ (-(1 / (2 + ε)))) ^ (i - j).natAbs *
              α i' ^ ((1 + ε) / (2 + ε)) * β j' ^ ((1 + ε) / (2 + ε))
            = (((1000 : ℝ) ^ (if p ≤ p₀ then 1 else 0))⁻¹) ^ (1 / (2 + ε)) *
                lam ^ (i - j).natAbs * (x i * y j) := by
              rw [← hxy_eq]; dsimp [lam, q]; ring
          _ ≤ c * lam ^ (i - j).natAbs * (x i * y j) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc_fac (pow_nonneg hlam0 _))
                (mul_nonneg (hx_prop.1 i) (hy_prop.1 j))
          _ = c * lam ^ (i - j).natAbs * x i * y j := by ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hΩij
        rw [hΩij, Finset.card_empty, Nat.cast_zero, zero_div]
        have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
        exact mul_nonneg (mul_nonneg (mul_nonneg hc0 (pow_nonneg hlam0 _)) (hx_prop.1 i))
          (hy_prop.1 j)
    · simp only [hij, ↓reduceIte]
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (mul_nonneg hc0 (pow_nonneg hlam0 _)) (hx_prop.1 i))
        (hy_prop.1 j)
  rcases concConst_spec hε0 hε1 S sx sy w x y hc1 hlam0 hlam45 hw0 hw1
      hx_prop.1 hx_prop.2.1 hx_prop.2.2 hy_prop.1 hy_prop.2.1 hy_prop.2.2 hbd with
    ⟨hc9, k, hk_supp, htail⟩
  have hp0_lt : p₀ < p := by
    by_contra hle; push Not at hle
    have hc_val : c = 1 / 10 := ite_eq_left hle
    rw [hc_val] at hc9; norm_num at hc9
  have hk_nonneg : 0 ≤ k := by
    rcases hk_supp with rfl | ⟨hxk, _⟩
    · exact le_rfl
    · by_contra hlt; push Not at hlt
      have hx0 : x k = 0 := by dsimp [x]; exact ite_eq_right (not_le.mpr hlt)
      linarith
  let kNat : ℕ := k.toNat
  have hkNat_eq : (kNat : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
  have hkNat_supp : kNat = 0 ∨
      ((A.filter (·.factorization p = kNat)).Nonempty ∧
        (B.filter (·.factorization p = kNat)).Nonempty) := by
    rcases hk_supp with rfl | ⟨hxk, hyk⟩
    · exact Or.inl rfl
    · right
      dsimp [x, y] at hxk hyk
      rw [ite_eq_left hk_nonneg] at hxk hyk
      have h1q : 1 / q' ≠ 0 := (one_div_pos.mpr hq'_pos).ne'
      have hAx : (A.filter (·.factorization p = kNat)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        dsimp [α, Ai] at hxk
        rw [show k.toNat = kNat from rfl, hemp, Finset.card_empty, Nat.cast_zero, zero_div,
          Real.zero_rpow h1q] at hxk
        exact lt_irrefl 0 hxk
      have hBy : (B.filter (·.factorization p = kNat)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        dsimp [β, Bj] at hyk
        rw [show k.toNat = kNat from rfl, hemp, Finset.card_empty, Nat.cast_zero, zero_div,
          Real.zero_rpow h1q] at hyk
        exact lt_irrefl 0 hyk
      exact ⟨hAx, hBy⟩
  let Sfar := S.filter fun z ↦ 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs
  let Ωfar := Ω.filter fun ab ↦
    2 ≤ ((ab.1.factorization p : ℤ) - (kNat : ℤ)).natAbs +
        ((ab.2.factorization p : ℤ) - (kNat : ℤ)).natAbs
  have hsum_far : ∑ z ∈ Sfar, w z = (Ωfar.card : ℝ) / (Ω.card : ℝ) := by
    have hterm : ∀ z ∈ Sfar, w z = ((Ωfar.filter fun ab ↦ f ab = z).card : ℝ) / (Ω.card : ℝ) := by
      intro z hz
      have h0 := nonneg_of_mem_prod_image_natCast (Finset.mem_filter.mp hz).1
      have hz_far := (Finset.mem_filter.mp hz).2
      have hfilt_eq : Ωfar.filter (fun ab ↦ f ab = z) = Ω.filter (fun ab ↦ f ab = z) := by
        ext ab
        simp only [Ωfar, f, Finset.mem_filter]
        refine ⟨fun ⟨⟨hab, _⟩, hfab⟩ ↦ ⟨hab, hfab⟩, fun ⟨hab, hfab⟩ ↦ ⟨⟨hab, ?_⟩, hfab⟩⟩
        rw [show (ab.1.factorization p : ℤ) = z.1 from congrArg Prod.fst hfab,
          show (ab.2.factorization p : ℤ) = z.2 from congrArg Prod.snd hfab, hkNat_eq]
        exact hz_far
      dsimp [w]
      rw [ite_eq_left h0, ← hfiber z h0, hfilt_eq]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hmaps : Set.MapsTo f (Ωfar : Set (ℕ × ℕ)) (Sfar : Set (ℤ × ℤ)) := fun ab hab ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hab ⊢
      have habAB := Finset.mem_product.mp (hΩ hab.1)
      refine ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ habAB.1),
         Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ habAB.2)⟩, ?_⟩
      simpa [f, hkNat_eq] using hab.2
    have hfibR : ∑ z ∈ Sfar, ((Ωfar.filter fun ab ↦ f ab = z).card : ℝ) = (Ωfar.card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps).symm
    rw [hfibR]
  have hlam_pow : lam ^ ((2 + ε) + ε) ≤ (p : ℝ) ^ (-1 - ε / 3) := by
    dsimp [lam, q]
    rw [← Real.rpow_mul (Nat.cast_nonneg p)]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) ?_
    have h2ε_pos : 0 < 2 + ε := by linarith
    have heq : -(1 / (2 + ε)) * ((2 + ε) + ε) = -1 - ε / (2 + ε) := by
      field_simp [h2ε_pos.ne']; ring
    rw [heq]
    linarith [div_le_div_of_nonneg_left hε0.le h2ε_pos (by linarith : 2 + ε ≤ 3)]
  have hfinal : (Ωfar.card : ℝ) ≤ concConst ε * (p : ℝ) ^ (-1 - ε / 3) * (Ω.card : ℝ) := by
    rw [hsum_far] at htail
    exact ((div_le_iff₀ hΩ_pos).mp htail).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlam_pow (concConst_pos ε).le) hΩ_pos.le)
  exact ⟨hp0_lt, kNat, hkNat_supp, hfinal⟩

/-- Shared global concentration engine: combines local diagonal concentration bounds at every
prime `p ∈ finsetSupportPrimes (A ∪ B)` into a global base `N > 0` (whose prime exponents are
`0` outside `finsetSupportPrimes (A ∪ B)` and either `0` or attained in both `A` and `B`) and a
subset `Ω' ⊆ Ω` of size at least `|Ω| / 2` on which `|v_p(a / N)| + |v_p(b / N)| ≤ 1` for all
primes `p`. -/
theorem global_conc_of_local {ε : ℝ} {A B : Finset ℕ} {Ω : Finset (ℕ × ℕ)}
    (hε0 : 0 < ε) (hA0 : ∀ a ∈ A, a ≠ 0) (hB0 : ∀ b ∈ B, b ≠ 0) (hΩ : Ω ⊆ A ×ˢ B)
    (hlocal : ∀ p ∈ finsetSupportPrimes (A ∪ B),
      smallPrimeThreshold ε < p ∧ ∃ k : ℕ,
        (k = 0 ∨ ((A.filter (·.factorization p = k)).Nonempty ∧
          (B.filter (·.factorization p = k)).Nonempty)) ∧
        ((Ω.filter fun ab ↦
          2 ≤ ((ab.1.factorization p : ℤ) - (k : ℤ)).natAbs +
              ((ab.2.factorization p : ℤ) - (k : ℤ)).natAbs).card : ℝ) ≤
          concConst ε * (p : ℝ) ^ (-1 - ε / 3) * (Ω.card : ℝ)) :
    ∃ N : ℕ, 0 < N ∧
      (∀ p : ℕ, (p ∉ finsetSupportPrimes (A ∪ B) → N.factorization p = 0) ∧
        (p ∈ finsetSupportPrimes (A ∪ B) → N.factorization p = 0 ∨
          ((A.filter (·.factorization p = N.factorization p)).Nonempty ∧
           (B.filter (·.factorization p = N.factorization p)).Nonempty))) ∧
      ∃ Ω' ⊆ Ω, (Ω.card : ℝ) / 2 ≤ (Ω'.card : ℝ) ∧
        ∀ ab ∈ Ω', ∀ p, p.Prime →
          |padicValRat p ((ab.1 : ℚ) / (N : ℚ))| + |padicValRat p ((ab.2 : ℚ) / (N : ℚ))| ≤ 1 := by
  classical
  let P : Finset ℕ := finsetSupportPrimes (A ∪ B)
  let k : ℕ → ℕ := fun p ↦ if hp : p ∈ P then (hlocal p hp).2.choose else 0
  let N : ℕ := ∏ p ∈ P, p ^ k p
  let Ω' : Finset (ℕ × ℕ) := Ω.filter fun ab ↦
    ∀ p ∈ P, ((ab.1.factorization p : ℤ) - (k p : ℤ)).natAbs +
      ((ab.2.factorization p : ℤ) - (k p : ℤ)).natAbs ≤ 1
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ prime_of_mem_finsetSupportPrimes hp
  have hN_pos : 0 < N := Finset.prod_pos fun p hp ↦ pow_pos (hP_prime p hp).pos _
  have hN_fac : ∀ q : ℕ, N.factorization q = if q ∈ P then k q else 0 := fun q ↦ by
    have hnz : ∀ p ∈ P, p ^ k p ≠ 0 := fun p hp ↦ pow_ne_zero _ (hP_prime p hp).ne_zero
    rw [Nat.factorization_prod_apply hnz]
    have hterm : ∀ p ∈ P, (p ^ k p).factorization q = if p = q then k p else 0 := fun p hp ↦ by
      rw [(hP_prime p hp).factorization_pow, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm]
    by_cases hq : q ∈ P
    · simp only [hq, ↓reduceIte]
      rw [Finset.sum_eq_single q (fun p _ hpq ↦ ite_eq_right hpq)
        (fun h ↦ absurd hq h), ite_eq_left rfl]
    · simp only [hq, ↓reduceIte]
      exact Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun (h : p = q) ↦ hq (h ▸ hp)
  have hN_supp : ∀ p : ℕ, (p ∉ P → N.factorization p = 0) ∧
      (p ∈ P → N.factorization p = 0 ∨
        ((A.filter (·.factorization p = N.factorization p)).Nonempty ∧
         (B.filter (·.factorization p = N.factorization p)).Nonempty)) := by
    intro p
    refine ⟨fun hp ↦ by rw [hN_fac p]; exact ite_eq_right hp, fun hp ↦ ?_⟩
    have hNp : N.factorization p = k p := by rw [hN_fac p]; exact ite_eq_left hp
    have hk_eq : k p = (hlocal p hp).2.choose := dite_eq_left hp
    rw [hNp]
    convert (hlocal p hp).2.choose_spec.1
  have hΩ'_sub : Ω' ⊆ Ω := Finset.filter_subset _ Ω
  have hΩ'_card : (Ω.card : ℝ) / 2 ≤ (Ω'.card : ℝ) := by
    have hsdiff_sub : Ω \ Ω' ⊆ P.biUnion fun p ↦ Ω.filter fun ab ↦
        2 ≤ ((ab.1.factorization p : ℤ) - (k p : ℤ)).natAbs +
            ((ab.2.factorization p : ℤ) - (k p : ℤ)).natAbs := by
      intro ab hab
      rcases Finset.mem_sdiff.mp hab with ⟨habΩ, habΩ'⟩
      have hnot : ¬ ∀ p ∈ P,
          ((ab.1.factorization p : ℤ) - (k p : ℤ)).natAbs +
            ((ab.2.factorization p : ℤ) - (k p : ℤ)).natAbs ≤ 1 := fun h ↦
        habΩ' (Finset.mem_filter.mpr ⟨habΩ, h⟩)
      push Not at hnot
      rcases hnot with ⟨p, hpP, hgt⟩
      exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_filter.mpr ⟨habΩ, by omega⟩⟩
    have hcard_sdiff : ((Ω \ Ω').card : ℝ) ≤
        ∑ p ∈ P, ((Ω.filter fun ab ↦
          2 ≤ ((ab.1.factorization p : ℤ) - (k p : ℤ)).natAbs +
              ((ab.2.factorization p : ℤ) - (k p : ℤ)).natAbs).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsdiff_sub).trans Finset.card_biUnion_le
    have hsum_le : ∑ p ∈ P, ((Ω.filter fun ab ↦
        2 ≤ ((ab.1.factorization p : ℤ) - (k p : ℤ)).natAbs +
            ((ab.2.factorization p : ℤ) - (k p : ℤ)).natAbs).card : ℝ) ≤
        (concConst ε * ∑ p ∈ P, (p : ℝ) ^ (-1 - ε / 3)) * (Ω.card : ℝ) := by
      calc ∑ p ∈ P, ((Ω.filter fun ab ↦
              2 ≤ ((ab.1.factorization p : ℤ) - (k p : ℤ)).natAbs +
                  ((ab.2.factorization p : ℤ) - (k p : ℤ)).natAbs).card : ℝ)
          ≤ ∑ p ∈ P, concConst ε * (p : ℝ) ^ (-1 - ε / 3) * (Ω.card : ℝ) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hk_eq : k p = (hlocal p hp).2.choose := dite_eq_left hp
            simpa only [hk_eq] using (hlocal p hp).2.choose_spec.2
        _ = (concConst ε * ∑ p ∈ P, (p : ℝ) ^ (-1 - ε / 3)) * (Ω.card : ℝ) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hthr : concConst ε * ∑ p ∈ P, (p : ℝ) ^ (-1 - ε / 3) ≤ 1 / 2 :=
      smallPrimeThreshold_spec hε0 fun p hp ↦ ⟨(hlocal p hp).1, hP_prime p hp⟩
    have hsdiff_le : ((Ω \ Ω').card : ℝ) ≤ (1 / 2 : ℝ) * (Ω.card : ℝ) :=
      hcard_sdiff.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hthr (Nat.cast_nonneg _)))
    have hsplit : (Ω'.card : ℝ) + ((Ω \ Ω').card : ℝ) = (Ω.card : ℝ) := by
      exact_mod_cast (add_comm (Ω \ Ω').card Ω'.card ▸
        Finset.card_sdiff_add_card_eq_card hΩ'_sub)
    linarith
  refine ⟨N, hN_pos, hN_supp, Ω', hΩ'_sub, hΩ'_card, fun ab hab p hp ↦ ?_⟩
  rcases Finset.mem_filter.mp hab with ⟨habΩ, habP⟩
  have habAB := Finset.mem_product.mp (hΩ habΩ)
  have ha0 : ab.1 ≠ 0 := hA0 ab.1 habAB.1
  have hb0 : ab.2 ≠ 0 := hB0 ab.2 habAB.2
  rw [padicValRat_div_nat hp ha0 hN_pos.ne', padicValRat_div_nat hp hb0 hN_pos.ne', hN_fac p]
  by_cases hpP : p ∈ P
  · rw [ite_eq_left hpP]
    have hcast : (((ab.1.factorization p : ℤ) - (k p : ℤ)).natAbs : ℤ) +
        (((ab.2.factorization p : ℤ) - (k p : ℤ)).natAbs : ℤ) ≤ 1 := by
      exact_mod_cast habP p hpP
    simpa only [← Int.abs_eq_natAbs] using hcast
  · rw [ite_eq_right hpP]
    have ha_fac : ab.1.factorization p = 0 := by
      by_contra hne
      exact hpP (mem_finsetSupportPrimes_iff.mpr ⟨ab.1, Finset.mem_union_left _ habAB.1,
        hp, (hp.dvd_iff_one_le_factorization ha0).mpr (Nat.pos_of_ne_zero hne), ha0⟩)
    have hb_fac : ab.2.factorization p = 0 := by
      by_contra hne
      exact hpP (mem_finsetSupportPrimes_iff.mpr ⟨ab.2, Finset.mem_union_right _ habAB.2,
        hp, (hp.dvd_iff_one_le_factorization hb0).mpr (Nat.pos_of_ne_zero hne), hb0⟩)
    simp [ha_fac, hb_fac]

end ConcentrationEngines

section MinimalCounterexample

private lemma ne_zero_of_pos_le {S : Finset ℕ} {X : ℝ} (hX : 0 < X)
    (hS : ∀ a ∈ S, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X) : ∀ a ∈ S, a ≠ 0 := fun a ha h0 ↦ by
  have hXa := (hS a ha).1
  rw [h0, Nat.cast_zero] at hXa
  linarith

private lemma gcdPairsGe_subset_product (A B : Finset ℕ) (D : ℝ) :
    gcdPairsGe A B D ⊆ A ×ˢ B := fun ab hab ↦ by
  rw [mem_gcdPairsGe_iff] at hab
  exact Finset.mem_product.mpr ⟨hab.1, hab.2.1⟩

private lemma interval_image_div_prime_pow {S : Finset ℕ} {X : ℝ} {p i : ℕ}
    (hp : p.Prime) (hS : ∀ a ∈ S, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hSi : ∀ a ∈ S.filter (·.factorization p = i), a ≠ 0 ∧ a.factorization p = i) :
    ∀ a' ∈ (S.filter (·.factorization p = i)).image (· / p ^ i),
      X / (p : ℝ) ^ i ≤ (a' : ℝ) ∧ (a' : ℝ) ≤ 2 * (X / (p : ℝ) ^ i) := by
  intro a' ha'
  rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
  have haS := (Finset.mem_filter.mp ha).1
  have ha_dvd : p ^ i ∣ a := pow_factorization_dvd (hSi a ha).1 hp (hSi a ha).2.symm.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hcast : ((a / p ^ i : ℕ) : ℝ) = (a : ℝ) / (p : ℝ) ^ i := by
    rw [Nat.cast_div ha_dvd (Nat.cast_ne_zero.mpr (pow_ne_zero i hp.ne_zero)), Nat.cast_pow]
  rw [hcast]
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ i := pow_pos hp_pos i
  exact ⟨div_le_div_of_nonneg_right (hS a haS).1 hpow_pos.le,
    (div_le_div_of_nonneg_right (hS a haS).2 hpow_pos.le).trans_eq (by ring)⟩

private theorem minimal_counterexample_p_of_const {M ε X Y D δ : ℝ} {A B : Finset ℕ} {p : ℕ}
    (hM : 0 < M) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hX : 0 < X) (hY : 0 < Y) (hD : 0 < D) (hδ0 : 0 < δ)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hB : ∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y)
    (hsize : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ))
    (hbig : M * (1000 : ℝ) ^ (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card *
      δ ^ (-2 - ε) * (X * Y / D ^ 2) < (A.card : ℝ) * (B.card : ℝ))
    (hmin : ∀ {X' Y' D' δ' : ℝ} {A' B' : Finset ℕ},
      0 < X' → 0 < Y' → 0 < D' → 0 < δ' → δ' ≤ 1 →
      (∀ a ∈ A', X' ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X') →
      (∀ b ∈ B', Y' ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y') →
      δ' * (A'.card : ℝ) * (B'.card : ℝ) ≤ ((gcdPairsGe A' B' D').card : ℝ) →
      (finsetSupportPrimes (A' ∪ B')).card < (finsetSupportPrimes (A ∪ B)).card →
      (A'.card : ℝ) * (B'.card : ℝ) ≤
        M * (1000 : ℝ) ^ (smallPrimes (smallPrimeThreshold ε) (A' ∪ B')).card *
          δ' ^ (-2 - ε) * (X' * Y' / D' ^ 2))
    (hpP : p ∈ finsetSupportPrimes (A ∪ B)) :
    smallPrimeThreshold ε < p ∧ ∃ k : ℕ,
      (k = 0 ∨ ((A.filter (·.factorization p = k)).Nonempty ∧
        (B.filter (·.factorization p = k)).Nonempty)) ∧
      (((gcdPairsGe A B D).filter fun ab ↦
        2 ≤ ((ab.1.factorization p : ℤ) - (k : ℤ)).natAbs +
            ((ab.2.factorization p : ℤ) - (k : ℤ)).natAbs).card : ℝ) ≤
        concConst ε * (p : ℝ) ^ (-1 - ε / 3) * ((gcdPairsGe A B D).card : ℝ) := by
  classical
  have hp : p.Prime := prime_of_mem_finsetSupportPrimes hpP
  have hA0 := ne_zero_of_pos_le hX hA
  have hB0 := ne_zero_of_pos_le hY hB
  have hΩsub := gcdPairsGe_subset_product A B D
  have hR : 0 < X * Y / D ^ 2 := by positivity
  have hAB_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
    have hpos : 0 < M * (1000 : ℝ) ^ (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card *
        δ ^ (-2 - ε) * (X * Y / D ^ 2) := by positivity
    exact hpos.trans hbig
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := pos_of_mul_pos_left hAB_pos (Nat.cast_nonneg _)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := pos_of_mul_pos_right hAB_pos (Nat.cast_nonneg _)
  have hΩ_pos : (0 : ℝ) < ((gcdPairsGe A B D).card : ℝ) :=
    (mul_pos (mul_pos hδ0 hA_pos) hB_pos).trans_le hsize
  refine local_conc_of_pair_bounds (p₀ := smallPrimeThreshold ε) (R := X * Y / D ^ 2)
    (M := M) hε0 hε1 hp hpP hR hM hδ0 hA0 hB0 hΩsub hsize hbig ?_
  intro i j Ai Bj Abar Bbar Ωij δij hΩij hδij0 hδij1
  let X' : ℝ := X / (p : ℝ) ^ i
  let Y' : ℝ := Y / (p : ℝ) ^ j
  let D' : ℝ := D / (p : ℝ) ^ min i j
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hX' : 0 < X' := div_pos hX (pow_pos hpR_pos i)
  have hY' : 0 < Y' := div_pos hY (pow_pos hpR_pos j)
  have hD' : 0 < D' := div_pos hD (pow_pos hpR_pos (min i j))
  have hAi_prop : ∀ a ∈ Ai, a ≠ 0 ∧ a.factorization p = i := fun a ha ↦
    ⟨hA0 a (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
  have hBj_prop : ∀ b ∈ Bj, b ≠ 0 ∧ b.factorization p = j := fun b hb ↦
    ⟨hB0 b (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩
  have hAbar_bd := interval_image_div_prime_pow hp hA hAi_prop
  have hBbar_bd := interval_image_div_prime_pow hp hB hBj_prop
  have hAbar_card : Abar.card = Ai.card := card_image_div_prime_pow hp hAi_prop
  have hBbar_card : Bbar.card = Bj.card := card_image_div_prime_pow hp hBj_prop
  have hΩij_map : Ωij.card ≤ (gcdPairsGe Abar Bbar D').card := by
    let g : ℕ × ℕ → ℕ × ℕ := fun ab ↦ (ab.1 / p ^ i, ab.2 / p ^ j)
    have hmaps : Ωij.image g ⊆ gcdPairsGe Abar Bbar D' := by
      intro uv huv
      rcases Finset.mem_image.mp huv with ⟨ab, hab, rfl⟩
      rcases Finset.mem_inter.mp hab with ⟨habΩ, hab_prod⟩
      rcases Finset.mem_product.mp hab_prod with ⟨haAi, hbBj⟩
      rw [mem_gcdPairsGe_iff] at habΩ ⊢
      refine ⟨Finset.mem_image_of_mem _ haAi, Finset.mem_image_of_mem _ hbBj, ?_⟩
      rw [gcd_div_prime_pow (hAi_prop ab.1 haAi).1 (hBj_prop ab.2 hbBj).1 hp
        (hAi_prop ab.1 haAi).2 (hBj_prop ab.2 hbBj).2]
      exact div_le_div_of_nonneg_right habΩ.2.2 (pow_nonneg hpR_pos.le _)
    have hinj : Set.InjOn g (Ωij : Set (ℕ × ℕ)) := by
      intro ab₁ h1 ab₂ h2 heq
      have h1_prod := Finset.mem_product.mp (Finset.mem_inter.mp h1).2
      have h2_prod := Finset.mem_product.mp (Finset.mem_inter.mp h2).2
      have hfst : ab₁.1 / p ^ i = ab₂.1 / p ^ i := congrArg Prod.fst heq
      have hsnd : ab₁.2 / p ^ j = ab₂.2 / p ^ j := congrArg Prod.snd heq
      exact Prod.ext
        (div_prime_pow_eq_of_div_eq (hAi_prop ab₁.1 h1_prod.1).1 (hAi_prop ab₂.1 h2_prod.1).1
          hp (hAi_prop ab₁.1 h1_prod.1).2 (hAi_prop ab₂.1 h2_prod.1).2 hfst)
        (div_prime_pow_eq_of_div_eq (hBj_prop ab₁.2 h1_prod.2).1 (hBj_prop ab₂.2 h2_prod.2).1
          hp (hBj_prop ab₁.2 h1_prod.2).2 (hBj_prop ab₂.2 h2_prod.2).2 hsnd)
    calc Ωij.card = (Ωij.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (gcdPairsGe Abar Bbar D').card := Finset.card_le_card hmaps
  have hpair_size : δij * (Abar.card : ℝ) * (Bbar.card : ℝ) ≤
      ((gcdPairsGe Abar Bbar D').card : ℝ) := by
    rcases hΩij with ⟨ab0, hab0⟩
    have hab0_prod := Finset.mem_product.mp (Finset.mem_inter.mp hab0).2
    have hAi_ne : (Ai.card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ab0.1, hab0_prod.1⟩)).ne'
    have hBj_ne : (Bj.card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ab0.2, hab0_prod.2⟩)).ne'
    have heq_lhs : δij * (Abar.card : ℝ) * (Bbar.card : ℝ) =
        (δ * (A.card : ℝ) * (B.card : ℝ) / ((gcdPairsGe A B D).card : ℝ)) * (Ωij.card : ℝ) := by
      dsimp [δij]; rw [hAbar_card, hBbar_card]
      field_simp [hΩ_pos.ne', hA_pos.ne', hB_pos.ne', hAi_ne, hBj_ne]
    have hfrac_le : δ * (A.card : ℝ) * (B.card : ℝ) / ((gcdPairsGe A B D).card : ℝ) ≤ 1 :=
      (div_le_one hΩ_pos).mpr hsize
    rw [heq_lhs]
    exact (mul_le_mul hfrac_le (Nat.cast_le.mpr hΩij_map)
      (Nat.cast_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsupp_lt : (finsetSupportPrimes (Abar ∪ Bbar)).card <
      (finsetSupportPrimes (A ∪ B)).card := by
    have hsub := finsetSupportPrimes_image_div_subset hp (Finset.filter_subset _ A)
      (Finset.filter_subset _ B) hAi_prop hBj_prop
    exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hpP)
  have hmin_bd := hmin hX' hY' hD' hδij0 hδij1 hAbar_bd hBbar_bd hpair_size hsupp_lt
  have hscale : X' * Y' / D' ^ 2 =
      (X * Y / D ^ 2) * (p : ℝ) ^ (-(((i : ℤ) - (j : ℤ)).natAbs : ℝ)) := by
    dsimp [X', Y', D']
    have hexp_nat : 2 * min i j + ((i : ℤ) - (j : ℤ)).natAbs = i + j := by omega
    rw [Real.rpow_neg hpR_pos.le, Real.rpow_natCast]
    have hpow_eq : (p : ℝ) ^ i * (p : ℝ) ^ j =
        (p : ℝ) ^ (2 * min i j) * (p : ℝ) ^ ((i : ℤ) - (j : ℤ)).natAbs := by
      rw [← pow_add, ← pow_add, hexp_nat]
    have h2min : ((p : ℝ) ^ min i j) ^ 2 = (p : ℝ) ^ (2 * min i j) := by
      rw [← pow_mul, mul_comm]
    field_simp [hD.ne', hpR_pos.ne']
    rw [h2min, hpow_eq]
  rwa [hscale] at hmin_bd

/-- Local prime-concentration property of a scale-free `(0, ∞)` minimal counterexample with
constant `M = 256`: at any prime `p` dividing some element of `A ∪ B`, `p > smallPrimeThreshold ε`
and the pairs in `gcdPairsGe A B D` concentrate around some diagonal valuation `(k, k)`. -/
theorem minimal_counterexample_p_pos {ε X Y D δ : ℝ} {A B : Finset ℕ} {p : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hX : 0 < X) (hY : 0 < Y) (hD : 0 < D) (hδ0 : 0 < δ)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hB : ∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y)
    (hsize : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ))
    (hbig : 256 * (1000 : ℝ) ^ (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card *
      δ ^ (-2 - ε) * (X * Y / D ^ 2) < (A.card : ℝ) * (B.card : ℝ))
    (hmin : ∀ {X' Y' D' δ' : ℝ} {A' B' : Finset ℕ},
      0 < X' → 0 < Y' → 0 < D' → 0 < δ' → δ' ≤ 1 →
      (∀ a ∈ A', X' ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X') →
      (∀ b ∈ B', Y' ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y') →
      δ' * (A'.card : ℝ) * (B'.card : ℝ) ≤ ((gcdPairsGe A' B' D').card : ℝ) →
      (finsetSupportPrimes (A' ∪ B')).card < (finsetSupportPrimes (A ∪ B)).card →
      (A'.card : ℝ) * (B'.card : ℝ) ≤
        256 * (1000 : ℝ) ^ (smallPrimes (smallPrimeThreshold ε) (A' ∪ B')).card *
          δ' ^ (-2 - ε) * (X' * Y' / D' ^ 2))
    (hpP : p ∈ finsetSupportPrimes (A ∪ B)) :
    smallPrimeThreshold ε < p ∧ ∃ k : ℕ,
      (k = 0 ∨ ((A.filter (·.factorization p = k)).Nonempty ∧
        (B.filter (·.factorization p = k)).Nonempty)) ∧
      (((gcdPairsGe A B D).filter fun ab ↦
        2 ≤ ((ab.1.factorization p : ℤ) - (k : ℤ)).natAbs +
            ((ab.2.factorization p : ℤ) - (k : ℤ)).natAbs).card : ℝ) ≤
        concConst ε * (p : ℝ) ^ (-1 - ε / 3) * ((gcdPairsGe A B D).card : ℝ) :=
  minimal_counterexample_p_of_const (M := 256) (by norm_num) hε0 hε1 hX hY hD hδ0
    hA hB hsize hbig hmin hpP

/-- Local prime-concentration property of a minimal counterexample with the
`1000 ^ (1 + #smallPrimes)` bound: at any prime `p ∈ finsetSupportPrimes (A ∪ B)` of a scale-free
`(0, ∞)` minimal counterexample, `smallPrimeThreshold ε < p` and `gcdPairsGe A B D` concentrates
near some `(k, k)`. -/
theorem minimal_counterexample_p {ε X Y D δ : ℝ} {A B : Finset ℕ} {p : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hX : 0 < X) (hY : 0 < Y) (hD : 0 < D) (hδ0 : 0 < δ)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hB : ∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y)
    (hsize : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ))
    (hbig : (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
      δ ^ (-2 - ε) * (X * Y / D ^ 2) < (A.card : ℝ) * (B.card : ℝ))
    (hmin : ∀ {X' Y' D' δ' : ℝ} {A' B' : Finset ℕ},
      0 < X' → 0 < Y' → 0 < D' → 0 < δ' → δ' ≤ 1 →
      (∀ a ∈ A', X' ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X') →
      (∀ b ∈ B', Y' ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y') →
      δ' * (A'.card : ℝ) * (B'.card : ℝ) ≤ ((gcdPairsGe A' B' D').card : ℝ) →
      (finsetSupportPrimes (A' ∪ B')).card < (finsetSupportPrimes (A ∪ B)).card →
      (A'.card : ℝ) * (B'.card : ℝ) ≤
        (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A' ∪ B')).card) *
          δ' ^ (-2 - ε) * (X' * Y' / D' ^ 2))
    (hpP : p ∈ finsetSupportPrimes (A ∪ B)) :
    smallPrimeThreshold ε < p ∧ ∃ k : ℕ,
      (k = 0 ∨ ((A.filter (·.factorization p = k)).Nonempty ∧
        (B.filter (·.factorization p = k)).Nonempty)) ∧
      (((gcdPairsGe A B D).filter fun ab ↦
        2 ≤ ((ab.1.factorization p : ℤ) - (k : ℤ)).natAbs +
            ((ab.2.factorization p : ℤ) - (k : ℤ)).natAbs).card : ℝ) ≤
        concConst ε * (p : ℝ) ^ (-1 - ε / 3) * ((gcdPairsGe A B D).card : ℝ) := by
  have hbig' : 1000 * (1000 : ℝ) ^ (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card *
      δ ^ (-2 - ε) * (X * Y / D ^ 2) < (A.card : ℝ) * (B.card : ℝ) := by
    rwa [pow_add, pow_one] at hbig
  have hmin' : ∀ {X' Y' D' δ' : ℝ} {A' B' : Finset ℕ},
      0 < X' → 0 < Y' → 0 < D' → 0 < δ' → δ' ≤ 1 →
      (∀ a ∈ A', X' ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X') →
      (∀ b ∈ B', Y' ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y') →
      δ' * (A'.card : ℝ) * (B'.card : ℝ) ≤ ((gcdPairsGe A' B' D').card : ℝ) →
      (finsetSupportPrimes (A' ∪ B')).card < (finsetSupportPrimes (A ∪ B)).card →
      (A'.card : ℝ) * (B'.card : ℝ) ≤
        1000 * (1000 : ℝ) ^ (smallPrimes (smallPrimeThreshold ε) (A' ∪ B')).card *
          δ' ^ (-2 - ε) * (X' * Y' / D' ^ 2) := by
    intro X' Y' D' δ' A' B' hX' hY' hD' hδ'0 hδ'1 hA' hB' hsize' hsupp'
    have hm := hmin hX' hY' hD' hδ'0 hδ'1 hA' hB' hsize' hsupp'
    rwa [pow_add, pow_one] at hm
  exact minimal_counterexample_p_of_const (M := 1000) (by norm_num) hε0 hε1 hX hY hD hδ0
    hA hB hsize hbig' hmin' hpP

/-- Global structural property of a scale-free `(0, ∞)` minimal counterexample with constant
`M = 256`: there exist `N > 0` and `Ω' ⊆ gcdPairsGe A B D` with `|Ω'| ≥ |gcdPairsGe A B D| / 2`
such that `|v_p(a / N)| + |v_p(b / N)| ≤ 1` for all `(a, b) ∈ Ω'` and all primes `p`. -/
theorem minimal_counterexample_pos {ε X Y D δ : ℝ} {A B : Finset ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hX : 0 < X) (hY : 0 < Y) (hD : 0 < D) (hδ0 : 0 < δ)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hB : ∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y)
    (hsize : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ))
    (hbig : 256 * (1000 : ℝ) ^ (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card *
      δ ^ (-2 - ε) * (X * Y / D ^ 2) < (A.card : ℝ) * (B.card : ℝ))
    (hmin : ∀ {X' Y' D' δ' : ℝ} {A' B' : Finset ℕ},
      0 < X' → 0 < Y' → 0 < D' → 0 < δ' → δ' ≤ 1 →
      (∀ a ∈ A', X' ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X') →
      (∀ b ∈ B', Y' ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y') →
      δ' * (A'.card : ℝ) * (B'.card : ℝ) ≤ ((gcdPairsGe A' B' D').card : ℝ) →
      (finsetSupportPrimes (A' ∪ B')).card < (finsetSupportPrimes (A ∪ B)).card →
      (A'.card : ℝ) * (B'.card : ℝ) ≤
        256 * (1000 : ℝ) ^ (smallPrimes (smallPrimeThreshold ε) (A' ∪ B')).card *
          δ' ^ (-2 - ε) * (X' * Y' / D' ^ 2)) :
    ∃ N : ℕ, 0 < N ∧ ∃ Ω' ⊆ gcdPairsGe A B D,
      ((gcdPairsGe A B D).card : ℝ) / 2 ≤ (Ω'.card : ℝ) ∧
        ∀ ab ∈ Ω', ∀ p, p.Prime →
          |padicValRat p ((ab.1 : ℚ) / (N : ℚ))| +
            |padicValRat p ((ab.2 : ℚ) / (N : ℚ))| ≤ 1 := by
  rcases global_conc_of_local hε0 (ne_zero_of_pos_le hX hA) (ne_zero_of_pos_le hY hB)
      (gcdPairsGe_subset_product A B D)
      (fun p hpP ↦ minimal_counterexample_p_pos hε0 hε1 hX hY hD hδ0 hA hB hsize hbig hmin hpP)
    with ⟨N, hN_pos, _, Ω', hΩ'_sub, hΩ'_card, hval⟩
  exact ⟨N, hN_pos, Ω', hΩ'_sub, hΩ'_card, hval⟩

/-- Global structural property of a minimal counterexample with the `1000 ^ (1 + #smallPrimes)`
bound: there exist `N > 0` and `Ω' ⊆ gcdPairsGe A B D` with `|Ω'| ≥ |gcdPairsGe A B D| / 2`
such that `|v_p(a / N)| + |v_p(b / N)| ≤ 1` for all `(a, b) ∈ Ω'` and all primes `p`. -/
theorem minimal_counterexample {ε X Y D δ : ℝ} {A B : Finset ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hX : 0 < X) (hY : 0 < Y) (hD : 0 < D) (hδ0 : 0 < δ)
    (hA : ∀ a ∈ A, X ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X)
    (hB : ∀ b ∈ B, Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y)
    (hsize : δ * (A.card : ℝ) * (B.card : ℝ) ≤ ((gcdPairsGe A B D).card : ℝ))
    (hbig : (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A ∪ B)).card) *
      δ ^ (-2 - ε) * (X * Y / D ^ 2) < (A.card : ℝ) * (B.card : ℝ))
    (hmin : ∀ {X' Y' D' δ' : ℝ} {A' B' : Finset ℕ},
      0 < X' → 0 < Y' → 0 < D' → 0 < δ' → δ' ≤ 1 →
      (∀ a ∈ A', X' ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * X') →
      (∀ b ∈ B', Y' ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * Y') →
      δ' * (A'.card : ℝ) * (B'.card : ℝ) ≤ ((gcdPairsGe A' B' D').card : ℝ) →
      (finsetSupportPrimes (A' ∪ B')).card < (finsetSupportPrimes (A ∪ B)).card →
      (A'.card : ℝ) * (B'.card : ℝ) ≤
        (1000 : ℝ) ^ (1 + (smallPrimes (smallPrimeThreshold ε) (A' ∪ B')).card) *
          δ' ^ (-2 - ε) * (X' * Y' / D' ^ 2)) :
    ∃ N : ℕ, 0 < N ∧ ∃ Ω' ⊆ gcdPairsGe A B D,
      ((gcdPairsGe A B D).card : ℝ) / 2 ≤ (Ω'.card : ℝ) ∧
        ∀ ab ∈ Ω', ∀ p, p.Prime →
          |padicValRat p ((ab.1 : ℚ) / (N : ℚ))| +
            |padicValRat p ((ab.2 : ℚ) / (N : ℚ))| ≤ 1 := by
  rcases global_conc_of_local hε0 (ne_zero_of_pos_le hX hA) (ne_zero_of_pos_le hY hB)
      (gcdPairsGe_subset_product A B D)
      (fun p hpP ↦ minimal_counterexample_p hε0 hε1 hX hY hD hδ0 hA hB hsize hbig hmin hpP)
    with ⟨N, hN_pos, _, Ω', hΩ'_sub, hΩ'_card, hval⟩
  exact ⟨N, hN_pos, Ω', hΩ'_sub, hΩ'_card, hval⟩

end MinimalCounterexample

end Papers.arxiv_2012_02078
