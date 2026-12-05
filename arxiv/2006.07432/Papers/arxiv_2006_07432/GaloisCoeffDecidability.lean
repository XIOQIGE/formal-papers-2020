module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Richard Lipton, Joël
   Ouaknine, James Worrell, "On the Skolem Problem and Prime Powers", arXiv:2006.07432 (v1),
   https://arxiv.org/abs/2006.07432, DOI: https://doi.org/10.1145/3373207.3404036. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Papers.arxiv_2006_07432.Defs

import PaperLib.NumberTheory.RamificationInertia.PrimeSplitting
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.RamificationInertia.Inertia

/-!
# Decidability for Exponential Polynomials with Coefficients in $\mathfrak{O}[x]$

Faithful formalization of the Galois number-field prime-power and sum-of-prime-powers decidability
results for Kenison, Lipton, Ouaknine, and Worrell, *On the Skolem Problem and Prime Powers*
(`arXiv:2006.07432v1`), proved under standard Lean axioms.

## Main declarations

- **Unramified Fermat congruences**: `inertiaDeg_pos`, `flt_general_unramified`
  (Lemma 4.3), `flt_general_unramified_pow`, and `modp3_congruence` (Lemma 4.4).
- **Prime-power decidability**: `unramifiedResult_prime_le_absNorm`,
  `unramifiedResult_exists_zero_iff_bounded`, `decideUnramifiedResult`,
  `decideUnramifiedResult_eq_true_iff` (Theorem 4.2); `ramified_prime_le_natAbs_discr`,
  `finite_rSetGalois`, `generalResult_exists_zero_iff_bounded`, `decideGeneralResult`,
  `decideGeneralResult_eq_true_iff` (Theorem 4.1); `introthm3_exists_zero_iff_bounded`,
  `decideIntroThm3`, `decideIntroThm3_eq_true_iff` (Theorem 1.3).
- **Sums of prime powers**: `sump_general_congruence`, `sump_congruence`, `sump_congruence_simple`
  (Lemma 4.7); `sumPrimePow_eq_canonical`, `finite_rSetSumGalois`, `finite_rSetSumPosGalois`;
  `sumtheoremQ_prime_le_absNorm`, `sumtheoremQ_exists_zero_iff_bounded`, `decideSumTheoremQ`,
  `decideSumTheoremQ_eq_true_iff` (Theorem 4.6); `sumtheorem_exists_zero_iff_bounded`,
  `decideSumTheorem`, `decideSumTheorem_eq_true_iff` (Theorem 4.5), and
  `sumtheorem_simple_exists_zero_iff_bounded`.

## Source correspondence

- `Skolem-arXiv2020.tex` (`arXiv:2006.07432v1`):
  Section 1 (Theorem 1.3) and Section 4 (Theorem 4.1, Theorem 4.2, Lemma 4.3, Lemma 4.4,
  Theorem 4.5, Theorem 4.6, Lemma 4.7).

## Formalization notes

In `arXiv:2006.07432v1`:
1. In Lemma 4.4, $v_\ell \equiv u_{\ell p^{k f(p)}} \pmod{p\mathfrak{O}}$ requires
   $1 \le k$ so that $p \mid \ell p^{k f(p)}$; `modp3_congruence` includes `1 ≤ k`, while $k = 0$
   terms ($\ell \le c$) are checked directly in the finite-search equivalences.
2. In Lemma 4.7, Theorem 4.6, and Theorem 4.5, summands
   with $k_j = 0$ shift $S_p \bmod p$ by $L_0 = \sum_{k_j = 0} l_j$. We prove
   `sump_general_congruence` with $L_0$, derive `sump_congruence` under `∀ j, l j ≠ 0 → 1 ≤ k j`
   and finite searches on `qSetSumPosGalois` and `nSetSumPosGalois`, and prove
   `sump_congruence_simple` and `sumtheorem_simple_exists_zero_iff_bounded` on `nSetSumGalois`.
-/

public section

namespace Papers.arxiv_2006_07432

open Polynomial NumberField
open scoped NumberField

/-! ### Unramified Prime Splitting and Generalized Fermat's Little Theorem -/

private lemma span_int_isPrime {p : ℕ} (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)

/-- For a Galois number field `K/ℚ` and prime `p`, `inertiaDeg K p` is strictly positive. -/
theorem inertiaDeg_pos (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) : 0 < inertiaDeg K p := by
  rw [inertiaDeg_def]
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime := span_int_isPrime hp
  let hact : MulSemiringAction Gal(K/ℚ) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  have hgal : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  exact Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))

private lemma prime_over_nat_ne_bot {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (𝔓 : Ideal (𝓞 K)) [𝔓.LiesOver (Ideal.span {(p : ℤ)})] : 𝔓 ≠ ⊥ := by
  intro hbot
  have hover : Ideal.span {(p : ℤ)} = 𝔓.comap (algebraMap ℤ (𝓞 K)) := Ideal.LiesOver.over
  have hp_mem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self (p : ℤ)
  rw [hover, Ideal.mem_comap, hbot, Ideal.mem_bot, map_natCast, Nat.cast_eq_zero] at hp_mem
  exact hp.ne_zero hp_mem

private lemma absNorm_eq_pow_inertiaDeg_of_liesOver {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] {p : ℕ} (hp : p.Prime) (𝔓 : Ideal (𝓞 K)) [𝔓.IsPrime]
    [𝔓.LiesOver (Ideal.span {(p : ℤ)})] : 𝔓.absNorm = p ^ inertiaDeg K p := by
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime := span_int_isPrime hp
  rw [← Ideal.natAbs_pow_inertiaDeg (p : ℤ) 𝔓, Int.natAbs_natCast,
    ← Ideal.inertiaDegIn_eq_inertiaDeg_of_isGalois ℤ ℚ K (𝓞 K) (Ideal.span {(p : ℤ)}) 𝔓,
    ← inertiaDeg_def]

section GaloisCongruences

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

/-- **Generalized Fermat's Little Theorem for unramified primes** (Lemma 4.3): if `K/ℚ` is
Galois and `p` is unramified in `K`, then `φ ^ (p ^ inertiaDeg K p) - φ ∈ Ideal.span {(p : 𝓞 K)}`.
-/
theorem flt_general_unramified (φ : 𝓞 K) {p : ℕ} (hp : p.Prime)
    (hunram : p ∉ NumberField.ramifiedPrimes K) :
    φ ^ (p ^ inertiaDeg K p) - φ ∈ Ideal.span {(p : 𝓞 K)} := by
  classical
  let 𝔭 : Ideal ℤ := Ideal.span {(p : ℤ)}
  have h𝔭_prime : 𝔭.IsPrime := span_int_isPrime hp
  have hunr : Algebra.IsUnramifiedIn (𝓞 K) 𝔭 := by
    rw [NumberField.mem_ramifiedPrimes_iff] at hunram; push Not at hunram; exact hunram hp
  let hfin : Fintype (𝔭.primesOver (𝓞 K)) :=
    (Ideal.primesOver_finite_of_isIntegralClosure ℤ ℚ K (𝓞 K) 𝔭).fintype
  have hmap : 𝔭.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by simp [𝔭, Ideal.map_span]
  have hfact : Ideal.span {(p : 𝓞 K)} = ∏ 𝔓 ∈ (𝔭.primesOver (𝓞 K)).toFinset, 𝔓 := by
    rw [← hmap, Ideal.map_algebraMap_eq_finsetProd_pow_of_isIntegralClosure ℤ ℚ K (𝓞 K) 𝔭]
    refine Finset.prod_congr rfl fun 𝔓 h𝔓 ↦ ?_
    have hmem : 𝔓 ∈ 𝔭.primesOver (𝓞 K) := Set.mem_toFinset.mp h𝔓
    have h𝔓_prime : 𝔓.IsPrime := hmem.1
    rw [hunr.ramificationIdx_eq_one hmem.2, pow_one]
  have hcop : ((𝔭.primesOver (𝓞 K)).toFinset : Set (Ideal (𝓞 K))).Pairwise IsCoprime := by
    intro 𝔓 h𝔓 𝔔 h𝔔 hne
    rw [Finset.mem_coe, Set.mem_toFinset] at h𝔓 h𝔔
    have h𝔓_over : 𝔓.LiesOver 𝔭 := h𝔓.2; have h𝔔_over : 𝔔.LiesOver 𝔭 := h𝔔.2
    have h𝔓_max : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal h𝔓.1 (prime_over_nat_ne_bot hp 𝔓)
    have h𝔔_max : 𝔔.IsMaximal := Ideal.IsPrime.isMaximal h𝔔.1 (prime_over_nat_ne_bot hp 𝔔)
    exact Ideal.isCoprime_of_isMaximal hne
  rw [hfact, Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop, Ideal.mem_iInf]
  intro 𝔓; rw [Ideal.mem_iInf]; intro h𝔓
  have hmem : 𝔓 ∈ 𝔭.primesOver (𝓞 K) := Set.mem_toFinset.mp h𝔓
  have h𝔓_prime : 𝔓.IsPrime := hmem.1; have h𝔓_over : 𝔓.LiesOver 𝔭 := hmem.2
  rw [← absNorm_eq_pow_inertiaDeg_of_liesOver hp 𝔓]
  exact pow_absNorm_sub_mem 𝔓 (prime_over_nat_ne_bot hp 𝔓) φ

/-- Iterated unramified Fermat congruence for arbitrary `k : ℕ`. -/
theorem flt_general_unramified_pow (φ : 𝓞 K) {p : ℕ} (hp : p.Prime)
    (hunram : p ∉ NumberField.ramifiedPrimes K) (k : ℕ) :
    φ ^ (p ^ (k * inertiaDeg K p)) - φ ∈ Ideal.span {(p : 𝓞 K)} := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hexp : φ ^ (p ^ ((k + 1) * inertiaDeg K p)) =
        (φ ^ (p ^ (k * inertiaDeg K p))) ^ (p ^ inertiaDeg K p) := by
      rw [Nat.succ_mul, pow_add, pow_mul]
    have hsplit : φ ^ (p ^ ((k + 1) * inertiaDeg K p)) - φ =
        ((φ ^ (p ^ (k * inertiaDeg K p))) ^ (p ^ inertiaDeg K p) -
            φ ^ (p ^ (k * inertiaDeg K p))) +
          (φ ^ (p ^ (k * inertiaDeg K p)) - φ) := by rw [hexp]; ring
    exact hsplit ▸ Ideal.add_mem _ (flt_general_unramified _ hp hunram) ih

end GaloisCongruences

/-! ### Prime-Power Congruences and Effective Bounds over $\mathfrak{O}[x]$ -/

private lemma eval_sub_mem_of_sub_mem {R : Type*} [CommRing R] {I : Ideal R} {a b : R}
    (hab : a - b ∈ I) (P : R[X]) : P.eval a - P.eval b ∈ I := by
  rcases Polynomial.sub_dvd_eval_sub a b P with ⟨q, hq⟩
  exact hq ▸ Ideal.mul_mem_right q I hab

private lemma span_dvd_of_mem {R : Type*} [CommRing R] {a b : R} (hb : b ∈ Ideal.span {a}) :
    Ideal.span {a} ∣ Ideal.span {b} := by
  rcases Ideal.mem_span_singleton.mp hb with ⟨q, rfl⟩
  exact ⟨Ideal.span {q}, (Ideal.span_singleton_mul_span_singleton a q).symm⟩

private lemma exists_unramified_prime (K : Type*) [Field K] [NumberField K] :
    ∃ p : ℕ, p.Prime ∧ p ∉ NumberField.ramifiedPrimes K := by
  let N := (NumberField.discr K).natAbs
  have hN_pos : 0 < N := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  let p := (N + 1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  refine ⟨p, hp, fun hram ↦ ?_⟩
  have hdvdN : p ∣ N :=
    Int.ofNat_dvd_left.mp ((NumberField.mem_ramifiedPrimes_iff_dvd_discr hp).mp hram)
  exact hp.not_dvd_one ((Nat.dvd_add_right hdvdN).mp (Nat.minFac_dvd (N + 1)))

section PrimePowerGalois

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

/-- **Unramified prime-power congruence** (Lemma 4.4, with `1 ≤ k`): for `p` unramified in `K`
and `1 ≤ k`, `simpleExpPoly A lam l - expPoly A lam (l * p ^ (k * inertiaDeg K p))` lies in
`Ideal.span {(p : 𝓞 K)}`. -/
theorem modp3_congruence {m : ℕ} (A : Fin m → (𝓞 K)[X]) (lam : Fin m → 𝓞 K)
    {p : ℕ} (hp : p.Prime) (hunram : p ∉ NumberField.ramifiedPrimes K)
    {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    simpleExpPoly A lam l - expPoly A lam (l * p ^ (k * inertiaDeg K p)) ∈
      Ideal.span {(p : 𝓞 K)} := by
  set n := l * p ^ (k * inertiaDeg K p)
  have hcong1 : simpleExpPoly A lam l - simpleExpPoly A lam n ∈ Ideal.span {(p : 𝓞 K)} := by
    rw [simpleExpPoly_def, simpleExpPoly_def, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hpow : (lam i) ^ n = ((lam i) ^ l) ^ (p ^ (k * inertiaDeg K p)) := by simp [n, pow_mul]
    have heq : (A i).eval 0 * (lam i) ^ l - (A i).eval 0 * (lam i) ^ n =
        -((A i).eval 0 * (((lam i) ^ l) ^ (p ^ (k * inertiaDeg K p)) - (lam i) ^ l)) := by
      rw [hpow]; ring
    exact heq ▸ Submodule.neg_mem _ (Ideal.mul_mem_left _ _
      (flt_general_unramified_pow ((lam i) ^ l) hp hunram k))
  have hcong2 : simpleExpPoly A lam n - expPoly A lam n ∈ Ideal.span {(p : 𝓞 K)} := by
    have hkpos : k * inertiaDeg K p ≠ 0 :=
      Nat.mul_ne_zero (by omega) (Nat.ne_of_gt (inertiaDeg_pos K hp))
    rcases dvd_mul_of_dvd_right (dvd_pow_self p hkpos) l with ⟨q, hq⟩
    have hn_mem : (n : 𝓞 K) - 0 ∈ Ideal.span {(p : 𝓞 K)} := by
      rw [sub_zero, Ideal.mem_span_singleton]; exact ⟨q, by exact_mod_cast hq⟩
    rw [simpleExpPoly_def, expPoly_def, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have heq : (A i).eval 0 * (lam i) ^ n - (A i).eval (n : 𝓞 K) * (lam i) ^ n =
        -(((A i).eval (n : 𝓞 K) - (A i).eval 0) * (lam i) ^ n) := by ring
    exact heq ▸ Submodule.neg_mem _
      (Ideal.mul_mem_right _ _ (eval_sub_mem_of_sub_mem hn_mem (A i)))
  have htotal : simpleExpPoly A lam l - expPoly A lam n =
      (simpleExpPoly A lam l - simpleExpPoly A lam n) +
        (simpleExpPoly A lam n - expPoly A lam n) := by ring
  exact htotal ▸ Ideal.add_mem _ hcong1 hcong2

/-- **Effective prime bound for unramified prime-power zeros** (Theorem 4.2). -/
theorem unramifiedResult_prime_le_absNorm {m : ℕ} {A : Fin m → (𝓞 K)[X]} {lam : Fin m → 𝓞 K}
    {c l p k : ℕ} (hl : l ∈ lSet c (simpleExpPoly A lam)) (hp : p.Prime)
    (hunram : p ∉ NumberField.ramifiedPrimes K) (hk : 1 ≤ k)
    (hzero : expPoly A lam (l * p ^ (k * inertiaDeg K p)) = 0) :
    p ∣ (Ideal.span {simpleExpPoly A lam l}).absNorm ∧
      p ≤ (Ideal.span {simpleExpPoly A lam l}).absNorm := by
  have hcong := modp3_congruence A lam hp hunram hk l
  rw [hzero, sub_zero] at hcong
  have hdvd := span_dvd_of_mem hcong
  exact ⟨dvd_absNorm_of_span_dvd hdvd, le_absNorm_of_span_dvd (mem_lSet_iff.mp hl).2 hdvd⟩

/-- **Bounded finite-search equivalence for unramified prime-power zeros** (Theorem 4.2). -/
theorem unramifiedResult_exists_zero_iff_bounded {m : ℕ} (A : Fin m → (𝓞 K)[X])
    (lam : Fin m → 𝓞 K) (c : ℕ) :
    (∃ n ∈ qSetGalois K c (simpleExpPoly A lam), expPoly A lam n = 0) ↔
      (∃ l ≤ c, simpleExpPoly A lam l ≠ 0 ∧ expPoly A lam l = 0) ∨
      (∃ l ≤ c, simpleExpPoly A lam l ≠ 0 ∧
        ∃ p ≤ (Ideal.span {simpleExpPoly A lam l}).absNorm,
          p.Prime ∧ p ∉ NumberField.ramifiedPrimes K ∧
          ∃ k, 1 ≤ k ∧ k ≤ c ∧ expPoly A lam (l * p ^ (k * inertiaDeg K p)) = 0) := by
  constructor
  · rintro ⟨n, hn, hzero⟩
    rcases mem_qSetGalois_iff.mp hn with ⟨l, hl, p, k, hp, hunram, hk_le, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [zero_mul, pow_zero, mul_one] at hzero
      exact Or.inl ⟨l, (mem_lSet_iff.mp hl).1, (mem_lSet_iff.mp hl).2, hzero⟩
    · have hb := unramifiedResult_prime_le_absNorm hl hp hunram hk_pos hzero
      exact Or.inr ⟨l, (mem_lSet_iff.mp hl).1, (mem_lSet_iff.mp hl).2,
        p, hb.2, hp, hunram, k, hk_pos, hk_le, hzero⟩
  · rintro (⟨l, hl_le, hvl, hul⟩ | ⟨l, hl_le, hvl, p, _, hp, hunram, k, _, hk_le, hzero⟩)
    · rcases exists_unramified_prime K with ⟨p, hp, hunram⟩
      exact ⟨l, mem_qSetGalois_iff.mpr
        ⟨l, mem_lSet_iff.mpr ⟨hl_le, hvl⟩, p, 0, hp, hunram, Nat.zero_le c, by simp⟩, hul⟩
    · exact ⟨l * p ^ (k * inertiaDeg K p), mem_qSetGalois_iff.mpr
        ⟨l, mem_lSet_iff.mpr ⟨hl_le, hvl⟩, p, k, hp, hunram, hk_le, rfl⟩, hzero⟩

end PrimePowerGalois

/-- Computable finite-search decision procedure for `qSetGalois` (Theorem 4.2). -/
def decideUnramifiedResult (c : ℕ) (isVZero : ℕ → Bool) (isRam : ℕ → Bool)
    (fDeg : ℕ → ℕ) (bound : ℕ → ℕ) (isUZero : ℕ → Bool) : Bool :=
  (List.range (c + 1)).any fun l ↦
    !isVZero l &&
      (isUZero l ||
        (List.range (bound l + 1)).any fun p ↦
          decide p.Prime && !isRam p &&
            (List.range (c + 1)).any fun k ↦
              decide (1 ≤ k) && isUZero (l * p ^ (k * fDeg p)))

/-- Correctness of `decideUnramifiedResult` (Theorem 4.2). -/
theorem decideUnramifiedResult_eq_true_iff {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    [DecidableEq (𝓞 K)] {m : ℕ} (A : Fin m → (𝓞 K)[X]) (lam : Fin m → 𝓞 K) (c : ℕ) :
    decideUnramifiedResult c (fun l ↦ decide (simpleExpPoly A lam l = 0))
        (fun p ↦ decide (p.Prime ∧ (p : ℤ) ∣ NumberField.discr K)) (inertiaDeg K)
        (fun l ↦ (Ideal.span {simpleExpPoly A lam l}).absNorm)
        (fun n ↦ decide (expPoly A lam n = 0)) = true ↔
      ∃ n ∈ qSetGalois K c (simpleExpPoly A lam), expPoly A lam n = 0 := by
  rw [unramifiedResult_exists_zero_iff_bounded]
  simp only [decideUnramifiedResult, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.lt_succ_iff]
  constructor
  · rintro ⟨l, hl, hvl, hul | ⟨p, hp_le, ⟨hp_prime, hndvd⟩, k, hkc, hk1, hzero⟩⟩
    · exact Or.inl ⟨l, hl, hvl, hul⟩
    · have hunram : p ∉ NumberField.ramifiedPrimes K := fun hr ↦
        hndvd ⟨hp_prime, (NumberField.mem_ramifiedPrimes_iff_dvd_discr hp_prime).mp hr⟩
      exact Or.inr ⟨l, hl, hvl, p, hp_le, hp_prime, hunram, k, hk1, hkc, hzero⟩
  · rintro (⟨l, hl, hvl, hul⟩ | ⟨l, hl, hvl, p, hp_le, hp_prime, hunram, k, hk1, hkc, hzero⟩)
    · exact ⟨l, hl, hvl, Or.inl hul⟩
    · have hndvd : ¬(p.Prime ∧ (p : ℤ) ∣ NumberField.discr K) := fun ⟨_, hd⟩ ↦
        hunram ((NumberField.mem_ramifiedPrimes_iff_dvd_discr hp_prime).mpr hd)
      exact ⟨l, hl, hvl, Or.inr ⟨p, hp_le, ⟨hp_prime, hndvd⟩, k, hkc, hk1, hzero⟩⟩

/-! ### Ramified Primes, Theorem 4.1, and Theorem 1.3 -/

/-- Every rational prime `p` ramified in `K` divides and is bounded by `(discr K).natAbs`. -/
theorem ramified_prime_le_natAbs_discr {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p ∈ NumberField.ramifiedPrimes K) :
    p ∣ (NumberField.discr K).natAbs ∧ p ≤ (NumberField.discr K).natAbs := by
  have hprime : p.Prime := NumberField.prime_of_mem_ramifiedPrimes hp
  have hdvd : p ∣ (NumberField.discr K).natAbs :=
    Int.ofNat_dvd_left.mp ((NumberField.mem_ramifiedPrimes_iff_dvd_discr hprime).mp hp)
  exact ⟨hdvd, Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) hdvd⟩

/-- For any number field `K`, bound `c`, and sequence `v`, `rSetGalois K c v` is finite. -/
theorem finite_rSetGalois (K : Type*) [Field K] [NumberField K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) : (rSetGalois K c v).Finite := by
  have hdom : (Set.Iic c ×ˢ (NumberField.ramifiedPrimes K ×ˢ Set.Iic c)).Finite :=
    (Set.finite_Iic c).prod ((NumberField.finite_ramifiedPrimes (K := K)).prod (Set.finite_Iic c))
  refine (hdom.image (fun x : ℕ × ℕ × ℕ ↦ x.1 * x.2.1 ^ (x.2.2 * inertiaDeg K x.2.1))).subset ?_
  rintro n hn
  rcases mem_rSetGalois_iff.mp hn with ⟨l, hl, p, k, hram, hk, rfl⟩
  exact ⟨⟨l, p, k⟩, ⟨(mem_lSet_iff.mp hl).1, hram, hk⟩, rfl⟩

section GeneralAndIntro

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

private lemma generalResult_prime_le_max {m : ℕ} {A : Fin m → (𝓞 K)[X]} {lam : Fin m → 𝓞 K}
    {c l p k : ℕ} (hl : l ∈ lSet c (simpleExpPoly A lam)) (hp : p.Prime) (hk : 1 ≤ k)
    (hzero : expPoly A lam (l * p ^ (k * inertiaDeg K p)) = 0) :
    p ≤ max (NumberField.discr K).natAbs (Ideal.span {simpleExpPoly A lam l}).absNorm := by
  by_cases hram : p ∈ NumberField.ramifiedPrimes K
  · exact le_trans (ramified_prime_le_natAbs_discr hram).2 (le_max_left _ _)
  · exact le_trans (unramifiedResult_prime_le_absNorm hl hp hram hk hzero).2 (le_max_right _ _)

/-- **Bounded finite-search equivalence for Galois prime-power zeros** (Theorem 4.1). -/
theorem generalResult_exists_zero_iff_bounded {m : ℕ} (A : Fin m → (𝓞 K)[X])
    (lam : Fin m → 𝓞 K) (c : ℕ) :
    (∃ n ∈ nSetGalois K c (simpleExpPoly A lam), expPoly A lam n = 0) ↔
      (∃ l ≤ c, simpleExpPoly A lam l ≠ 0 ∧ expPoly A lam l = 0) ∨
      (∃ l ≤ c, simpleExpPoly A lam l ≠ 0 ∧
        ∃ p ≤ max (NumberField.discr K).natAbs (Ideal.span {simpleExpPoly A lam l}).absNorm,
          p.Prime ∧
          ∃ k, 1 ≤ k ∧ k ≤ c ∧ expPoly A lam (l * p ^ (k * inertiaDeg K p)) = 0) := by
  constructor
  · rintro ⟨n, hn, hzero⟩
    rcases mem_nSetGalois_iff.mp hn with ⟨l, hl, p, k, hp, hk_le, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [zero_mul, pow_zero, mul_one] at hzero
      exact Or.inl ⟨l, (mem_lSet_iff.mp hl).1, (mem_lSet_iff.mp hl).2, hzero⟩
    · exact Or.inr ⟨l, (mem_lSet_iff.mp hl).1, (mem_lSet_iff.mp hl).2,
        p, generalResult_prime_le_max hl hp hk_pos hzero, hp, k, hk_pos, hk_le, hzero⟩
  · rintro (⟨l, hl_le, hvl, hul⟩ | ⟨l, hl_le, hvl, p, _, hp, k, _, hk_le, hzero⟩)
    · exact ⟨l, mem_nSetGalois_iff.mpr
        ⟨l, mem_lSet_iff.mpr ⟨hl_le, hvl⟩, 2, 0, Nat.prime_two, Nat.zero_le c, by simp⟩, hul⟩
    · exact ⟨l * p ^ (k * inertiaDeg K p), mem_nSetGalois_iff.mpr
        ⟨l, mem_lSet_iff.mpr ⟨hl_le, hvl⟩, p, k, hp, hk_le, rfl⟩, hzero⟩

/-- **Bounded finite-search equivalence for pure inertial-degree prime powers** (Theorem 1.3):
holds for all `c : ℕ` (including `c = 0`) when `simpleExpPoly A lam 1 ≠ 0`. -/
theorem introthm3_exists_zero_iff_bounded {m : ℕ} (A : Fin m → (𝓞 K)[X]) (lam : Fin m → 𝓞 K)
    (c : ℕ) (hv1 : simpleExpPoly A lam 1 ≠ 0) :
    (∃ n ∈ primePowGaloisSet K c, expPoly A lam n = 0) ↔
      expPoly A lam 1 = 0 ∨
      ∃ p ≤ max (NumberField.discr K).natAbs (Ideal.span {simpleExpPoly A lam 1}).absNorm,
        p.Prime ∧ ∃ k, 1 ≤ k ∧ k ≤ c ∧ expPoly A lam (p ^ (k * inertiaDeg K p)) = 0 := by
  constructor
  · rintro ⟨n, hn, hzero⟩
    rcases mem_primePowGaloisSet_iff.mp hn with ⟨p, k, hp, hk_le, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [zero_mul, pow_zero] at hzero; exact Or.inl hzero
    · have hl1 : 1 ∈ lSet c (simpleExpPoly A lam) := mem_lSet_iff.mpr ⟨le_trans hk_pos hk_le, hv1⟩
      have hzero1 : expPoly A lam (1 * p ^ (k * inertiaDeg K p)) = 0 := by simpa using hzero
      exact Or.inr ⟨p, generalResult_prime_le_max hl1 hp hk_pos hzero1, hp, k, hk_pos, hk_le, hzero⟩
  · rintro (hu1 | ⟨p, _, hp, k, _, hk_le, hzero⟩)
    · exact ⟨1, mem_primePowGaloisSet_iff.mpr ⟨2, 0, Nat.prime_two, Nat.zero_le c, by simp⟩, hu1⟩
    · exact ⟨p ^ (k * inertiaDeg K p), mem_primePowGaloisSet_iff.mpr ⟨p, k, hp, hk_le, rfl⟩, hzero⟩

end GeneralAndIntro

/-- Computable finite-search decision procedure for `nSetGalois` (Theorem 4.1). -/
def decideGeneralResult (c : ℕ) (discrBound : ℕ) (isVZero : ℕ → Bool)
    (fDeg : ℕ → ℕ) (normBound : ℕ → ℕ) (isUZero : ℕ → Bool) : Bool :=
  (List.range (c + 1)).any fun l ↦
    !isVZero l &&
      (isUZero l ||
        (List.range (max discrBound (normBound l) + 1)).any fun p ↦
          decide p.Prime &&
            (List.range (c + 1)).any fun k ↦
              decide (1 ≤ k) && isUZero (l * p ^ (k * fDeg p)))

/-- Correctness of `decideGeneralResult` (Theorem 4.1). -/
theorem decideGeneralResult_eq_true_iff {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    [DecidableEq (𝓞 K)] {m : ℕ} (A : Fin m → (𝓞 K)[X]) (lam : Fin m → 𝓞 K) (c : ℕ) :
    decideGeneralResult c (NumberField.discr K).natAbs (fun l ↦ decide (simpleExpPoly A lam l = 0))
        (inertiaDeg K) (fun l ↦ (Ideal.span {simpleExpPoly A lam l}).absNorm)
        (fun n ↦ decide (expPoly A lam n = 0)) = true ↔
      ∃ n ∈ nSetGalois K c (simpleExpPoly A lam), expPoly A lam n = 0 := by
  rw [generalResult_exists_zero_iff_bounded]
  simp only [decideGeneralResult, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.lt_succ_iff]
  constructor
  · rintro ⟨l, hl, hvl, hul | ⟨p, hp_le, hp_prime, k, hkc, hk1, hzero⟩⟩
    · exact Or.inl ⟨l, hl, hvl, hul⟩
    · exact Or.inr ⟨l, hl, hvl, p, hp_le, hp_prime, k, hk1, hkc, hzero⟩
  · rintro (⟨l, hl, hvl, hul⟩ | ⟨l, hl, hvl, p, hp_le, hp_prime, k, hk1, hkc, hzero⟩)
    · exact ⟨l, hl, hvl, Or.inl hul⟩
    · exact ⟨l, hl, hvl, Or.inr ⟨p, hp_le, hp_prime, k, hkc, hk1, hzero⟩⟩

/-- Computable finite-search decision procedure for `primePowGaloisSet` (Theorem 1.3). -/
def decideIntroThm3 (c : ℕ) (discrBound : ℕ) (normBoundOne : ℕ)
    (fDeg : ℕ → ℕ) (isUZero : ℕ → Bool) : Bool :=
  isUZero 1 ||
    (List.range (max discrBound normBoundOne + 1)).any fun p ↦
      decide p.Prime &&
        (List.range (c + 1)).any fun k ↦
          decide (1 ≤ k) && isUZero (p ^ (k * fDeg p))

/-- Correctness of `decideIntroThm3` (Theorem 1.3). -/
theorem decideIntroThm3_eq_true_iff {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    [DecidableEq (𝓞 K)] {m : ℕ} (A : Fin m → (𝓞 K)[X]) (lam : Fin m → 𝓞 K) (c : ℕ)
    (hv1 : simpleExpPoly A lam 1 ≠ 0) :
    decideIntroThm3 c (NumberField.discr K).natAbs (Ideal.span {simpleExpPoly A lam 1}).absNorm
        (inertiaDeg K) (fun n ↦ decide (expPoly A lam n = 0)) = true ↔
      ∃ n ∈ primePowGaloisSet K c, expPoly A lam n = 0 := by
  rw [introthm3_exists_zero_iff_bounded A lam c hv1]
  simp only [decideIntroThm3, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Nat.lt_succ_iff]
  constructor
  · rintro (hu1 | ⟨p, hp, hpr, k, hkc, hk1, hz⟩)
    · exact Or.inl hu1
    · exact Or.inr ⟨p, hp, hpr, k, hk1, hkc, hz⟩
  · rintro (hu1 | ⟨p, hp, hpr, k, hk1, hkc, hz⟩)
    · exact Or.inl hu1
    · exact Or.inr ⟨p, hp, hpr, k, hkc, hk1, hz⟩

/-! ### Sums of Inertial-Degree Prime Powers (Lemma 4.7, Theorem 4.6, Theorem 4.5) -/

private lemma sum_fiber_eq {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
    (l : Fin t → ℕ) (f : Fin t → α) (w : α → ℕ) :
    ∑ r : α, (∑ j : Fin t, if f j = r then l j else 0) * w r = ∑ j : Fin t, l j * w (f j) := by
  simp only [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma sum_weighted_canonical {c t : ℕ} (l k : Fin t → ℕ) (hk : ∀ j, k j ≤ c) (w : ℕ → ℕ) :
    ∑ r : Fin (c + 1), (∑ j : Fin t, if k j = r.1 then l j else 0) * w r.1 =
      ∑ j : Fin t, l j * w (k j) := by
  let f : Fin t → Fin (c + 1) := fun j ↦ ⟨k j, Nat.lt_succ_of_le (hk j)⟩
  have hcond : ∀ (j : Fin t) (r : Fin (c + 1)), (k j = r.1) ↔ (f j = r) :=
    fun j r ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  simpa [f, hcond] using sum_fiber_eq l f (fun r ↦ w r.1)

/-- **Canonical exponent-grouping identity for `sumPrimePow`**: grouping coefficients by exponent
into `m : Fin (c + 1) → ℕ := fun r ↦ ∑ j : Fin t, if k j = r.1 then l j else 0` preserves
`sumPrimePow K l k 1` and `sumPrimePow K l k p`, with `m 0 = 0` when `∀ j, 1 ≤ k j`. -/
theorem sumPrimePow_eq_canonical (K : Type*) [Field K] {c t : ℕ}
    (l k : Fin t → ℕ) (hk : ∀ j, k j ≤ c) :
    let m : Fin (c + 1) → ℕ := fun r ↦ ∑ j : Fin t, if k j = r.1 then l j else 0
    (∑ r : Fin (c + 1), m r = sumPrimePow K l k 1) ∧
    (∀ {p : ℕ}, p.Prime →
      sumPrimePow K l k p = ∑ r : Fin (c + 1), m r * p ^ (r.1 * inertiaDeg K p)) ∧
    ((∀ j, 1 ≤ k j) → m 0 = 0) := by
  intro m
  refine ⟨by simpa [m, sumPrimePow_one] using sum_weighted_canonical l k hk (fun _ ↦ 1),
    fun {p} hp ↦ ?_, fun hk_pos ↦ ?_⟩
  · rw [sumPrimePow_prime l k hp]
    exact (sum_weighted_canonical l k hk (fun e ↦ p ^ (e * inertiaDeg K p))).symm
  · simp only [m, Fin.val_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by have := hk_pos j; simp [show k j ≠ 0 by omega]

/-- For any number field `K`, `c : ℕ`, and `v`, `rSetSumGalois K c v` is finite. -/
theorem finite_rSetSumGalois (K : Type*) [Field K] [NumberField K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) : (rSetSumGalois K c v).Finite := by
  let box : Set (Fin (c + 1) → ℕ) := Set.pi Set.univ fun _ ↦ Set.Iic c
  have hdom : (box ×ˢ NumberField.ramifiedPrimes K).Finite :=
    (Set.Finite.pi fun _ ↦ Set.finite_Iic c).prod (NumberField.finite_ramifiedPrimes (K := K))
  refine (hdom.image
    (fun mp : (Fin (c + 1) → ℕ) × ℕ ↦
      ∑ r : Fin (c + 1), mp.1 r * mp.2 ^ (r.1 * inertiaDeg K mp.2))).subset ?_
  rintro n hn
  rcases mem_rSetSumGalois_iff.mp hn with ⟨t, l, k, p, hl, hram, hk, rfl⟩
  have hcan := sumPrimePow_eq_canonical K l k hk
  let m : Fin (c + 1) → ℕ := fun r ↦ ∑ j : Fin t, if k j = r.1 then l j else 0
  have hm_sum : ∑ r : Fin (c + 1), m r ≤ c := hcan.1.symm ▸ (mem_lSet_iff.mp hl).1
  have hm_box : m ∈ box := fun r _ ↦
    le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)) hm_sum
  exact ⟨⟨m, p⟩, ⟨hm_box, hram⟩, (hcan.2.1 (NumberField.prime_of_mem_ramifiedPrimes hram)).symm⟩

/-- For any number field `K`, `c : ℕ`, and `v`, `rSetSumPosGalois K c v` is finite. -/
theorem finite_rSetSumPosGalois (K : Type*) [Field K] [NumberField K] {R : Type*} [Zero R]
    (c : ℕ) (v : ℕ → R) : (rSetSumPosGalois K c v).Finite := by
  refine (finite_rSetSumGalois K c v).subset fun n hn ↦ ?_
  rcases mem_rSetSumPosGalois_iff.mp hn with ⟨t, l, k, p, hl, hram, hk, rfl⟩
  exact mem_rSetSumGalois_iff.mpr ⟨t, l, k, p, hl, hram, fun j ↦ (hk j).2, rfl⟩

private lemma sumPrimePow_eq_pos_canonical (K : Type*) [Field K] {c t : ℕ}
    (l k : Fin t → ℕ) (hk : ∀ j, 1 ≤ k j ∧ k j ≤ c) :
    let coeff : Fin c → ℕ := fun r ↦ ∑ j : Fin t, if k j = r.1 + 1 then l j else 0
    (∑ r : Fin c, coeff r = sumPrimePow K l k 1) ∧
    (∀ {p : ℕ}, p.Prime →
      sumPrimePow K l k p = ∑ r : Fin c, coeff r * p ^ ((r.1 + 1) * inertiaDeg K p)) := by
  intro coeff
  let f : Fin t → Fin c := fun j ↦ ⟨k j - 1, by have := (hk j).1; have := (hk j).2; omega⟩
  have hcond : ∀ (j : Fin t) (r : Fin c), (k j = r.1 + 1) ↔ (f j = r) := fun j r ↦ by
    have := (hk j).1; simp [f, Fin.ext_iff]; omega
  have hfval : ∀ j : Fin t, (f j).1 + 1 = k j := fun j ↦ by have := (hk j).1; simp [f]; omega
  refine ⟨?_, fun {p} hp ↦ ?_⟩
  · simpa [coeff, sumPrimePow_one, hcond] using sum_fiber_eq l f (fun _ ↦ 1)
  · rw [sumPrimePow_prime l k hp]
    simpa [coeff, hcond, hfval] using
      (sum_fiber_eq l f (fun r ↦ p ^ ((r.1 + 1) * inertiaDeg K p))).symm

section SumGalois

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

private lemma pow_sumPrimePow_sub_mem (φ : 𝓞 K) {p : ℕ} (hp : p.Prime)
    (hunram : p ∉ NumberField.ramifiedPrimes K) {t : ℕ} (l k : Fin t → ℕ) :
    φ ^ sumPrimePow K l k p - φ ^ sumPrimePow K l k 1 ∈ Ideal.span {(p : 𝓞 K)} := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
    sumPrimePow_prime l k hp, sumPrimePow_one]
  simp only [← Finset.prod_pow_eq_pow_sum, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [pow_mul]
  have hmem := flt_general_unramified_pow (φ ^ l j) hp hunram (k j)
  rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at hmem

/-- **Generalized sum-of-prime-powers congruence** (Lemma 4.7, arbitrary exponents). -/
theorem sump_general_congruence {m : ℕ} (A : Fin m → (𝓞 K)[X]) (lam : Fin m → 𝓞 K)
    {p : ℕ} (hp : p.Prime) (hunram : p ∉ NumberField.ramifiedPrimes K)
    {t : ℕ} (l k : Fin t → ℕ) :
    expPoly A lam (sumPrimePow K l k p) -
      (∑ i : Fin m, (A i).eval ((∑ j : Fin t, if k j = 0 then l j else 0 : ℕ) : 𝓞 K) *
        (lam i) ^ sumPrimePow K l k 1) ∈ Ideal.span {(p : 𝓞 K)} := by
  set S_p := sumPrimePow K l k p; set S_1 := sumPrimePow K l k 1
  set L₀ : ℕ := ∑ j : Fin t, if k j = 0 then l j else 0
  have hS_sub_mem : (S_p : 𝓞 K) - (L₀ : 𝓞 K) ∈ Ideal.span {(p : 𝓞 K)} := by
    have hS_eq : (S_p : 𝓞 K) = ∑ j : Fin t, ((l j * p ^ (k j * inertiaDeg K p) : ℕ) : 𝓞 K) := by
      simp [S_p, sumPrimePow_prime l k hp]
    have hL_eq : (L₀ : 𝓞 K) = ∑ j : Fin t, ((if k j = 0 then l j else 0 : ℕ) : 𝓞 K) := by simp [L₀]
    rw [hS_eq, hL_eq, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos (k j) with hkj | hkj
    · simp [hkj]
    · have hkpos : k j * inertiaDeg K p ≠ 0 :=
        Nat.mul_ne_zero (by omega) (Nat.ne_of_gt (inertiaDeg_pos K hp))
      rcases dvd_mul_of_dvd_right (dvd_pow_self p hkpos) (l j) with ⟨q, hq⟩
      simp only [Nat.ne_of_gt hkj, ↓reduceIte, Nat.cast_zero, sub_zero, Ideal.mem_span_singleton]
      exact ⟨q, by exact_mod_cast hq⟩
  rw [expPoly_def, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hdecomp : (A i).eval (S_p : 𝓞 K) * (lam i) ^ S_p - (A i).eval (L₀ : 𝓞 K) * (lam i) ^ S_1 =
      ((A i).eval (S_p : 𝓞 K) - (A i).eval (L₀ : 𝓞 K)) * (lam i) ^ S_p +
        (A i).eval (L₀ : 𝓞 K) * ((lam i) ^ S_p - (lam i) ^ S_1) := by ring
  exact hdecomp ▸ Ideal.add_mem _
    (Ideal.mul_mem_right _ _ (eval_sub_mem_of_sub_mem hS_sub_mem (A i)))
    (Ideal.mul_mem_left _ _ (pow_sumPrimePow_sub_mem (lam i) hp hunram l k))

/-- **Unramified sum-of-prime-powers congruence** (Lemma 4.7, with `∀ j, l j ≠ 0 → 1 ≤ k j`). -/
theorem sump_congruence {m : ℕ} (A : Fin m → (𝓞 K)[X]) (lam : Fin m → 𝓞 K)
    {p : ℕ} (hp : p.Prime) (hunram : p ∉ NumberField.ramifiedPrimes K)
    {t : ℕ} (l k : Fin t → ℕ) (hk : ∀ j, l j ≠ 0 → 1 ≤ k j) :
    expPoly A lam (sumPrimePow K l k p) - simpleExpPoly A lam (sumPrimePow K l k 1) ∈
      Ideal.span {(p : 𝓞 K)} := by
  have hL0 : (∑ j : Fin t, if k j = 0 then l j else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    split_ifs with hkj <;> [by_contra hlj; rfl]; have := hk j hlj; omega
  have hgen := sump_general_congruence A lam hp hunram l k
  rwa [hL0, Nat.cast_zero, ← simpleExpPoly_def] at hgen

/-- **Unrestricted simple-sequence sum-of-prime-powers congruence** (Lemma 4.7, constant `A`). -/
theorem sump_congruence_simple {m : ℕ} (A : Fin m → (𝓞 K)[X]) (lam : Fin m → 𝓞 K)
    {p : ℕ} (hp : p.Prime) (hunram : p ∉ NumberField.ramifiedPrimes K)
    {t : ℕ} (l k : Fin t → ℕ) :
    simpleExpPoly A lam (sumPrimePow K l k p) - simpleExpPoly A lam (sumPrimePow K l k 1) ∈
      Ideal.span {(p : 𝓞 K)} := by
  have hgen := sump_general_congruence (fun i ↦ Polynomial.C ((A i).eval 0)) lam hp hunram l k
  simp only [Polynomial.eval_C] at hgen
  rwa [← simpleExpPoly_eq_expPoly_C, ← simpleExpPoly_def] at hgen

/-- **Effective prime bound for unramified sum-of-prime-powers zeros** (Theorem 4.6). -/
theorem sumtheoremQ_prime_le_absNorm {m t : ℕ} {A : Fin m → (𝓞 K)[X]} {lam : Fin m → 𝓞 K}
    {c p : ℕ} {l k : Fin t → ℕ}
    (hl : sumPrimePow K l k 1 ∈ lSet c (simpleExpPoly A lam))
    (hp : p.Prime) (hunram : p ∉ NumberField.ramifiedPrimes K) (hk : ∀ j, 1 ≤ k j ∧ k j ≤ c)
    (hzero : expPoly A lam (sumPrimePow K l k p) = 0) :
    p ∣ (Ideal.span {simpleExpPoly A lam (sumPrimePow K l k 1)}).absNorm ∧
      p ≤ (Ideal.span {simpleExpPoly A lam (sumPrimePow K l k 1)}).absNorm := by
  have hcong := sump_congruence A lam hp hunram l k (fun j _ ↦ (hk j).1)
  rw [hzero, zero_sub] at hcong
  have hdvd := span_dvd_of_mem ((Submodule.neg_mem_iff _).mp hcong)
  exact ⟨dvd_absNorm_of_span_dvd hdvd, le_absNorm_of_span_dvd (mem_lSet_iff.mp hl).2 hdvd⟩

/-- **Bounded finite-search equivalence for unramified sum-of-prime-powers zeros** (Theorem 4.6).
-/
theorem sumtheoremQ_exists_zero_iff_bounded {m : ℕ} (A : Fin m → (𝓞 K)[X]) (lam : Fin m → 𝓞 K)
    (c : ℕ) : (∃ n ∈ qSetSumPosGalois K c (simpleExpPoly A lam), expPoly A lam n = 0) ↔
      ∃ coeff : Fin c → ℕ,
        ∑ r : Fin c, coeff r ≤ c ∧
        simpleExpPoly A lam (∑ r : Fin c, coeff r) ≠ 0 ∧
        ∃ p ≤ (Ideal.span {simpleExpPoly A lam (∑ r : Fin c, coeff r)}).absNorm,
          p.Prime ∧ p ∉ NumberField.ramifiedPrimes K ∧
          expPoly A lam (∑ r : Fin c, coeff r * p ^ ((r.1 + 1) * inertiaDeg K p)) = 0 := by
  constructor
  · rintro ⟨n, hn, hzero⟩
    rcases mem_qSetSumPosGalois_iff.mp hn with ⟨t, l, k, p, hl, hp, hunram, hk, rfl⟩
    have hcan := sumPrimePow_eq_pos_canonical K l k hk
    have hb := sumtheoremQ_prime_le_absNorm hl hp hunram hk hzero
    exact ⟨_, hcan.1.symm ▸ (mem_lSet_iff.mp hl).1, hcan.1.symm ▸ (mem_lSet_iff.mp hl).2,
      p, hcan.1.symm ▸ hb.2, hp, hunram, hcan.2 hp ▸ hzero⟩
  · rintro ⟨coeff, hsum_le, hv_ne, p, _, hp, hunram, hzero⟩
    let k : Fin c → ℕ := fun r ↦ r.1 + 1
    have hl_mem : sumPrimePow K coeff k 1 ∈ lSet c (simpleExpPoly A lam) := by
      rw [mem_lSet_iff, sumPrimePow_one]; exact ⟨hsum_le, hv_ne⟩
    exact ⟨sumPrimePow K coeff k p, mem_qSetSumPosGalois_iff.mpr
      ⟨c, coeff, k, p, hl_mem, hp, hunram, fun r ↦ ⟨by simp [k], by simp [k]⟩, rfl⟩,
      (sumPrimePow_prime (K := K) coeff k hp).symm ▸ hzero⟩

/-- **Bounded finite-search equivalence for Galois sum-of-prime-powers** (Theorem 4.5). -/
theorem sumtheorem_exists_zero_iff_bounded {m : ℕ} (A : Fin m → (𝓞 K)[X]) (lam : Fin m → 𝓞 K)
    (c : ℕ) : (∃ n ∈ nSetSumPosGalois K c (simpleExpPoly A lam), expPoly A lam n = 0) ↔
      ∃ coeff : Fin c → ℕ,
        ∑ r : Fin c, coeff r ≤ c ∧
        simpleExpPoly A lam (∑ r : Fin c, coeff r) ≠ 0 ∧
        ∃ p ≤ max (NumberField.discr K).natAbs
            (Ideal.span {simpleExpPoly A lam (∑ r : Fin c, coeff r)}).absNorm,
          p.Prime ∧
          expPoly A lam (∑ r : Fin c, coeff r * p ^ ((r.1 + 1) * inertiaDeg K p)) = 0 := by
  constructor
  · rintro ⟨n, hn, hzero⟩
    rcases mem_nSetSumPosGalois_iff.mp hn with ⟨t, l, k, p, hl, hp, hk, rfl⟩
    have hcan := sumPrimePow_eq_pos_canonical K l k hk
    have hp_le : p ≤ max (NumberField.discr K).natAbs
        (Ideal.span {simpleExpPoly A lam (sumPrimePow K l k 1)}).absNorm := by
      by_cases hram : p ∈ NumberField.ramifiedPrimes K
      · exact le_trans (ramified_prime_le_natAbs_discr hram).2 (le_max_left _ _)
      · exact le_trans (sumtheoremQ_prime_le_absNorm hl hp hram hk hzero).2 (le_max_right _ _)
    exact ⟨_, hcan.1.symm ▸ (mem_lSet_iff.mp hl).1, hcan.1.symm ▸ (mem_lSet_iff.mp hl).2,
      p, hcan.1.symm ▸ hp_le, hp, hcan.2 hp ▸ hzero⟩
  · rintro ⟨coeff, hsum_le, hv_ne, p, _, hp, hzero⟩
    let k : Fin c → ℕ := fun r ↦ r.1 + 1
    have hl_mem : sumPrimePow K coeff k 1 ∈ lSet c (simpleExpPoly A lam) := by
      rw [mem_lSet_iff, sumPrimePow_one]; exact ⟨hsum_le, hv_ne⟩
    exact ⟨sumPrimePow K coeff k p, mem_nSetSumPosGalois_iff.mpr
      ⟨c, coeff, k, p, hl_mem, hp, fun r ↦ ⟨by simp [k], by simp [k]⟩, rfl⟩,
      (sumPrimePow_prime (K := K) coeff k hp).symm ▸ hzero⟩

/-- **Unrestricted simple-sequence sum-of-prime-powers finite-search equivalence**: for simple
exponential polynomials `simpleExpPoly A lam`, no `1 ≤ k j` restriction is needed on
`nSetSumGalois`. -/
theorem sumtheorem_simple_exists_zero_iff_bounded {m : ℕ} (A : Fin m → (𝓞 K)[X])
    (lam : Fin m → 𝓞 K) (c : ℕ) :
    (∃ n ∈ nSetSumGalois K c (simpleExpPoly A lam), simpleExpPoly A lam n = 0) ↔
      ∃ coeff : Fin (c + 1) → ℕ,
        ∑ r : Fin (c + 1), coeff r ≤ c ∧
        simpleExpPoly A lam (∑ r : Fin (c + 1), coeff r) ≠ 0 ∧
        ∃ p ≤ max (NumberField.discr K).natAbs
            (Ideal.span {simpleExpPoly A lam (∑ r : Fin (c + 1), coeff r)}).absNorm,
          p.Prime ∧
          simpleExpPoly A lam (∑ r : Fin (c + 1), coeff r * p ^ (r.1 * inertiaDeg K p)) = 0 := by
  constructor
  · rintro ⟨n, hn, hzero⟩
    rcases mem_nSetSumGalois_iff.mp hn with ⟨t, l, k, p, hl, hp, hk, rfl⟩
    have hcan := sumPrimePow_eq_canonical K l k hk
    have hp_le : p ≤ max (NumberField.discr K).natAbs
        (Ideal.span {simpleExpPoly A lam (sumPrimePow K l k 1)}).absNorm := by
      by_cases hram : p ∈ NumberField.ramifiedPrimes K
      · exact le_trans (ramified_prime_le_natAbs_discr hram).2 (le_max_left _ _)
      · have hcong := sump_congruence_simple A lam hp hram l k
        rw [hzero, zero_sub] at hcong
        have hdvd := span_dvd_of_mem ((Submodule.neg_mem_iff _).mp hcong)
        exact le_trans (le_absNorm_of_span_dvd (mem_lSet_iff.mp hl).2 hdvd) (le_max_right _ _)
    exact ⟨_, hcan.1.symm ▸ (mem_lSet_iff.mp hl).1, hcan.1.symm ▸ (mem_lSet_iff.mp hl).2,
      p, hcan.1.symm ▸ hp_le, hp, hcan.2.1 hp ▸ hzero⟩
  · rintro ⟨coeff, hsum_le, hv_ne, p, _, hp, hzero⟩
    let k : Fin (c + 1) → ℕ := fun r ↦ r.1
    have hl_mem : sumPrimePow K coeff k 1 ∈ lSet c (simpleExpPoly A lam) := by
      rw [mem_lSet_iff, sumPrimePow_one]; exact ⟨hsum_le, hv_ne⟩
    exact ⟨sumPrimePow K coeff k p, mem_nSetSumGalois_iff.mpr
      ⟨c + 1, coeff, k, p, hl_mem, hp, fun r ↦ Nat.le_of_lt_succ r.2, rfl⟩,
      (sumPrimePow_prime (K := K) coeff k hp).symm ▸ hzero⟩

end SumGalois

/-! ### Computable Decision Procedures for Theorem 4.6 and Theorem 4.5 -/

private def boundedSumLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | len + 1, rem =>
    (List.range (rem + 1)).flatMap fun x ↦ (boundedSumLists len (rem - x)).map (x :: ·)

private lemma mem_boundedSumLists_iff {len rem : ℕ} {ms : List ℕ} :
    ms ∈ boundedSumLists len rem ↔ ms.length = len ∧ ms.sum ≤ rem := by
  induction len generalizing rem ms with
  | zero =>
    simp only [boundedSumLists, List.mem_singleton]
    exact ⟨by rintro rfl; simp, fun h ↦ List.eq_nil_of_length_eq_zero h.1⟩
  | succ len ih =>
    simp only [boundedSumLists, List.mem_flatMap, List.mem_range, List.mem_map, Nat.lt_succ_iff]
    constructor
    · rintro ⟨x, _, rest, hrest, rfl⟩
      rcases ih.mp hrest with ⟨hlen, hsum⟩
      simp only [List.length_cons, List.sum_cons, hlen, true_and]; omega
    · rintro ⟨hlen, hsum⟩
      cases ms with
      | nil => simp at hlen
      | cons x rest =>
        simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hlen hsum
        exact ⟨x, by omega, rest, ih.mpr ⟨hlen, by omega⟩, rfl⟩

private def evalPosSumList (f p : ℕ) : List ℕ → ℕ :=
  go 1
where
  go : ℕ → List ℕ → ℕ
    | _, [] => 0
    | idx, x :: xs => x * p ^ (idx * f) + go (idx + 1) xs

private lemma sum_ofFn_nat : ∀ {len : ℕ} (coeff : Fin len → ℕ),
    (List.ofFn coeff).sum = ∑ r : Fin len, coeff r
  | 0, _ => by simp
  | _ + 1, coeff => by rw [List.ofFn_succ, List.sum_cons, sum_ofFn_nat, Fin.sum_univ_succ]

private lemma evalPosSumList_go_ofFn (f p : ℕ) :
    ∀ (len idx : ℕ) (coeff : Fin len → ℕ),
      evalPosSumList.go f p idx (List.ofFn coeff) =
        ∑ r : Fin len, coeff r * p ^ ((r.1 + idx) * f)
  | 0, _, _ => by simp [evalPosSumList.go]
  | len + 1, idx, coeff => by
    rw [List.ofFn_succ, evalPosSumList.go, evalPosSumList_go_ofFn f p len (idx + 1),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, Fin.val_succ]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show i.1 + 1 + idx = i.1 + (idx + 1) by omega]

private lemma exists_boundedSumLists_iff {c : ℕ} {P : List ℕ → Prop} :
    (∃ ms ∈ boundedSumLists c c, P ms) ↔
      ∃ coeff : Fin c → ℕ, ∑ r : Fin c, coeff r ≤ c ∧ P (List.ofFn coeff) := by
  simp only [mem_boundedSumLists_iff]
  constructor
  · rintro ⟨ms, ⟨hlen, hsum⟩, hP⟩
    let coeff : Fin c → ℕ := fun r ↦ ms[r.1]'(by omega)
    have hms : List.ofFn coeff = ms :=
      List.ext_getElem (by simp [hlen]) (fun i _ _ ↦ by simp [coeff])
    rw [← hms, sum_ofFn_nat] at hsum
    exact ⟨coeff, hsum, hms.symm ▸ hP⟩
  · rintro ⟨coeff, hsum, hP⟩
    exact ⟨List.ofFn coeff, ⟨List.length_ofFn, sum_ofFn_nat coeff ▸ hsum⟩, hP⟩

/-- Computable finite-search decision procedure for `qSetSumPosGalois` (Theorem 4.6). -/
def decideSumTheoremQ (c : ℕ) (isVZero : ℕ → Bool) (isRam : ℕ → Bool)
    (fDeg : ℕ → ℕ) (bound : ℕ → ℕ) (isUZero : ℕ → Bool) : Bool :=
  (boundedSumLists c c).any fun ms ↦
    let s1 := ms.sum
    !isVZero s1 &&
      (List.range (bound s1 + 1)).any fun p ↦
        decide p.Prime && !isRam p && isUZero (evalPosSumList (fDeg p) p ms)

/-- Correctness of `decideSumTheoremQ` (Theorem 4.6). -/
theorem decideSumTheoremQ_eq_true_iff {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    [DecidableEq (𝓞 K)] {m : ℕ} (A : Fin m → (𝓞 K)[X]) (lam : Fin m → 𝓞 K) (c : ℕ) :
    decideSumTheoremQ c (fun l ↦ decide (simpleExpPoly A lam l = 0))
        (fun p ↦ decide (p.Prime ∧ (p : ℤ) ∣ NumberField.discr K)) (inertiaDeg K)
        (fun l ↦ (Ideal.span {simpleExpPoly A lam l}).absNorm)
        (fun n ↦ decide (expPoly A lam n = 0)) = true ↔
      ∃ n ∈ qSetSumPosGalois K c (simpleExpPoly A lam), expPoly A lam n = 0 := by
  rw [sumtheoremQ_exists_zero_iff_bounded, decideSumTheoremQ, List.any_eq_true,
    exists_boundedSumLists_iff]
  refine exists_congr fun coeff ↦ and_congr_right fun _ ↦ ?_
  simp only [sum_ofFn_nat, List.mem_range, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Nat.lt_succ_iff, evalPosSumList,
    evalPosSumList_go_ofFn]
  refine and_congr_right fun _ ↦ exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨⟨hp, hndvd⟩, hz⟩
    exact ⟨hp, fun hr ↦ hndvd ⟨hp, (NumberField.mem_ramifiedPrimes_iff_dvd_discr hp).mp hr⟩, hz⟩
  · rintro ⟨hp, hunram, hz⟩
    exact ⟨⟨hp, fun ⟨_, hd⟩ ↦ hunram ((NumberField.mem_ramifiedPrimes_iff_dvd_discr hp).mpr hd)⟩,
      hz⟩

/-- Computable finite-search decision procedure for `nSetSumPosGalois` (Theorem 4.5). -/
def decideSumTheorem (c : ℕ) (discrBound : ℕ) (isVZero : ℕ → Bool)
    (fDeg : ℕ → ℕ) (normBound : ℕ → ℕ) (isUZero : ℕ → Bool) : Bool :=
  (boundedSumLists c c).any fun ms ↦
    let s1 := ms.sum
    !isVZero s1 &&
      (List.range (max discrBound (normBound s1) + 1)).any fun p ↦
        decide p.Prime && isUZero (evalPosSumList (fDeg p) p ms)

/-- Correctness of `decideSumTheorem` (Theorem 4.5). -/
theorem decideSumTheorem_eq_true_iff {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    [DecidableEq (𝓞 K)] {m : ℕ} (A : Fin m → (𝓞 K)[X]) (lam : Fin m → 𝓞 K) (c : ℕ) :
    decideSumTheorem c (NumberField.discr K).natAbs (fun l ↦ decide (simpleExpPoly A lam l = 0))
        (inertiaDeg K) (fun l ↦ (Ideal.span {simpleExpPoly A lam l}).absNorm)
        (fun n ↦ decide (expPoly A lam n = 0)) = true ↔
      ∃ n ∈ nSetSumPosGalois K c (simpleExpPoly A lam), expPoly A lam n = 0 := by
  rw [sumtheorem_exists_zero_iff_bounded, decideSumTheorem, List.any_eq_true,
    exists_boundedSumLists_iff]
  refine exists_congr fun coeff ↦ and_congr_right fun _ ↦ ?_
  simp [sum_ofFn_nat, evalPosSumList, evalPosSumList_go_ofFn]

end Papers.arxiv_2006_07432
