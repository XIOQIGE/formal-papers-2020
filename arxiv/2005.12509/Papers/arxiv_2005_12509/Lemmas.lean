module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, Neha Elizabeth Thomas, K
   Vishnu Namboothiri, "A Menon-type Identity concerning Dirichlet characters and a
   generalization of the gcd function", arXiv:2005.12509, https://arxiv.org/abs/2005.12509.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DirichletCharacter.Decomposition
public import Papers.arxiv_2005_12509.Preliminaries

import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Menon-Type Dirichlet Character Sums and Prime-Power Reduction Lemmas

This module defines the generalized Menon character sum $\sum_{1 \le k \le n,\, (k, n)_s = 1}
(k - 1, n)_s\,\chi(k)$ and formalizes the prime-power character-sum lemmas and prime-power
evaluations from Section 3 of `main.tex` (`arXiv:2005.12509`):

1. **Menon character sum and basic API**: defines `menonCharSum` together with its definitional
   expansion (`menonCharSum_def`), boundary evaluations at $s = 0$, $n = 0$, and $n = 1$, and
   canonical `ZMod` form (`menonCharSum_eq_sum_zmod`).
2. **Primitive prime-power shift sums**: proves `lemma_l1`, evaluating
   $\sum_{1 \le k \le p^{n-m},\, (k, p^{n-m})_s = 1} \chi(k p^m + 1)$ for a primitive Dirichlet
   character $\chi$ modulo $p^n$ ($s \mid n$, $s \mid m$, $s \le m < n$) as $-1$ when $m = n - s$
   and $0$ otherwise.
3. **Shift reduction and primitive prime-power evaluation**: establishes the shared shift
   decomposition `menonCharSum_primePow_eq_sum_shifts` for any nonprincipal Dirichlet character
   modulo $p^{qs}$, and deduces the primitive prime-power case `theorem_1_primePow`.
4. **General prime-power shift sums and conductor evaluation**: establishes `lemma_l3` for a
   character modulo $p^{qs}$ of conductor $p^{rs}$ ($1 \le r \le q$) via reduction modulo its
   conductor and Cohen's partition lemma (`sum_filter_genGcd_eq_mul_sum_of_pow_dvd`), and deduces
   the general prime-power Menon character sum `lemma_l4`.

## Main declarations

- `Papers.arxiv_2005_12509.menonCharSum`, `Papers.arxiv_2005_12509.menonCharSum_def`,
  `Papers.arxiv_2005_12509.menonCharSum_zero_left`,
  `Papers.arxiv_2005_12509.menonCharSum_zero_right`,
  `Papers.arxiv_2005_12509.menonCharSum_one_right`,
  `Papers.arxiv_2005_12509.menonCharSum_eq_sum_zmod`: definition and elementary API for the
  Menon character sum.
- `Papers.arxiv_2005_12509.lemma_l1`: shifted unit sum for a primitive character modulo $p^n$.
- `Papers.arxiv_2005_12509.menonCharSum_primePow_eq_sum_shifts`: reduction of `menonCharSum` at
  a prime power $p^{qs}$ to shifted character sums.
- `Papers.arxiv_2005_12509.theorem_1_primePow`: evaluation of `menonCharSum` for a primitive
  character modulo $p^{qs}$.
- `Papers.arxiv_2005_12509.lemma_l3`, `Papers.arxiv_2005_12509.lemma_l4`: shifted character sum
  and Menon character sum for a character modulo $p^{qs}$ with conductor $p^{rs}$ ($1 \le r \le q$).

## Source correspondence

- `main.tex`, Section 3 (`arXiv:2005.12509`):
  - Menon-type character sum: `menonCharSum`, `menonCharSum_def`, `menonCharSum_zero_left`,
    `menonCharSum_zero_right`, `menonCharSum_one_right`, `menonCharSum_eq_sum_zmod`.
  - Lemma `\ref{l1}`: `lemma_l1`.
  - Prime-power shift reduction and prime-power case of Theorem `\ref{theo1}`:
    `menonCharSum_primePow_eq_sum_shifts`, `theorem_1_primePow`.
  - Lemma `\ref{l3}`: `lemma_l3`.
  - Lemma `\ref{l4}`: `lemma_l4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2005_12509

open PaperLib

/-! ### Helper Lemmas -/

section Helpers

private lemma genGcd_zmod_val {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (a : ℕ) :
    Nat.genGcd s (a : ZMod n).val n = Nat.genGcd s a n := by
  rw [ZMod.val_natCast, Nat.genGcd_mod_left hs (by omega)]

private lemma genGcd_primePow_eq_one_iff {s p k a : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (hsk : s ≤ k) :
    Nat.genGcd s a (p ^ k) = 1 ↔ ¬ (p ^ s ∣ a) := by
  have hs0 : s ≠ 0 := by omega
  have hps_dvd : p ^ s ∣ p ^ k := Nat.pow_dvd_pow p hsk
  rw [Nat.genGcd_eq_one_iff_prime hs]
  refine ⟨fun h ha ↦ h p hp ⟨ha, hps_dvd⟩, fun h q hq ⟨hqa, hqk⟩ ↦ ?_⟩
  have hqdvd : q ∣ p ^ k := (dvd_pow_self q hs0).trans hqk
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd)
  exact h (hqp ▸ hqa)

private lemma natCast_mul_pow_add_one_zmod {p n m k a : ℕ} (hkm : k + m = n) :
    (((a : ZMod (p ^ k)).val * p ^ m + 1 : ℕ) : ZMod (p ^ n)) =
      ((a * p ^ m + 1 : ℕ) : ZMod (p ^ n)) := by
  have hdiv := Nat.div_add_mod a (p ^ k)
  have hpn : p ^ k * p ^ m = p ^ n := by rw [← pow_add, hkm]
  have hmul : (a / p ^ k) * (p ^ k * p ^ m) + ((a % p ^ k) * p ^ m + 1) = a * p ^ m + 1 := by
    calc
      (a / p ^ k) * (p ^ k * p ^ m) + ((a % p ^ k) * p ^ m + 1)
        = (p ^ k * (a / p ^ k) + a % p ^ k) * p ^ m + 1 := by ring
      _ = a * p ^ m + 1 := by rw [hdiv]
  conv_lhs => rw [ZMod.val_natCast]
  conv_rhs =>
    rw [← hmul, Nat.cast_add, Nat.cast_mul, hpn, ZMod.natCast_self, mul_zero, zero_add]

private lemma isCoprime_mul_pow_add_one {p n m k : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    IsCoprime ((k * p ^ m + 1 : ℕ) : ℤ) ((p ^ n : ℕ) : ℤ) := by
  refine Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right n ?_)
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hpd
  have hpm : p ∣ k * p ^ m := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) k
  have hp1 : p ∣ 1 := (Nat.dvd_add_right hpm).mp hpd
  exact hp.not_dvd_one hp1

private lemma not_factorsThrough_primePow_sub {p n s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hsn : s ≤ n)
    (χ : DirichletCharacter ℂ (p ^ n)) (hχ : χ.IsPrimitive) :
    ¬ χ.FactorsThrough (p ^ (n - s)) := by
  let hne : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  intro hfac
  have hdvd : χ.conductor ∣ p ^ (n - s) :=
    DirichletCharacter.conductor_dvd_of_mem_conductorSet χ
      ((DirichletCharacter.mem_conductorSet_iff χ).mpr hfac)
  rw [(DirichletCharacter.isPrimitive_def χ).mp hχ] at hdvd
  have hle : p ^ n ≤ p ^ (n - s) := Nat.le_of_dvd (pow_pos hp.pos (n - s)) hdvd
  have hlt : p ^ (n - s) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

private lemma chi_ne_one_of_conductor_eq_primePow {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (χ : DirichletCharacter ℂ (p ^ n)) (hcond : χ.conductor = p ^ k) :
    χ ≠ 1 := by
  let hne : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  intro h1
  rw [DirichletCharacter.eq_one_iff_conductor_eq_one, hcond] at h1
  have hgt : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
  omega

private lemma zmod_mul_shift_add_one {p n s m t j b : ℕ} (hsn : s ≤ n) (hsm : s ≤ m)
    (htm : t + m = n - s) :
    ((b * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) * ((j * p ^ m + 1 : ℕ) : ZMod (p ^ n)) =
      (((j + b * p ^ t) * p ^ m + 1 : ℕ) : ZMod (p ^ n)) := by
  have hpow_hi : p ^ n ∣ p ^ (n - s + m) := Nat.pow_dvd_pow p (by omega)
  have hzero : ((b * j * p ^ (n - s + m) : ℕ) : ZMod (p ^ n)) = 0 := by
    obtain ⟨c, hc⟩ := hpow_hi
    rw [hc, ← mul_assoc, mul_comm _ (p ^ n), mul_assoc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hpow_mid : p ^ t * p ^ m = p ^ (n - s) := by rw [← pow_add, htm]
  calc
    ((b * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) * ((j * p ^ m + 1 : ℕ) : ZMod (p ^ n))
      = (((b * p ^ (n - s) + 1) * (j * p ^ m + 1) : ℕ) : ZMod (p ^ n)) := by rw [Nat.cast_mul]
    _ = ((b * j * p ^ (n - s + m) + ((j + b * p ^ t) * p ^ m + 1) : ℕ) : ZMod (p ^ n)) := by
        congr 1
        rw [pow_add, ← hpow_mid]
        ring
    _ = (((j + b * p ^ t) * p ^ m + 1 : ℕ) : ZMod (p ^ n)) := by
        rw [Nat.cast_add, hzero, zero_add]

private lemma sum_zmod_eq_zero_of_shift {M : ℕ} [NeZero M] {f : ZMod M → ℂ} {c : ZMod M} {w : ℂ}
    (hw : w ≠ 1) (hshift : ∀ x : ZMod M, w * f x = f (x + c)) :
    ∑ x : ZMod M, f x = 0 := by
  have hmul : w * ∑ x : ZMod M, f x = ∑ x : ZMod M, f x := by
    rw [Finset.mul_sum]
    calc
      ∑ x : ZMod M, w * f x = ∑ x : ZMod M, f (x + c) := Finset.sum_congr rfl fun x _ ↦ hshift x
      _ = ∑ x : ZMod M, f x := Equiv.sum_comp (Equiv.addRight c) f
  have hfac : (w - 1) * ∑ x : ZMod M, f x = 0 := by
    calc
      (w - 1) * ∑ x : ZMod M, f x = w * ∑ x : ZMod M, f x - ∑ x : ZMod M, f x := by ring
      _ = 0 := sub_eq_zero.mpr hmul
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw)

private lemma sum_Ico_pow_sub_one_mul_kleeTotient {s a q r p : ℕ} (hp : p.Prime)
    (hs : 1 ≤ s) (ha : a = q * s) (hrq : r ≤ q) :
    ∑ t ∈ Finset.Ico r q, ((p ^ (t * s) : ℂ) - 1) *
        (ArithmeticFunction.kleeTotient s (p ^ (a - t * s)) : ℂ) =
      ((q - r : ℕ) : ℂ) * ((p ^ a : ℂ) - (p ^ (a - s) : ℂ)) +
        (1 - (p ^ (a - r * s) : ℂ)) := by
  have hterm : ∀ t ∈ Finset.Ico r q,
      ((p ^ (t * s) : ℂ) - 1) * (ArithmeticFunction.kleeTotient s (p ^ (a - t * s)) : ℂ) =
        ((p ^ a : ℂ) - (p ^ (a - s) : ℂ)) +
          ((p ^ (a - (t + 1) * s) : ℂ) - (p ^ (a - t * s) : ℂ)) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have htq : t + 1 ≤ q := ht.2
    have hts_le : t * s ≤ a := ha ▸ Nat.mul_le_mul_right s ht.2.le
    have ht1s_le : (t + 1) * s ≤ a := ha ▸ Nat.mul_le_mul_right s htq
    have hs_le : s ≤ a - t * s := by
      have : (t + 1) * s = t * s + s := by ring
      omega
    have hsub_s : a - t * s - s = a - (t + 1) * s := by
      have : (t + 1) * s = t * s + s := by ring
      omega
    have hle_pow : p ^ (a - (t + 1) * s) ≤ p ^ (a - t * s) :=
      Nat.pow_le_pow_right hp.pos (Nat.sub_le_sub_left (Nat.mul_le_mul_right s (by omega)) a)
    rw [kleeTotient_primePow_of_le hp hs hs_le, hsub_s, Nat.cast_sub hle_pow]
    have hpa1 : (p ^ (t * s) : ℂ) * (p ^ (a - t * s) : ℂ) = (p ^ a : ℂ) := by
      rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← pow_add, Nat.add_sub_cancel' hts_le,
        Nat.cast_pow]
    have hpa2 : (p ^ (t * s) : ℂ) * (p ^ (a - (t + 1) * s) : ℂ) = (p ^ (a - s) : ℂ) := by
      have hexp : t * s + (a - (t + 1) * s) = a - s := by
        have : (t + 1) * s = t * s + s := by ring
        omega
      rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← pow_add, hexp, Nat.cast_pow]
    calc
      ((p ^ (t * s) : ℂ) - 1) * ((p ^ (a - t * s) : ℕ) - (p ^ (a - (t + 1) * s) : ℕ) : ℂ)
        = (p ^ (t * s) : ℂ) * (p ^ (a - t * s) : ℂ) -
            (p ^ (t * s) : ℂ) * (p ^ (a - (t + 1) * s) : ℂ) -
            (p ^ (a - t * s) : ℂ) + (p ^ (a - (t + 1) * s) : ℂ) := by
          push_cast; ring
      _ = ((p ^ a : ℂ) - (p ^ (a - s) : ℂ)) +
            ((p ^ (a - (t + 1) * s) : ℂ) - (p ^ (a - t * s) : ℂ)) := by
          rw [hpa1, hpa2]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul]
  let F : ℕ → ℂ := fun k ↦ (p ^ (a - (r + k) * s) : ℂ)
  have htel :
      ∑ t ∈ Finset.Ico r q, ((p ^ (a - (t + 1) * s) : ℂ) - (p ^ (a - t * s) : ℂ)) =
        (p ^ (a - q * s) : ℂ) - (p ^ (a - r * s) : ℂ) := by
    have hbij :
        ∑ t ∈ Finset.Ico r q, ((p ^ (a - (t + 1) * s) : ℂ) - (p ^ (a - t * s) : ℂ)) =
          ∑ k ∈ Finset.range (q - r), (F (k + 1) - F k) := by
      refine Finset.sum_bij (fun t _ ↦ t - r) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Ico] at ht
        rw [Finset.mem_range]
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_Ico] at ht₁ ht₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨r + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        rw [Finset.mem_Ico] at ht
        have hrt1 : r + (t - r + 1) = t + 1 := by omega
        have hrt0 : r + (t - r) = t := Nat.add_sub_cancel' ht.1
        dsimp only [F]
        rw [hrt1, hrt0]
    rw [hbij, Finset.sum_range_sub F (q - r)]
    dsimp only [F]
    rw [Nat.add_sub_cancel' hrq, Nat.add_zero]
  rw [htel, ha, Nat.sub_self, pow_zero]

end Helpers

/-! ### Menon Character Sum and Basic API -/

section MenonCharSum

/-- The generalized Menon character sum $\sum_{1 \le k \le n,\, (k, n)_s = 1} (k - 1, n)_s\,\chi(k)$
associated to an order $s \in \mathbb{N}$ and a complex Dirichlet character $\chi$ modulo $n$. -/
noncomputable def menonCharSum (s n : ℕ) (χ : DirichletCharacter ℂ n) : ℂ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.genGcd s k n = 1),
    (Nat.genGcd s (k - 1) n : ℂ) * χ k

/-- Definitional expansion of `menonCharSum`. -/
theorem menonCharSum_def (s n : ℕ) (χ : DirichletCharacter ℂ n) :
    menonCharSum s n χ =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.genGcd s k n = 1),
        (Nat.genGcd s (k - 1) n : ℂ) * χ k :=
  rfl

/-- At order $s = 0$, the Menon character sum vanishes identically. -/
@[simp]
theorem menonCharSum_zero_left (n : ℕ) (χ : DirichletCharacter ℂ n) :
    menonCharSum 0 n χ = 0 := by
  simp [menonCharSum_def]

/-- At modulus $n = 0$, the Menon character sum vanishes identically. -/
@[simp]
theorem menonCharSum_zero_right (s : ℕ) (χ : DirichletCharacter ℂ 0) :
    menonCharSum s 0 χ = 0 := by
  simp [menonCharSum_def]

/-- At modulus $n = 1$ with $1 \le s$, the Menon character sum equals $1$. -/
@[simp]
theorem menonCharSum_one_right {s : ℕ} (hs : 1 ≤ s) (χ : DirichletCharacter ℂ 1) :
    menonCharSum s 1 χ = 1 := by
  have hfilt : (Finset.Icc 1 1).filter (fun k ↦ Nat.genGcd s k 1 = 1) = {1} := by
    ext k
    simp [Nat.genGcd_one_right hs]
  rw [menonCharSum_def, hfilt, Finset.sum_singleton, Nat.sub_self, Nat.genGcd_one_right hs,
    Nat.cast_one, one_mul, Subsingleton.elim ((1 : ℕ) : ZMod 1) 1, map_one]

/-- Equivalence between `menonCharSum s N χ` ($1 \le s$, $N \neq 0$) and the corresponding sum
indexed over `ZMod N`. -/
theorem menonCharSum_eq_sum_zmod {s N : ℕ} [NeZero N] (hs : 1 ≤ s)
    (χ : DirichletCharacter ℂ N) :
    menonCharSum s N χ = ∑ x : ZMod N,
      if Nat.genGcd s x.val N = 1 then (Nat.genGcd s (x - 1).val N : ℂ) * χ x else 0 := by
  have hN : 1 ≤ N := NeZero.one_le
  rw [menonCharSum_def, Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod N)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro k₁ hk₁ k₂ hk₂ heq
    exact ((isCompleteResidueSystem_iff hN _).mp (isCompleteResidueSystem_Icc hN)).2
      (Finset.mem_coe.mpr hk₁) (Finset.mem_coe.mpr hk₂) heq
  · intro x _
    obtain ⟨k, ⟨hk, hkx⟩, _⟩ := isCompleteResidueSystem_Icc hN x
    exact ⟨k, hk, hkx⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [genGcd_zmod_val hs hN]
    have hsub : ((k : ZMod N) - 1).val = k - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub hk.1, ZMod.val_natCast_of_lt (by omega)]
    rw [hsub]

end MenonCharSum

/-! ### Prime-Power Shift Sums and Primitive Prime-Power Evaluation -/

section PrimePowerLemmas

private lemma lemma_l1_eq_sub {s n m p b : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hns_ge : s ≤ n - s)
    (hm_eq : m = n - s) (χ : DirichletCharacter ℂ (p ^ n))
    (hχb : χ ((b * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) ≠ 1) :
    ∑ k ∈ (Finset.Icc 1 (p ^ (n - m))).filter (fun k ↦ Nat.genGcd s k (p ^ (n - m)) = 1),
      χ ((k * p ^ m + 1 : ℕ) : ZMod (p ^ n)) = (-1 : ℂ) := by
  have hnm_s : n - m = s := by omega
  let hne_s : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  let f : ZMod (p ^ s) → ℂ := fun x ↦ χ ((x.val * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n))
  have hshift : ∀ x : ZMod (p ^ s),
      χ ((b * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) * f x = f (x + (b : ZMod (p ^ s))) := by
    intro x
    simp only [f]
    rw [← map_mul χ]
    congr 1
    calc
      ((b * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) *
          ((x.val * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n))
        = (((x.val + b * p ^ 0) * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) :=
          zmod_mul_shift_add_one (by omega) hns_ge (zero_add (n - s))
      _ = (((x.val + b : ℕ) * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) := by rw [pow_zero, mul_one]
      _ = (((x + (b : ZMod (p ^ s))).val * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) := by
          have hadd : (x + (b : ZMod (p ^ s))) = ((x.val + b : ℕ) : ZMod (p ^ s)) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val]
          rw [hadd]
          exact (natCast_mul_pow_add_one_zmod (by omega : s + (n - s) = n)).symm
  have hsum_zero : ∑ x : ZMod (p ^ s), f x = 0 := sum_zmod_eq_zero_of_shift hχb hshift
  have hfilt :
      (Finset.Icc 1 (p ^ s)).filter (fun k ↦ Nat.genGcd s k (p ^ s) = 1) =
        Finset.Ico 1 (p ^ s) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico,
      genGcd_primePow_eq_one_iff hp hs le_rfl]
    refine ⟨fun ⟨⟨hk1, hkle⟩, hndvd⟩ ↦ ⟨hk1, lt_of_le_of_ne hkle fun hke ↦ hndvd (hke ▸ dvd_rfl)⟩,
      fun ⟨hk1, hklt⟩ ↦ ⟨⟨hk1, hklt.le⟩, Nat.not_dvd_of_pos_of_lt (by omega) hklt⟩⟩
  have hsum_ico :
      ∑ k ∈ Finset.Ico 1 (p ^ s), f (k : ZMod (p ^ s)) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod (p ^ s)), f x := by
    refine Finset.sum_bij (fun k _ ↦ (k : ZMod (p ^ s))) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _)]
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hk.2, ZMod.val_zero] at hval
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Ico] at hk₁ hk₂
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hk₁.2, ZMod.val_natCast_of_lt hk₂.2] at hval
    · intro x hx
      rw [Finset.mem_erase] at hx
      have hx0 : x.val ≠ 0 := fun hv ↦ hx.1 (by rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_zero])
      exact ⟨x.val, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hx0, ZMod.val_lt x⟩,
        ZMod.natCast_zmod_val x⟩
  have hadd_zero : f 0 + ∑ x ∈ Finset.univ.erase (0 : ZMod (p ^ s)), f x = 0 := by
    rw [Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0), hsum_zero]
  have hf0 : f 0 = 1 := by
    simp only [f, ZMod.val_zero, zero_mul, zero_add, Nat.cast_one, map_one]
  have hcongr :
      ∑ k ∈ Finset.Ico 1 (p ^ s), χ ((k * p ^ m + 1 : ℕ) : ZMod (p ^ n)) =
        ∑ k ∈ Finset.Ico 1 (p ^ s), f (k : ZMod (p ^ s)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    simp only [f, ZMod.val_natCast_of_lt hk.2, hm_eq]
  rw [hnm_s, hfilt, hcongr, hsum_ico]
  rw [hf0] at hadd_zero
  exact eq_neg_of_add_eq_zero_right hadd_zero

private lemma lemma_l1_ne_sub {s n m p b : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hsn : s ∣ n)
    (hsm : s ∣ m) (hm_lo : s ≤ m) (hm_hi : m < n) (hm_ne : m ≠ n - s)
    (χ : DirichletCharacter ℂ (p ^ n))
    (hχb : χ ((b * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) ≠ 1) :
    ∑ k ∈ (Finset.Icc 1 (p ^ (n - m))).filter (fun k ↦ Nat.genGcd s k (p ^ (n - m)) = 1),
      χ ((k * p ^ m + 1 : ℕ) : ZMod (p ^ n)) = 0 := by
  obtain ⟨q, hq⟩ := hsn
  obtain ⟨t, ht⟩ := hsm
  have hqt : t < q := Nat.lt_of_mul_lt_mul_left (a := s) (by omega)
  have hnm_eq : n - m = s * (q - t) := by rw [hq, ht, ← Nat.mul_sub]
  have hsnm : s ≤ n - m := by rw [hnm_eq]; exact Nat.le_mul_of_pos_right s (by omega)
  let hne_nm : NeZero (p ^ (n - m)) := ⟨pow_ne_zero (n - m) hp.ne_zero⟩
  have hqt2 : t + 2 ≤ q := by
    by_contra hlt
    push Not at hlt
    have htq : t = q - 1 := by omega
    have hcontra : m = n - s := by rw [hq, ht, htq, Nat.mul_sub_one]
    exact hm_ne hcontra
  have hs_nsm : s ≤ n - s - m := by
    have hsub : n - s - m = s * (q - 1 - t) := by
      rw [hq, ht, ← Nat.mul_sub_one, ← Nat.mul_sub]
    rw [hsub]
    exact Nat.le_mul_of_pos_right s (by omega)
  let g : ZMod (p ^ (n - m)) → ℂ := fun x ↦
    if Nat.genGcd s x.val (p ^ (n - m)) = 1 then
      χ ((x.val * p ^ m + 1 : ℕ) : ZMod (p ^ n))
    else 0
  have hsum_g :
      ∑ k ∈ (Finset.Icc 1 (p ^ (n - m))).filter (fun k ↦ Nat.genGcd s k (p ^ (n - m)) = 1),
        χ ((k * p ^ m + 1 : ℕ) : ZMod (p ^ n)) = ∑ x : ZMod (p ^ (n - m)), g x := by
    have hpos_nm : 1 ≤ p ^ (n - m) := Nat.one_le_pow (n - m) p hp.pos
    rw [Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ (k : ZMod (p ^ (n - m)))) (fun _ _ ↦ Finset.mem_univ _) ?_
      ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ heq
      exact ((isCompleteResidueSystem_iff hpos_nm _).mp
        (isCompleteResidueSystem_Icc hpos_nm)).2
        (Finset.mem_coe.mpr hk₁) (Finset.mem_coe.mpr hk₂) heq
    · intro x _
      obtain ⟨k, ⟨hk, hkx⟩, _⟩ := isCompleteResidueSystem_Icc hpos_nm x
      exact ⟨k, hk, hkx⟩
    · intro k _
      simp only [g]
      rw [genGcd_zmod_val hs hpos_nm, natCast_mul_pow_add_one_zmod (by omega : n - m + m = n)]
  set c : ℕ := b * p ^ (n - s - m)
  have hshift_g : ∀ x : ZMod (p ^ (n - m)),
      χ ((b * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) * g x =
        g (x + (c : ZMod (p ^ (n - m)))) := by
    intro x
    have hx_add : x + (c : ZMod (p ^ (n - m))) = ((x.val + c : ℕ) : ZMod (p ^ (n - m))) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    have hgcd_iff :
        Nat.genGcd s (x + (c : ZMod (p ^ (n - m)))).val (p ^ (n - m)) = 1 ↔
          Nat.genGcd s x.val (p ^ (n - m)) = 1 := by
      have hpos_nm : 1 ≤ p ^ (n - m) := Nat.one_le_pow (n - m) p hp.pos
      rw [hx_add, genGcd_zmod_val hs hpos_nm, genGcd_primePow_eq_one_iff hp hs hsnm,
        genGcd_primePow_eq_one_iff hp hs hsnm]
      have hps_c : p ^ s ∣ c := dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hs_nsm) b
      exact not_congr (Nat.dvd_add_left hps_c)
    simp only [g]
    by_cases hx : Nat.genGcd s x.val (p ^ (n - m)) = 1
    · have hx' : Nat.genGcd s (x + (c : ZMod (p ^ (n - m)))).val (p ^ (n - m)) = 1 :=
        hgcd_iff.mpr hx
      rw [ite_eq_left hx, ite_eq_left hx', ← map_mul χ]
      congr 1
      calc
        ((b * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) * ((x.val * p ^ m + 1 : ℕ) : ZMod (p ^ n))
          = (((x.val + c) * p ^ m + 1 : ℕ) : ZMod (p ^ n)) :=
            zmod_mul_shift_add_one (by omega) hm_lo (by omega : n - s - m + m = n - s)
        _ = (((x + (c : ZMod (p ^ (n - m)))).val * p ^ m + 1 : ℕ) : ZMod (p ^ n)) := by
            rw [hx_add]
            exact (natCast_mul_pow_add_one_zmod (by omega : n - m + m = n)).symm
    · have hx' : ¬ Nat.genGcd s (x + (c : ZMod (p ^ (n - m)))).val (p ^ (n - m)) = 1 :=
        mt hgcd_iff.mp hx
      rw [ite_eq_right hx, ite_eq_right hx', mul_zero]
  rw [hsum_g]
  exact sum_zmod_eq_zero_of_shift hχb hshift_g

/-- For a prime $p$, a primitive Dirichlet character $\chi$ modulo $p^n$, and multiples $m, n$
of $s \ge 1$ with $s \le m < n$, the shifted sum $\sum_{1 \le k \le p^{n-m},\,
(k, p^{n-m})_s = 1} \chi(k p^m + 1)$ equals $-1$ when $m = n - s$ and $0$ otherwise. -/
theorem lemma_l1 {s n m p : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hsn : s ∣ n) (hsm : s ∣ m)
    (hm_lo : s ≤ m) (hm_hi : m < n) (χ : DirichletCharacter ℂ (p ^ n)) (hχ : χ.IsPrimitive) :
    ∑ k ∈ (Finset.Icc 1 (p ^ (n - m))).filter (fun k ↦ Nat.genGcd s k (p ^ (n - m)) = 1),
      χ ((k * p ^ m + 1 : ℕ) : ZMod (p ^ n)) = if m = n - s then (-1 : ℂ) else 0 := by
  obtain ⟨q, hq⟩ := hsn
  obtain ⟨t, ht⟩ := hsm
  have hqt : t < q := Nat.lt_of_mul_lt_mul_left (a := s) (by omega)
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun ht0 ↦ by rw [ht, ht0, mul_zero] at hm_lo; omega
  have hns_ge : s ≤ n - s := by
    have hmul : s * q - s = s * (q - 1) := by rw [Nat.mul_sub_one]
    rw [hq, hmul]
    exact Nat.le_mul_of_pos_right s (by omega)
  let hne_n : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let hne_ns : NeZero (p ^ (n - s)) := ⟨pow_ne_zero (n - s) hp.ne_zero⟩
  have hnot_fac := not_factorsThrough_primePow_sub hp hs (by omega : s ≤ n) χ hχ
  obtain ⟨u', hu'_red, hu'_ne⟩ :=
    DirichletCharacter.exists_alt_unit_in_coset_with_char_separation
      (Nat.pow_dvd_pow p (Nat.sub_le n s)) hnot_fac 1
  have hχu' : χ (u' : ZMod (p ^ n)) ≠ 1 := by
    intro h1
    apply hu'_ne
    ext
    rw [MulChar.coe_toUnitHom, MulChar.coe_toUnitHom, Units.val_one, map_one, h1]
  set v := (u' : ZMod (p ^ n)).val
  set b := v / p ^ (n - s)
  have hv_mod : (v : ZMod (p ^ (n - s))) = 1 := by
    have h1 := congrArg Units.val hu'_red
    rwa [ZMod.unitsMap_val, map_one, Units.val_one,
      ← ZMod.natCast_zmod_val (u' : ZMod (p ^ n)),
      ZMod.cast_natCast (Nat.pow_dvd_pow p (Nat.sub_le n s))] at h1
  have hpns_gt : 1 < p ^ (n - s) := Nat.one_lt_pow (by omega) hp.one_lt
  have hv_mod_nat : v % p ^ (n - s) = 1 := by
    have hme : v ≡ 1 [MOD p ^ (n - s)] :=
      (ZMod.natCast_eq_natCast_iff v 1 (p ^ (n - s))).mp (by simpa using hv_mod)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hpns_gt] at hme
  have hv_eq : v = b * p ^ (n - s) + 1 := by
    have hdiv := Nat.div_add_mod v (p ^ (n - s))
    rw [hv_mod_nat, mul_comm] at hdiv
    exact hdiv.symm
  have hu'_eq : (u' : ZMod (p ^ n)) = ((b * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) := by
    rw [← hv_eq, ZMod.natCast_zmod_val]
  have hχb : χ ((b * p ^ (n - s) + 1 : ℕ) : ZMod (p ^ n)) ≠ 1 := hu'_eq ▸ hχu'
  split_ifs with hm_eq
  · exact lemma_l1_eq_sub hp hs hns_ge hm_eq χ hχb
  · exact lemma_l1_ne_sub hp hs ⟨q, hq⟩ ⟨t, ht⟩ hm_lo hm_hi hm_eq χ hχb

private lemma menonCharSum_primePow_eq_sum_Icc_sub_one {s a q p : ℕ} (hp : p.Prime)
    (hs : 1 ≤ s) (hq : 1 ≤ q) (ha : a = q * s) (χ : DirichletCharacter ℂ (p ^ a))
    (hχ : χ ≠ 1) :
    menonCharSum s (p ^ a) χ = ((p ^ a : ℂ) - 1) +
      ∑ m ∈ Finset.Ico 1 (p ^ a),
        ((Nat.genGcd s m (p ^ a) : ℂ) - 1) * χ ((m + 1 : ℕ) : ZMod (p ^ a)) := by
  have hsa : s ≤ a := ha ▸ Nat.le_mul_of_pos_left s hq
  have ha1 : 1 ≤ a := by omega
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  let hne_pa : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hsum_all :
      menonCharSum s (p ^ a) χ =
        ∑ k ∈ Finset.Icc 1 (p ^ a), (Nat.genGcd s (k - 1) (p ^ a) : ℂ) * χ k := by
    rw [menonCharSum_def]
    refine Finset.sum_filter_of_ne fun k _ hne ↦ ?_
    have hχk : χ (k : ZMod (p ^ a)) ≠ 0 := right_ne_zero_of_mul hne
    have hunit : IsUnit (k : ZMod (p ^ a)) :=
      (MulChar.apply_ne_zero_iff (χ := χ)).mp hχk
    have hcop : k.Coprime (p ^ a) := (ZMod.isUnit_iff_coprime k (p ^ a)).mp hunit
    rw [genGcd_primePow_eq_one_iff hp hs hsa]
    intro hps
    have hp_dvd_k : p ∣ k := (dvd_pow_self p (by omega : s ≠ 0)).trans hps
    have hp_dvd_pa : p ∣ p ^ a := dvd_pow_self p (by omega : a ≠ 0)
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_k hp_dvd_pa)
  have hsum_chi : ∑ k ∈ Finset.Icc 1 (p ^ a), χ k = 0 := by
    have hrange : ∑ k ∈ Finset.range (p ^ a), χ k = 0 :=
      DirichletCharacter.sum_range_eq_zero_of_ne_one χ hχ
    have h1 :
        ∑ k ∈ Finset.range (p ^ a), χ k = χ 0 + ∑ k ∈ Finset.Ico 1 (p ^ a), χ k := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpa_pos]
      simp only [Nat.cast_zero]
    have h2 :
        ∑ k ∈ Finset.Icc 1 (p ^ a), χ k =
          (∑ k ∈ Finset.Ico 1 (p ^ a), χ k) + χ ((p ^ a : ℕ) : ZMod (p ^ a)) := by
      change ∑ k ∈ Finset.Ico 1 (p ^ a + 1), χ k = _
      simpa only [Nat.succ_eq_add_one, zero_add] using
        Finset.sum_Ico_succ_top hpa_pos (fun k : ℕ ↦ χ (k : ZMod (p ^ a)))
    have hpa0 : χ ((p ^ a : ℕ) : ZMod (p ^ a)) = χ 0 := by rw [ZMod.natCast_self]
    rw [h2, hpa0, add_comm]
    rw [h1] at hrange
    exact hrange
  have hsum_sub :
      menonCharSum s (p ^ a) χ =
        ∑ k ∈ Finset.Icc 1 (p ^ a), ((Nat.genGcd s (k - 1) (p ^ a) : ℂ) - 1) * χ k := by
    rw [hsum_all]
    calc
      ∑ k ∈ Finset.Icc 1 (p ^ a), (Nat.genGcd s (k - 1) (p ^ a) : ℂ) * χ k
        = (∑ k ∈ Finset.Icc 1 (p ^ a), (Nat.genGcd s (k - 1) (p ^ a) : ℂ) * χ k) -
            ∑ k ∈ Finset.Icc 1 (p ^ a), χ k := by rw [hsum_chi, sub_zero]
      _ = ∑ k ∈ Finset.Icc 1 (p ^ a), ((Nat.genGcd s (k - 1) (p ^ a) : ℂ) - 1) * χ k := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  have h1 :
      ∑ k ∈ Finset.Icc 1 (p ^ a), ((Nat.genGcd s (k - 1) (p ^ a) : ℂ) - 1) * χ k =
        ((Nat.genGcd s 0 (p ^ a) : ℂ) - 1) * χ ((1 : ℕ) : ZMod (p ^ a)) +
          ∑ k ∈ Finset.Ico 2 (p ^ a + 1), ((Nat.genGcd s (k - 1) (p ^ a) : ℂ) - 1) * χ k := by
    change ∑ k ∈ Finset.Ico 1 (p ^ a + 1), _ = _
    exact Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p ^ a + 1) _
  have h0 : Nat.genGcd s 0 (p ^ a) = p ^ a := by
    have hpq : 1 ≤ p ^ q := Nat.one_le_pow q p hp.pos
    calc
      Nat.genGcd s 0 (p ^ a) = Nat.genGcd s 0 ((p ^ q) ^ s) := by rw [ha, pow_mul]
      _ = (p ^ q) ^ s := Nat.genGcd_self_pow_right hs hpq
      _ = p ^ a := by rw [← pow_mul, ← ha]
  have hshift_ico :
      ∑ k ∈ Finset.Ico 2 (p ^ a + 1), ((Nat.genGcd s (k - 1) (p ^ a) : ℂ) - 1) * χ k =
        ∑ m ∈ Finset.Ico 1 (p ^ a),
          ((Nat.genGcd s m (p ^ a) : ℂ) - 1) * χ ((m + 1 : ℕ) : ZMod (p ^ a)) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Ico] at hk₁ hk₂
      omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hkk : k - 1 + 1 = k := by omega
      rw [hkk]
  rw [hsum_sub, h1, h0, Nat.cast_one, map_one, mul_one, hshift_ico, Nat.cast_pow]

private lemma genGcd_mul_pow_primePow {s a q p t j : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (ha : a = q * s) (htq : t ≤ q) :
    Nat.genGcd s (j * p ^ (t * s)) (p ^ a) =
      p ^ (t * s) * Nat.genGcd s j (p ^ (a - t * s)) := by
  have hts_le : t * s ≤ a := ha ▸ Nat.mul_le_mul_right s htq
  have hpow_t : p ^ (t * s) = (p ^ t) ^ s := by rw [← pow_mul, mul_comm]
  have hpa_split : p ^ a = (p ^ t) ^ s * p ^ (a - t * s) := by
    rw [← hpow_t, ← pow_add, Nat.add_sub_cancel' hts_le]
  have hpt_pos : 1 ≤ p ^ t := Nat.one_le_pow t p hp.pos
  have hpat_ne : p ^ (a - t * s) ≠ 0 := pow_ne_zero _ hp.ne_zero
  calc
    Nat.genGcd s (j * p ^ (t * s)) (p ^ a)
      = Nat.genGcd s ((p ^ t) ^ s * j) ((p ^ t) ^ s * p ^ (a - t * s)) := by
        rw [mul_comm j (p ^ (t * s)), hpow_t, hpa_split]
    _ = (p ^ t) ^ s * Nat.genGcd s j (p ^ (a - t * s)) :=
        Nat.genGcd_mul_pow_left hs hpt_pos (Or.inr hpat_ne)
    _ = p ^ (t * s) * Nat.genGcd s j (p ^ (a - t * s)) := by rw [← hpow_t]

private lemma sum_Ico_genGcd_ne_one_eq_sum_sigma {s a q p : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (ha : a = q * s) (χ : DirichletCharacter ℂ (p ^ a)) :
    ∑ m ∈ (Finset.Ico 1 (p ^ a)).filter (fun m ↦ Nat.genGcd s m (p ^ a) ≠ 1),
        ((Nat.genGcd s m (p ^ a) : ℂ) - 1) * χ ((m + 1 : ℕ) : ZMod (p ^ a)) =
      ∑ x ∈ (Finset.Ico 1 q).sigma (fun t ↦
        (Finset.Icc 1 (p ^ (a - t * s))).filter (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1)),
        ((p ^ (x.1 * s) : ℂ) - 1) * χ ((x.2 * p ^ (x.1 * s) + 1 : ℕ) : ZMod (p ^ a)) := by
  have hpa_pos : 0 < p ^ a := pow_pos hp.pos a
  let S_sig := (Finset.Ico 1 q).sigma fun t ↦
    (Finset.Icc 1 (p ^ (a - t * s))).filter (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1)
  change _ = ∑ x ∈ S_sig,
    ((p ^ (x.1 * s) : ℂ) - 1) * χ ((x.2 * p ^ (x.1 * s) + 1 : ℕ) : ZMod (p ^ a))
  symm
  refine Finset.sum_bij (fun x _ ↦ x.2 * p ^ (x.1 * s)) ?_ ?_ ?_ ?_
  · rintro ⟨t, j⟩ hx
    simp only [S_sig, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨ht1, htq⟩, ⟨⟨hj1, hjle⟩, hgcd⟩⟩
    have hts_le : t * s ≤ a := ha ▸ Nat.mul_le_mul_right s htq.le
    have hsub_ge : s ≤ a - t * s := by
      have hle : (t + 1) * s ≤ q * s := Nat.mul_le_mul_right s htq
      have hexp : (t + 1) * s = t * s + s := by ring
      omega
    have hj_lt : j < p ^ (a - t * s) := by
      refine lt_of_le_of_ne hjle fun hjeq ↦ ?_
      rw [hjeq, genGcd_primePow_eq_one_iff hp hs hsub_ge] at hgcd
      exact hgcd (Nat.pow_dvd_pow p hsub_ge)
    have hprod_lt : j * p ^ (t * s) < p ^ a := by
      calc
        j * p ^ (t * s) < p ^ (a - t * s) * p ^ (t * s) :=
          Nat.mul_lt_mul_of_pos_right hj_lt (pow_pos hp.pos _)
        _ = p ^ a := by rw [← pow_add, Nat.sub_add_cancel hts_le]
    have hprod_ge : 1 ≤ j * p ^ (t * s) :=
      Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero))
    have hgcd_m : Nat.genGcd s (j * p ^ (t * s)) (p ^ a) = p ^ (t * s) := by
      rw [genGcd_mul_pow_primePow hp hs ha htq.le, hgcd, mul_one]
    have hne_one : Nat.genGcd s (j * p ^ (t * s)) (p ^ a) ≠ 1 := by
      rw [hgcd_m]
      have hlt1 : 1 < p ^ (t * s) := Nat.one_lt_pow (Nat.mul_pos ht1 hs).ne' hp.one_lt
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hprod_ge, hprod_lt⟩, hne_one⟩
  · rintro ⟨t₁, j₁⟩ hx₁ ⟨t₂, j₂⟩ hx₂ heq
    simp only [S_sig, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter] at hx₁ hx₂
    have h1 : Nat.genGcd s (j₁ * p ^ (t₁ * s)) (p ^ a) = p ^ (t₁ * s) := by
      rw [genGcd_mul_pow_primePow hp hs ha hx₁.1.2.le, hx₁.2.2, mul_one]
    have h2 : Nat.genGcd s (j₂ * p ^ (t₂ * s)) (p ^ a) = p ^ (t₂ * s) := by
      rw [genGcd_mul_pow_primePow hp hs ha hx₂.1.2.le, hx₂.2.2, mul_one]
    have hpow_eq : p ^ (t₁ * s) = p ^ (t₂ * s) := by rw [← h1, ← h2, heq]
    have hexp_eq : t₁ * s = t₂ * s := Nat.pow_right_injective hp.two_le hpow_eq
    have ht_eq : t₁ = t₂ := Nat.eq_of_mul_eq_mul_right hs hexp_eq
    subst ht_eq
    have hj_eq : j₁ = j₂ := Nat.mul_right_cancel (pow_pos hp.pos _) heq
    subst hj_eq
    rfl
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Ico] at hm
    rcases hm with ⟨⟨hm1, hmlt⟩, hne_one⟩
    obtain ⟨l, hl1, hl_eq⟩ := Nat.exists_pow_eq_genGcd hs (Or.inr hpa_pos.ne') (m := m)
    have hl_pow_dvd : l ^ s ∣ (p ^ q) ^ s := by
      rw [← pow_mul, ← ha, ← hl_eq]
      exact Nat.genGcd_dvd_right hs
    have hl_dvd : l ∣ p ^ q := (Nat.pow_dvd_pow_iff (by omega : s ≠ 0)).mp hl_pow_dvd
    obtain ⟨t, htq, rfl⟩ := (Nat.dvd_prime_pow hp).mp hl_dvd
    have hgcd_pts : Nat.genGcd s m (p ^ a) = p ^ (t * s) := by
      rw [hl_eq, ← pow_mul, mul_comm]
    have ht1 : 1 ≤ t := by
      by_contra ht0
      have htz : t = 0 := by omega
      rw [htz, zero_mul, pow_zero] at hgcd_pts
      exact hne_one hgcd_pts
    have hpts_dvd : p ^ (t * s) ∣ m := hgcd_pts ▸ Nat.genGcd_dvd_left hs
    have hpts_lt : p ^ (t * s) < p ^ a :=
      lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpts_dvd) hmlt
    have hts_lt : t * s < q * s :=
      ha ▸ (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpts_lt
    have htq_lt : t < q := Nat.lt_of_mul_lt_mul_right hts_lt
    obtain ⟨j, hj⟩ := hpts_dvd
    have hm_eq : m = j * p ^ (t * s) := by rw [hj, mul_comm]
    have hts_le : t * s ≤ a := ha ▸ Nat.mul_le_mul_right s htq
    have hj1 : 1 ≤ j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      rw [hm_eq, hjz, zero_mul] at hm1
      omega
    have hjle : j ≤ p ^ (a - t * s) := by
      have hmul_le : j * p ^ (t * s) ≤ p ^ (a - t * s) * p ^ (t * s) := by
        rw [← pow_add, Nat.sub_add_cancel hts_le, ← hm_eq]
        exact hmlt.le
      exact Nat.le_of_mul_le_mul_right hmul_le (pow_pos hp.pos _)
    have hjgcd : Nat.genGcd s j (p ^ (a - t * s)) = 1 := by
      have hmul_gcd := genGcd_mul_pow_primePow (j := j) hp hs ha htq_lt.le
      rw [← hm_eq, hgcd_pts] at hmul_gcd
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (hmul_gcd.symm.trans (mul_one _).symm)
    refine ⟨⟨t, j⟩, ?_, hm_eq.symm⟩
    simp only [S_sig, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨ht1, htq_lt⟩, ⟨⟨hj1, hjle⟩, hjgcd⟩⟩
  · rintro ⟨t, j⟩ hx
    simp only [S_sig, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter] at hx
    dsimp only
    rw [genGcd_mul_pow_primePow hp hs ha hx.1.2.le, hx.2.2, mul_one, Nat.cast_pow]

/-- Shift reduction for `menonCharSum` at a prime power $p^{qs}$ ($q \ge 1$, $s \ge 1$) and any
nonprincipal Dirichlet character $\chi$ modulo $p^{qs}$. -/
theorem menonCharSum_primePow_eq_sum_shifts {s a q p : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (hq : 1 ≤ q) (ha : a = q * s) (χ : DirichletCharacter ℂ (p ^ a)) (hχ : χ ≠ 1) :
    menonCharSum s (p ^ a) χ = ((p ^ a : ℂ) - 1) +
      ∑ t ∈ Finset.Ico 1 q, ((p ^ (t * s) : ℂ) - 1) *
        ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
          (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
          χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)) := by
  have hfilt_ne :
      ∑ m ∈ Finset.Ico 1 (p ^ a),
          ((Nat.genGcd s m (p ^ a) : ℂ) - 1) * χ ((m + 1 : ℕ) : ZMod (p ^ a)) =
        ∑ m ∈ (Finset.Ico 1 (p ^ a)).filter (fun m ↦ Nat.genGcd s m (p ^ a) ≠ 1),
          ((Nat.genGcd s m (p ^ a) : ℂ) - 1) * χ ((m + 1 : ℕ) : ZMod (p ^ a)) := by
    symm
    refine Finset.sum_filter_of_ne fun m _ hne hm1 ↦ hne ?_
    rw [hm1, Nat.cast_one, sub_self, zero_mul]
  let S_sig := (Finset.Ico 1 q).sigma fun t ↦
    (Finset.Icc 1 (p ^ (a - t * s))).filter (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1)
  have hsig_eq :
      ∑ x ∈ S_sig, ((p ^ (x.1 * s) : ℂ) - 1) * χ ((x.2 * p ^ (x.1 * s) + 1 : ℕ) : ZMod (p ^ a)) =
        ∑ t ∈ Finset.Ico 1 q, ((p ^ (t * s) : ℂ) - 1) *
          ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
            (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
            χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)) := by
    symm
    calc
      ∑ t ∈ Finset.Ico 1 q, ((p ^ (t * s) : ℂ) - 1) *
          ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
            (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
            χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a))
        = ∑ t ∈ Finset.Ico 1 q,
            ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
              (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
              ((p ^ (t * s) : ℂ) - 1) * χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)) :=
          Finset.sum_congr rfl fun t _ ↦ Finset.mul_sum _ _ _
      _ = ∑ x ∈ S_sig, ((p ^ (x.1 * s) : ℂ) - 1) *
            χ ((x.2 * p ^ (x.1 * s) + 1 : ℕ) : ZMod (p ^ a)) :=
          (Finset.sum_sigma (Finset.Ico 1 q)
            (fun t ↦ (Finset.Icc 1 (p ^ (a - t * s))).filter
              (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1))
            (fun x ↦ ((p ^ (x.1 * s) : ℂ) - 1) *
              χ ((x.2 * p ^ (x.1 * s) + 1 : ℕ) : ZMod (p ^ a)))).symm
  rw [menonCharSum_primePow_eq_sum_Icc_sub_one hp hs hq ha χ hχ, hfilt_ne,
    sum_Ico_genGcd_ne_one_eq_sum_sigma hp hs ha χ]
  exact congrArg (fun z ↦ ((p ^ a : ℂ) - 1) + z) hsig_eq

/-- For a prime $p$ and a primitive Dirichlet character $\chi$ modulo $p^{qs}$ ($q \ge 1$,
$s \ge 1$), the Menon character sum equals $\Phi_s(p^{qs})$. -/
theorem theorem_1_primePow {s a q p : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hq : 1 ≤ q)
    (ha : a = q * s) (χ : DirichletCharacter ℂ (p ^ a)) (hχ : χ.IsPrimitive) :
    menonCharSum s (p ^ a) χ = ArithmeticFunction.kleeTotient s (p ^ a) := by
  have hsa : s ≤ a := ha ▸ Nat.le_mul_of_pos_left s hq
  have ha1 : 1 ≤ a := by omega
  have hχ_ne : χ ≠ 1 :=
    chi_ne_one_of_conductor_eq_primePow hp ha1 χ ((DirichletCharacter.isPrimitive_def χ).mp hχ)
  rw [menonCharSum_primePow_eq_sum_shifts hp hs hq ha χ hχ_ne]
  have hsa_dvd : s ∣ a := ⟨q, mul_comm q s ▸ ha⟩
  have hinner : ∀ t ∈ Finset.Ico 1 q,
      ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
        (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
        χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)) =
        if t * s = a - s then (-1 : ℂ) else 0 := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    exact lemma_l1 hp hs hsa_dvd ⟨t, mul_comm t s⟩ (Nat.le_mul_of_pos_left s ht.1)
      (ha ▸ Nat.mul_lt_mul_of_pos_right ht.2 hs) χ hχ
  have hsum_t :
      ∑ t ∈ Finset.Ico 1 q, ((p ^ (t * s) : ℂ) - 1) *
          ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
            (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
            χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)) =
        1 - (p ^ (a - s) : ℂ) := by
    have hcongr :
        ∑ t ∈ Finset.Ico 1 q, ((p ^ (t * s) : ℂ) - 1) *
            ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
              (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
              χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)) =
          ∑ t ∈ Finset.Ico 1 q, if t = q - 1 then 1 - (p ^ (a - s) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hinner t ht]
      have hiff : t * s = a - s ↔ t = q - 1 := by
        rw [ha, ← Nat.sub_one_mul]
        exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hs h, fun h ↦ by rw [h]⟩
      simp only [hiff]
      split_ifs with htq
      · have hexp : (q - 1) * s = a - s := by rw [ha, Nat.sub_one_mul]
        rw [htq, hexp]
        ring
      · rw [mul_zero]
    rw [hcongr]
    rcases eq_or_lt_of_le hq with rfl | hq_lt
    · simp [ha]
    · have hmem : q - 1 ∈ Finset.Ico 1 q := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_ite_eq' (Finset.Ico 1 q) (q - 1) (fun _ ↦ 1 - (p ^ (a - s) : ℂ)),
        ite_eq_left hmem]
  have hle_pow : p ^ (a - s) ≤ p ^ a := Nat.pow_le_pow_right hp.pos (Nat.sub_le a s)
  rw [hsum_t, kleeTotient_primePow_of_le hp hs hsa, Nat.cast_sub hle_pow]
  push_cast
  ring

end PrimePowerLemmas

/-! ### General Prime-Power Conductor Lemmas -/

section ConductorLemmas

private lemma lemma_l3_lt {s n q l r m p : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hn : n = q * s)
    (hl : l = r * s) (hrq : r ≤ q) (hsm : s ∣ m) (hm_lo : s ≤ m) (hm_hi : m < n) (hml : m < l)
    (χ : DirichletCharacter ℂ (p ^ n)) (hcond : χ.conductor = p ^ l) :
    ∑ k ∈ (Finset.Icc 1 (p ^ (n - m))).filter (fun k ↦ Nat.genGcd s k (p ^ (n - m)) = 1),
      χ ((k * p ^ m + 1 : ℕ) : ZMod (p ^ n)) = if m = l - s then -(p ^ (n - l) : ℂ) else 0 := by
  have hln : l ≤ n := by rw [hl, hn]; exact Nat.mul_le_mul_right s hrq
  let ψ : DirichletCharacter ℂ (p ^ l) := hcond ▸ χ.primitiveCharacter
  have hψ_prim : ψ.IsPrimitive := by
    have aux : ∀ (c : ℕ) (hc : c = p ^ l) (φ : DirichletCharacter ℂ c),
        φ.IsPrimitive → (hc ▸ φ).IsPrimitive := by rintro c rfl φ h; exact h
    exact aux χ.conductor hcond χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  have hχ_eq_ψ : ∀ k : ℕ,
      χ ((k * p ^ m + 1 : ℕ) : ZMod (p ^ n)) = ψ ((k * p ^ m + 1 : ℕ) : ZMod (p ^ l)) := by
    intro k
    have hcop := isCoprime_mul_pow_add_one (n := n) (k := k) hp (by omega : 1 ≤ m)
    have hprim := χ.primitiveCharacter_apply_of_isCoprime hcop
    have aux : ∀ (c : ℕ) (hc : c = p ^ l) (φ : DirichletCharacter ℂ c),
        ((hc ▸ φ) ((k * p ^ m + 1 : ℕ) : ZMod (p ^ l))) =
          φ ((k * p ^ m + 1 : ℕ) : ZMod c) := by rintro c rfl φ; rfl
    rw [aux χ.conductor hcond χ.primitiveCharacter]
    simpa using hprim.symm
  let g : ℕ → ℂ := fun k ↦ ψ ((k * p ^ m + 1 : ℕ) : ZMod (p ^ l))
  have hcongr_ψ :
      ∑ k ∈ (Finset.Icc 1 (p ^ (n - m))).filter (fun k ↦ Nat.genGcd s k (p ^ (n - m)) = 1),
        χ ((k * p ^ m + 1 : ℕ) : ZMod (p ^ n)) =
        ∑ k ∈ (Finset.Icc 1 (p ^ (n - m))).filter (fun k ↦ Nat.genGcd s k (p ^ (n - m)) = 1),
          g k :=
    Finset.sum_congr rfl fun k _ ↦ hχ_eq_ψ k
  have hg_per : ∀ a b : ℕ, (a : ZMod (p ^ (l - m))) = (b : ZMod (p ^ (l - m))) → g a = g b := by
    intro a b hab
    have hdvd : ((p ^ (l - m) : ℕ) : ℤ) ∣ (b : ℤ) - a :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (a : ℤ) (b : ℤ) (p ^ (l - m))).mp (by simpa using hab)
    have hdvd_pow : ((p ^ l : ℕ) : ℤ) ∣
        ((b * p ^ m + 1 : ℕ) : ℤ) - ((a * p ^ m + 1 : ℕ) : ℤ) := by
      have hsub : ((b * p ^ m + 1 : ℕ) : ℤ) - ((a * p ^ m + 1 : ℕ) : ℤ) =
          ((b : ℤ) - a) * (p ^ m : ℤ) := by push_cast; ring
      have hpow : ((p ^ l : ℕ) : ℤ) = ((p ^ (l - m) : ℕ) : ℤ) * (p ^ m : ℤ) := by
        norm_cast
        rw [← pow_add, Nat.sub_add_cancel hml.le]
      rw [hsub, hpow]
      exact mul_dvd_mul_right hdvd (p ^ m : ℤ)
    have hcast_int :
        (((a * p ^ m + 1 : ℕ) : ℤ) : ZMod (p ^ l)) =
          (((b * p ^ m + 1 : ℕ) : ℤ) : ZMod (p ^ l)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (p ^ l)).mpr hdvd_pow
    have hcast : ((a * p ^ m + 1 : ℕ) : ZMod (p ^ l)) = ((b * p ^ m + 1 : ℕ) : ZMod (p ^ l)) := by
      simpa using hcast_int
    simp only [g, hcast]
  obtain ⟨t, ht⟩ := hsm
  have hlt_rt : t < r := by
    rw [hl, ht, mul_comm r s] at hml
    exact Nat.lt_of_mul_lt_mul_left hml
  have htq : t < q := by
    rw [hn, ht, mul_comm q s] at hm_hi
    exact Nat.lt_of_mul_lt_mul_left hm_hi
  have hs_le_lm : s ≤ l - m := by
    have : l - m = s * (r - t) := by rw [hl, ht, mul_comm r s, ← Nat.mul_sub]
    rw [this]
    exact Nat.le_mul_of_pos_right s (by omega)
  have hsnm : s ≤ n - m := by
    have : n - m = s * (q - t) := by rw [hn, ht, mul_comm q s, ← Nat.mul_sub]
    rw [this]
    exact Nat.le_mul_of_pos_right s (by omega)
  have hpow_lm : ∃ u : ℕ, p ^ (l - m) = u ^ s :=
    ⟨p ^ (r - t), by rw [← pow_mul, mul_comm (r - t) s, hl, ht, mul_comm r s, ← Nat.mul_sub]⟩
  have hpart := sum_filter_genGcd_eq_mul_sum_of_pow_dvd hs
    (Nat.one_le_pow (n - m) p hp.pos) (pow_pos hp.pos (l - m))
    (Nat.pow_dvd_pow p (by omega : l - m ≤ n - m)) hpow_lm hg_per
  have hratio :
      ArithmeticFunction.kleeTotient s (p ^ (n - m)) /
          ArithmeticFunction.kleeTotient s (p ^ (l - m)) = p ^ (n - l) := by
    rw [kleeTotient_primePow_of_le hp hs hsnm, kleeTotient_primePow_of_le hp hs hs_le_lm]
    have hmul :
        p ^ (n - m) - p ^ (n - m - s) = p ^ (n - l) * (p ^ (l - m) - p ^ (l - m - s)) := by
      rw [Nat.mul_sub, ← pow_add, ← pow_add]
      have he1 : n - l + (l - m) = n - m := by omega
      have he2 : n - l + (l - m - s) = n - m - s := by omega
      rw [he1, he2]
    have hpos_den : 0 < p ^ (l - m) - p ^ (l - m - s) := by
      have hlt : p ^ (l - m - s) < p ^ (l - m) := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    rw [hmul, Nat.mul_div_left _ hpos_den]
  have hl1 := lemma_l1 hp hs ⟨r, mul_comm r s ▸ hl⟩ ⟨t, ht⟩ hm_lo hml ψ hψ_prim
  rw [hcongr_ψ, hpart, hratio, nsmul_eq_mul]
  dsimp only [g]
  rw [hl1]
  split_ifs
  · push_cast; ring
  · rw [mul_zero]

/-- For a prime $p$, a Dirichlet character $\chi$ modulo $p^n$ ($n = qs$) of conductor $p^l$
($l = rs$, $1 \le r \le q$), and a multiple $m$ of $s$ with $s \le m < n$, the shifted sum
$\sum_{1 \le k \le p^{n-m},\, (k, p^{n-m})_s = 1} \chi(k p^m + 1)$ equals $\Phi_s(p^{n-m})$ if
$l \le m$, $-p^{n-l}$ if $m = l - s$, and $0$ if $s \le m < l - s$. -/
theorem lemma_l3 {s n q l r m p : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hn : n = q * s)
    (hl : l = r * s) (hr1 : 1 ≤ r) (hrq : r ≤ q) (hsm : s ∣ m) (hm_lo : s ≤ m)
    (hm_hi : m < n) (χ : DirichletCharacter ℂ (p ^ n)) (hcond : χ.conductor = p ^ l) :
    ∑ k ∈ (Finset.Icc 1 (p ^ (n - m))).filter (fun k ↦ Nat.genGcd s k (p ^ (n - m)) = 1),
      χ ((k * p ^ m + 1 : ℕ) : ZMod (p ^ n)) =
      if l ≤ m then (ArithmeticFunction.kleeTotient s (p ^ (n - m)) : ℂ)
      else if m = l - s then -(p ^ (n - l) : ℂ)
      else 0 := by
  have hs0 : s ≠ 0 := by omega
  by_cases hlm : l ≤ m
  · have hl_ge : s ≤ l := hl ▸ Nat.le_mul_of_pos_left s hr1
    have hχ_one : ∀ k : ℕ, χ ((k * p ^ m + 1 : ℕ) : ZMod (p ^ n)) = 1 := by
      intro k
      have hcop := isCoprime_mul_pow_add_one (n := n) (k := k) hp
        (Nat.le_trans hs (Nat.le_trans hl_ge hlm))
      have hmod : ((k * p ^ m + 1 : ℕ) : ℤ) ≡ 1 [ZMOD (p ^ l : ℕ)] := by
        have hdvd : (p ^ l : ℤ) ∣ (k * p ^ m : ℕ) := by
          norm_cast
          exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hlm) k
        rw [Int.ModEq, Nat.cast_add, Nat.cast_one]
        obtain ⟨c, hc⟩ := hdvd
        push_cast at hc ⊢
        rw [hc, add_comm, Int.add_mul_emod_self_left]
      simpa using DirichletCharacter.apply_eq_one_of_conductor_dvd χ (dvd_of_eq hcond) hcop hmod
    rw [ite_eq_left hlm, Finset.sum_congr rfl fun k _ ↦ hχ_one k, Finset.sum_const, nsmul_eq_mul,
      mul_one, ArithmeticFunction.kleeTotient_apply, ite_eq_right hs0]
  · rw [ite_eq_right hlm]
    exact lemma_l3_lt hp hs hn hl hrq hsm hm_lo hm_hi (Nat.lt_of_not_ge hlm) χ hcond

/-- For a prime $p$ and a Dirichlet character $\chi$ modulo $p^a$ ($a = qs$) with conductor
$p^{rs}$ ($1 \le r \le q$), the Menon character sum equals $(q - r + 1)\,\Phi_s(p^a)$. -/
theorem lemma_l4 {s a q r p : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (ha : a = q * s)
    (hr1 : 1 ≤ r) (hrq : r ≤ q) (χ : DirichletCharacter ℂ (p ^ a))
    (hcond : χ.conductor = p ^ (r * s)) :
    menonCharSum s (p ^ a) χ =
      ((q - r + 1 : ℕ) : ℂ) * ArithmeticFunction.kleeTotient s (p ^ a) := by
  have hq1 : 1 ≤ q := le_trans hr1 hrq
  have hsa : s ≤ a := ha ▸ Nat.le_mul_of_pos_left s hq1
  have hle_pow : p ^ (a - s) ≤ p ^ a := Nat.pow_le_pow_right hp.pos (Nat.sub_le a s)
  have hklee_cast :
      (ArithmeticFunction.kleeTotient s (p ^ a) : ℂ) = (p ^ a : ℂ) - (p ^ (a - s) : ℂ) := by
    rw [kleeTotient_primePow_of_le hp hs hsa, Nat.cast_sub hle_pow]
    push_cast
    rfl
  rcases eq_or_lt_of_le hrq with rfl | hrq_lt
  · have hprim : χ.IsPrimitive := (DirichletCharacter.isPrimitive_def χ).mpr (ha ▸ hcond)
    rw [theorem_1_primePow hp hs hr1 ha χ hprim, Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  · have hrs1 : 1 ≤ r * s := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have hχ_ne : χ ≠ 1 := chi_ne_one_of_conductor_eq_primePow hp hrs1 χ hcond
    rw [menonCharSum_primePow_eq_sum_shifts hp hs hq1 ha χ hχ_ne]
    have hl3 : ∀ t ∈ Finset.Ico 1 q,
        ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
          (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
          χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)) =
          if r ≤ t then (ArithmeticFunction.kleeTotient s (p ^ (a - t * s)) : ℂ)
          else if t = r - 1 then -(p ^ (a - r * s) : ℂ)
          else 0 := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      have hres := lemma_l3 hp hs ha rfl hr1 hrq ⟨t, mul_comm t s⟩
        (Nat.le_mul_of_pos_left s ht.1) (ha ▸ Nat.mul_lt_mul_of_pos_right ht.2 hs) χ hcond
      have hiff1 : r * s ≤ t * s ↔ r ≤ t := Nat.mul_le_mul_right_iff (by omega : 0 < s)
      have hiff2 : t * s = r * s - s ↔ t = r - 1 := by
        rw [← Nat.sub_one_mul]
        exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hs h, fun h ↦ by rw [h]⟩
      rw [hres]
      simp only [hiff1, hiff2]
    have hsum_cast : ((q - r + 1 : ℕ) : ℂ) = 1 + ((q - r : ℕ) : ℂ) := by
      push_cast [hrq]
      ring
    rw [hklee_cast, hsum_cast]
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · have hcongr :
          ∑ t ∈ Finset.Ico 1 q, ((p ^ (t * s) : ℂ) - 1) *
              ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
                (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
                χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)) =
            ∑ t ∈ Finset.Ico 1 q, ((p ^ (t * s) : ℂ) - 1) *
              (ArithmeticFunction.kleeTotient s (p ^ (a - t * s)) : ℂ) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [hl3 t ht, ite_eq_left (Finset.mem_Ico.mp ht).1]
      rw [hcongr, sum_Ico_pow_sub_one_mul_kleeTotient hp hs ha hrq, one_mul]
      ring
    · have h1r : 1 ≤ r - 1 := by omega
      have hrq' : r - 1 ≤ q := by omega
      have hsplit1 :
          ∑ t ∈ Finset.Ico 1 q, ((p ^ (t * s) : ℂ) - 1) *
              ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
                (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
                χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)) =
            (∑ t ∈ Finset.Ico 1 (r - 1), ((p ^ (t * s) : ℂ) - 1) *
              ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
                (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
                χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a))) +
              ∑ t ∈ Finset.Ico (r - 1) q, ((p ^ (t * s) : ℂ) - 1) *
                ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
                  (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
                  χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)) :=
        (Finset.sum_Ico_consecutive _ h1r hrq').symm
      have hlow :
          ∑ t ∈ Finset.Ico 1 (r - 1), ((p ^ (t * s) : ℂ) - 1) *
              ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
                (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
                χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have hlt_r1 : t < r - 1 := (Finset.mem_Ico.mp ht).2
        have htq : t < q := by omega
        rw [hl3 t (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, htq⟩),
          ite_eq_right (by omega : ¬ r ≤ t), ite_eq_right (by omega : t ≠ r - 1), mul_zero]
      have hsplit2 :
          ∑ t ∈ Finset.Ico (r - 1) q, ((p ^ (t * s) : ℂ) - 1) *
              ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
                (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
                χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)) =
            ((p ^ ((r - 1) * s) : ℂ) - 1) * (-(p ^ (a - r * s) : ℂ)) +
              ∑ t ∈ Finset.Ico r q, ((p ^ (t * s) : ℂ) - 1) *
                (ArithmeticFunction.kleeTotient s (p ^ (a - t * s)) : ℂ) := by
        have hbot := Finset.sum_eq_sum_Ico_succ_bot (by omega : r - 1 < q) (fun t ↦
          ((p ^ (t * s) : ℂ) - 1) *
            ∑ j ∈ (Finset.Icc 1 (p ^ (a - t * s))).filter
              (fun j ↦ Nat.genGcd s j (p ^ (a - t * s)) = 1),
              χ ((j * p ^ (t * s) + 1 : ℕ) : ZMod (p ^ a)))
        have hr1_succ : r - 1 + 1 = r := by omega
        rw [hbot, hr1_succ, hl3 (r - 1) (Finset.mem_Ico.mpr ⟨h1r, by omega⟩),
          ite_eq_right (by omega : ¬ r ≤ r - 1), ite_eq_left rfl]
        congr 1
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hrt : r ≤ t := (Finset.mem_Ico.mp ht).1
        have ht_mem : t ∈ Finset.Ico 1 q :=
          Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp ht).2⟩
        rw [hl3 t ht_mem, ite_eq_left hrt]
      have hpow_mid : (p ^ ((r - 1) * s) : ℂ) * (p ^ (a - r * s) : ℂ) = (p ^ (a - s) : ℂ) := by
        have hrs_le : r * s ≤ a := ha ▸ Nat.mul_le_mul_right s hrq
        have hs_rs : s ≤ r * s := Nat.le_mul_of_pos_left s hr1
        have hmul_sub : (r - 1) * s = r * s - s := Nat.sub_one_mul r s
        have hexp : (r - 1) * s + (a - r * s) = a - s := by omega
        rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← pow_add, hexp, Nat.cast_pow]
      rw [hsplit1, hlow, zero_add, hsplit2, sum_Ico_pow_sub_one_mul_kleeTotient hp hs ha hrq]
      calc
        ((p ^ a : ℂ) - 1) + (((p ^ ((r - 1) * s) : ℂ) - 1) * (-(p ^ (a - r * s) : ℂ)) +
            (((q - r : ℕ) : ℂ) * ((p ^ a : ℂ) - (p ^ (a - s) : ℂ)) +
              (1 - (p ^ (a - r * s) : ℂ))))
          = ((p ^ a : ℂ) - 1) +
              ((-( (p ^ ((r - 1) * s) : ℂ) * (p ^ (a - r * s) : ℂ) ) + (p ^ (a - r * s) : ℂ)) +
                (((q - r : ℕ) : ℂ) * ((p ^ a : ℂ) - (p ^ (a - s) : ℂ)) +
                  (1 - (p ^ (a - r * s) : ℂ)))) := by ring
        _ = ((p ^ a : ℂ) - 1) + (-(p ^ (a - s) : ℂ) + (p ^ (a - r * s) : ℂ) +
              (((q - r : ℕ) : ℂ) * ((p ^ a : ℂ) - (p ^ (a - s) : ℂ)) +
                (1 - (p ^ (a - r * s) : ℂ)))) := by rw [hpow_mid]
        _ = (1 + ((q - r : ℕ) : ℂ)) * ((p ^ a : ℂ) - (p ^ (a - s) : ℂ)) := by ring

end ConductorLemmas

end Papers.arxiv_2005_12509
