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
public import Papers.arxiv_2002_07095.CarmichaelNumbers
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Naccache-Stern Knapsack Cryptosystem and Birthday Attack

Formalizes Sections 4.1–4.2 of K. A. Draziotis, V. Martidis, and S. Tiganourias,
*Product Subset Problem : Applications to number theory and cryptography* (`arXiv:2002.07095v3`,
`product_subset_5.tex`, lines 368–435):

1. **Key generation, safe primes, and modulus bound (Section 4.1, lines 372–388, Eq. (4.1))**:
   `IsSafePrime`, `IsValidNskModulus`, `exists_greatest_validNskModulus`, `nskSecretInv`,
   `nskPubKeyUnit`, `nskPubKeyUnit_pow_s`, and `nskPubKeyUnit_unique`.
2. **Message space, binary expansion, encryption, and decryption (Section 4.1, lines 378–395)**:
   `msgOfBinaryVec`, `binaryVecOfMsg`, `msgHammingWeight`, `nskEncrypt`, `nskDecrypt`
   (matching line 394 in `ℚ` via `nskDecrypt_cast_rat`), `nskDecrypt_nskEncrypt`, and
   `nskEncrypt_injective`.
3. **Birthday attack (Section 4.2, Algorithm 3) and reductions (lines 400–435)**:
   `alg3_nsk_attack_sound`, `alg3_nsk_attack_complete`, Section 4.2.1 complement reduction
   (`complementMsg`, `nskComplementCiphertext`, `nskDecrypt_nskComplementCiphertext`,
   `msgHammingWeight_complementMsg_lt`), and Section 4.2.2 known-bits reduction
   (`knownBitsCiphertext`, `reducedTargetCiphertext`, `residualHammingWeight`,
   `known_bits_reduction_iff`, `alg3_known_bits_attack_sound`).
4. **Concrete witness (`p = 7, n = 1, s = 5`)**: `nsk_concrete_witness_7`.

## Main declarations

- `Papers.arxiv_2002_07095.IsSafePrime`, `Papers.arxiv_2002_07095.IsValidNskModulus`,
  `Papers.arxiv_2002_07095.exists_greatest_validNskModulus`.
- `Papers.arxiv_2002_07095.nskSecretInv`, `Papers.arxiv_2002_07095.nskPubKeyUnit`,
  `Papers.arxiv_2002_07095.nskPubKeyUnit_pow_s`,
  `Papers.arxiv_2002_07095.nskPubKeyUnit_unique`.
- `Papers.arxiv_2002_07095.msgOfBinaryVec`, `Papers.arxiv_2002_07095.binaryVecOfMsg`,
  `Papers.arxiv_2002_07095.msgHammingWeight`, `Papers.arxiv_2002_07095.nskEncrypt`,
  `Papers.arxiv_2002_07095.nskDecrypt`, `Papers.arxiv_2002_07095.nskDecrypt_cast_rat`,
  `Papers.arxiv_2002_07095.nskDecrypt_nskEncrypt`,
  `Papers.arxiv_2002_07095.nskEncrypt_injective`.
- `Papers.arxiv_2002_07095.alg3_nsk_attack_sound`,
  `Papers.arxiv_2002_07095.alg3_nsk_attack_complete`,
  `Papers.arxiv_2002_07095.complementMsg`, `Papers.arxiv_2002_07095.nskComplementCiphertext`,
  `Papers.arxiv_2002_07095.nskDecrypt_nskComplementCiphertext`,
  `Papers.arxiv_2002_07095.knownBitsCiphertext`,
  `Papers.arxiv_2002_07095.reducedTargetCiphertext`,
  `Papers.arxiv_2002_07095.residualHammingWeight`,
  `Papers.arxiv_2002_07095.known_bits_reduction_iff`,
  `Papers.arxiv_2002_07095.alg3_known_bits_attack_sound`,
  `Papers.arxiv_2002_07095.nsk_concrete_witness_7`.

## Source correspondence

- `product_subset_5.tex` (`arXiv:2002.07095v3`), Sections 4.1–4.2:
  - Section 4.1, lines 372–388 (Key Generation, Eq. (4.1)): `IsSafePrime`, `IsValidNskModulus`,
    `exists_greatest_validNskModulus`, `nskSecretInv`, `nskPubKeyUnit`, `nskPubKeyUnit_pow_s`,
    `nskPubKeyUnit_unique`.
  - Section 4.1, lines 378–395 (Encryption & Decryption): `msgOfBinaryVec`, `binaryVecOfMsg`,
    `msgHammingWeight`, `nskEncrypt`, `nskDecrypt`, `nskDecrypt_cast_rat`,
    `nskDecrypt_nskEncrypt`, `nskEncrypt_injective`.
  - Section 4.2, lines 400–418 (Eq. (4.2), Algorithm 3): `alg3_nsk_attack_sound`,
    `alg3_nsk_attack_complete`.
  - Section 4.2.1, lines 420–432 (Lemma 4.1): `complementMsg`, `nskComplementCiphertext`,
    `nskDecrypt_nskComplementCiphertext`, `msgHammingWeight_complementMsg_lt`,
    `nskTopBitComplementCiphertext`, `nskDecrypt_nskTopBitComplementCiphertext_of_topBit`,
    `section4_topBit_formula_counterexample`.
  - Section 4.2.2, lines 433–435 (Known Bits): `knownBitsCiphertext`,
    `reducedTargetCiphertext`, `residualHammingWeight`, `known_bits_reduction_iff`,
    `alg3_known_bits_attack_sound`.

## Formalization notes

- See `README.md` (`## Formalization Notes`) for Section 4.2.1 (Lemma 4.1, lines 422–432): the
  top-bit formula `c' = c⁻¹ * u_n^2 * ∏_{i < n} u_i` holds for `2 ^ n ≤ m < 2 ^ (n + 1)`
  (`nskDecrypt_nskTopBitComplementCiphertext_of_topBit`), whereas the symmetric complement
  `c'' = c⁻¹ * ∏_{i ≤ n} u_i` (`nskComplementCiphertext`) yields `2 ^ (n + 1) - 1 - m` of weight
  `n + 1 - H_m` for every `m < 2 ^ (n + 1)`.
-/

@[expose] public section

namespace Papers.arxiv_2002_07095

open Finset

/-! ### 1. Safe Primes and NSK Modulus Bound -/

/-- A natural number `p` is a safe prime if `p` is prime and `p = 2 * q + 1` for some prime `q`. -/
def IsSafePrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p = 2 * q + 1

theorem isSafePrime_def (p : ℕ) :
    IsSafePrime p = (p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p = 2 * q + 1) := rfl

@[simp, grind =]
theorem isSafePrime_iff (p : ℕ) :
    IsSafePrime p ↔ p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p = 2 * q + 1 := Iff.rfl

theorem IsSafePrime.prime {p : ℕ} (h : IsSafePrime p) : p.Prime := h.1

theorem IsSafePrime.five_le {p : ℕ} (h : IsSafePrime p) : 5 ≤ p := by
  rcases h with ⟨_, q, hq, rfl⟩
  have := hq.two_le; omega

/-- `7 = 2 * 3 + 1` is a safe prime. -/
theorem isSafePrime_seven : IsSafePrime 7 := ⟨by decide, 3, by decide, rfl⟩

/-- Validity of NSK parameters `(p, n)`: `p` is prime and exceeds the primorial
`∏ i ∈ Finset.range (n + 1), nthPrime i` (Eq. (4.1), lines 374–376). -/
def IsValidNskModulus (p n : ℕ) : Prop :=
  p.Prime ∧ ∏ i ∈ Finset.range (n + 1), nthPrime i < p

theorem isValidNskModulus_def (p n : ℕ) :
    IsValidNskModulus p n = (p.Prime ∧ ∏ i ∈ Finset.range (n + 1), nthPrime i < p) := rfl

@[simp, grind =]
theorem isValidNskModulus_iff (p n : ℕ) :
    IsValidNskModulus p n ↔ p.Prime ∧ ∏ i ∈ Finset.range (n + 1), nthPrime i < p := Iff.rfl

theorem IsValidNskModulus.prime {p n : ℕ} (h : IsValidNskModulus p n) : p.Prime := h.1

theorem IsValidNskModulus.prod_lt {p n : ℕ} (h : IsValidNskModulus p n) :
    ∏ i ∈ Finset.range (n + 1), nthPrime i < p := h.2

theorem IsValidNskModulus.neZero {p n : ℕ} (h : IsValidNskModulus p n) : NeZero p := ⟨h.1.ne_zero⟩

/-- Every prime `nthPrime i` with `i ≤ n` is strictly less than a valid NSK modulus `p`. -/
theorem IsValidNskModulus.nthPrime_lt {p n : ℕ} (h : IsValidNskModulus p n) {i : ℕ}
    (hi : i ≤ n) : nthPrime i < p := by
  have hdvd : nthPrime i ∣ ∏ j ∈ Finset.range (n + 1), nthPrime j :=
    Finset.dvd_prod_of_mem nthPrime (Finset.mem_range.mpr (by omega))
  have hpos : 0 < ∏ j ∈ Finset.range (n + 1), nthPrime j :=
    Finset.prod_pos fun j _ ↦ (nthPrime_prime j).pos
  exact lt_of_le_of_lt (Nat.le_of_dvd hpos hdvd) h.2

/-- Every prime `nthPrime i` with `i ≤ n` is coprime to a valid NSK modulus `p`. -/
theorem IsValidNskModulus.coprime_nthPrime {p n : ℕ} (h : IsValidNskModulus p n) {i : ℕ}
    (hi : i ≤ n) : Nat.Coprime (nthPrime i) p := by
  refine (Nat.coprime_primes (nthPrime_prime i) h.1).mpr ?_
  have hlt := h.nthPrime_lt hi; omega

/-- For every prime `p ≥ 3`, there exists a greatest natural number `n` satisfying
`IsValidNskModulus p n`. -/
theorem exists_greatest_validNskModulus {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ n : ℕ, IsValidNskModulus p n ∧ ∀ m : ℕ, IsValidNskModulus p m → m ≤ n := by
  classical
  have hbound : ∀ m : ℕ, IsValidNskModulus p m → m < p := by
    intro m hm
    have hpow : 2 ^ (m + 1) ≤ ∏ i ∈ Finset.range (m + 1), nthPrime i := by
      calc 2 ^ (m + 1) = ∏ _ ∈ Finset.range (m + 1), 2 := by simp
        _ ≤ ∏ i ∈ Finset.range (m + 1), nthPrime i :=
          Finset.prod_le_prod fun i _ ↦ (nthPrime_prime i).two_le
    have hm_lt : m < 2 ^ (m + 1) := lt_trans (Nat.lt_succ_self m) Nat.lt_two_pow_self
    have hp_gt := hm.2; omega
  let S : Finset ℕ := (Finset.range p).filter (fun m ↦ IsValidNskModulus p m)
  have h0_mem : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, ?_⟩
    rw [Finset.prod_range_one, nthPrime_zero]; omega
  have hSne : S.Nonempty := ⟨0, h0_mem⟩
  refine ⟨S.max' hSne, (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2, fun m hm ↦ ?_⟩
  exact Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbound m hm), hm⟩)

/-! ### 2. NSK Key Generation (`s`-th Roots Modulo `p`) -/

/-- Secret decryption exponent `d = s⁻¹ mod (p - 1)` in `{0, ..., p - 2}` for
`Nat.Coprime s (p - 1)`. -/
def nskSecretInv (p s : ℕ) (hp : p.Prime) (hs : Nat.Coprime s (p - 1)) : ℕ :=
  have : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  ((ZMod.unitOfCoprime s hs : (ZMod (p - 1))ˣ)⁻¹ : (ZMod (p - 1))ˣ).val.val

theorem nskSecretInv_def (p s : ℕ) (hp : p.Prime) (hs : Nat.Coprime s (p - 1)) :
    nskSecretInv p s hp hs =
      have : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
      ((ZMod.unitOfCoprime s hs : (ZMod (p - 1))ˣ)⁻¹ : (ZMod (p - 1))ˣ).val.val := rfl

/-- `nskSecretInv p s hp hs` is strictly less than `p - 1`. -/
theorem nskSecretInv_lt (p s : ℕ) (hp : p.Prime) (hs : Nat.Coprime s (p - 1)) :
    nskSecretInv p s hp hs < p - 1 := by
  have : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  exact ZMod.val_lt _

/-- Modular inverse property `s * nskSecretInv p s hp hs ≡ 1 [MOD (p - 1)]`. -/
theorem nskSecretInv_mul_modEq (p s : ℕ) (hp : p.Prime) (hs : Nat.Coprime s (p - 1)) :
    s * nskSecretInv p s hp hs ≡ 1 [MOD (p - 1)] := by
  have : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  rw [← ZMod.natCast_eq_natCast_iff]; push_cast; dsimp only [nskSecretInv]
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime s hs, ← Units.val_mul, mul_inv_cancel,
    Units.val_one]

private lemma zmod_units_pow_secretInv {p s : ℕ} (hp : p.Prime) (hs : Nat.Coprime s (p - 1))
    (x : (ZMod p)ˣ) : x ^ (s * nskSecretInv p s hp hs) = x := by
  have : Fact p.Prime := ⟨hp⟩
  have hfermat : x ^ (p - 1) = 1 := by rw [← ZMod.card_units p]; exact pow_card_eq_one
  rcases eq_or_ne p 2 with hp2 | hpne2
  · have hx1 : x = 1 := by simpa [hp2] using hfermat
    rw [hx1, one_pow]
  · have hm_gt : 1 < p - 1 := by have := hp.two_le; omega
    have hcong := nskSecretInv_mul_modEq p s hp hs
    have hmod_eq : (s * nskSecretInv p s hp hs) % (p - 1) = 1 := by
      change (s * nskSecretInv p s hp hs) % (p - 1) = 1 % (p - 1) at hcong
      rwa [Nat.mod_eq_of_lt hm_gt] at hcong
    have hsd : s * nskSecretInv p s hp hs =
        1 + (p - 1) * ((s * nskSecretInv p s hp hs) / (p - 1)) := by
      have hdm := Nat.div_add_mod (s * nskSecretInv p s hp hs) (p - 1); omega
    rw [hsd, pow_add, pow_one, pow_mul, hfermat, one_pow, mul_one]

/-- Public-key unit
$u_i = \sqrt[s]{p_i} \bmod p = p_i^{s^{-1} \bmod (p-1)} \in (\mathbb{Z}/p\mathbb{Z})^\times$. -/
noncomputable def nskPubKeyUnit {p n : ℕ} (hmod : IsValidNskModulus p n) (s : ℕ)
    (hs : Nat.Coprime s (p - 1)) (i : Fin (n + 1)) : (ZMod p)ˣ :=
  (ZMod.unitOfCoprime (nthPrime i.1) (hmod.coprime_nthPrime (Nat.le_of_lt_succ i.2))) ^
    nskSecretInv p s hmod.1 hs

theorem nskPubKeyUnit_def {p n : ℕ} (hmod : IsValidNskModulus p n) (s : ℕ)
    (hs : Nat.Coprime s (p - 1)) (i : Fin (n + 1)) :
    nskPubKeyUnit hmod s hs i =
      (ZMod.unitOfCoprime (nthPrime i.1) (hmod.coprime_nthPrime (Nat.le_of_lt_succ i.2))) ^
        nskSecretInv p s hmod.1 hs := rfl

/-- Raising `nskPubKeyUnit hmod s hs i` to the `s`-th power recovers `p_i` in `(ZMod p)ˣ`. -/
theorem nskPubKeyUnit_pow_s {p n : ℕ} (hmod : IsValidNskModulus p n) (s : ℕ)
    (hs : Nat.Coprime s (p - 1)) (i : Fin (n + 1)) :
    (nskPubKeyUnit hmod s hs i) ^ s =
      ZMod.unitOfCoprime (nthPrime i.1) (hmod.coprime_nthPrime (Nat.le_of_lt_succ i.2)) := by
  rw [nskPubKeyUnit_def, ← pow_mul, mul_comm]
  exact zmod_units_pow_secretInv hmod.1 hs _

/-- Uniqueness of `s`-th roots in `(ZMod p)ˣ`: any `x` with `x ^ s = p_i` equals
`nskPubKeyUnit hmod s hs i`. -/
theorem nskPubKeyUnit_unique {p n : ℕ} (hmod : IsValidNskModulus p n) (s : ℕ)
    (hs : Nat.Coprime s (p - 1)) (i : Fin (n + 1)) (x : (ZMod p)ˣ)
    (hx : x ^ s =
      ZMod.unitOfCoprime (nthPrime i.1) (hmod.coprime_nthPrime (Nat.le_of_lt_succ i.2))) :
    x = nskPubKeyUnit hmod s hs i := by
  rw [← zmod_units_pow_secretInv hmod.1 hs x, pow_mul, hx, nskPubKeyUnit_def]

/-! ### 3. Message Space, Binary Expansion, Encryption, and Decryption -/

/-- Integer message `m = ∑_{i=0}^n 2^i m_i` encoded by bit vector `mvec : Fin (n + 1) → ℕ`. -/
def msgOfBinaryVec {n : ℕ} (mvec : Fin (n + 1) → ℕ) : ℕ :=
  ∑ i : Fin (n + 1), 2 ^ i.1 * mvec i

theorem msgOfBinaryVec_def {n : ℕ} (mvec : Fin (n + 1) → ℕ) :
    msgOfBinaryVec mvec = ∑ i : Fin (n + 1), 2 ^ i.1 * mvec i := rfl

/-- `(n + 1)`-bit binary expansion `m_i = (m / 2^i) mod 2` of a natural number `m`. -/
def binaryVecOfMsg (n m : ℕ) (i : Fin (n + 1)) : ℕ :=
  (m / 2 ^ i.1) % 2

theorem binaryVecOfMsg_def (n m : ℕ) (i : Fin (n + 1)) :
    binaryVecOfMsg n m i = (m / 2 ^ i.1) % 2 := rfl

/-- Hamming weight `H_m = ∑_{i=0}^n m_i` of the `(n + 1)`-bit binary expansion of `m`. -/
def msgHammingWeight (n m : ℕ) : ℕ :=
  ∑ i : Fin (n + 1), binaryVecOfMsg n m i

theorem msgHammingWeight_def (n m : ℕ) :
    msgHammingWeight n m = ∑ i : Fin (n + 1), binaryVecOfMsg n m i := rfl

/-- Every binary vector `mvec : Fin (n + 1) → ℕ` encodes an integer `< 2 ^ (n + 1)`. -/
theorem msgOfBinaryVec_lt {n : ℕ} {mvec : Fin (n + 1) → ℕ} (hm : IsBinaryVec mvec) :
    msgOfBinaryVec mvec < 2 ^ (n + 1) := by
  induction n with
  | zero =>
    rw [msgOfBinaryVec_def, Fin.sum_univ_one]
    have h0 := hm 0; simp only [Fin.val_zero, pow_zero, one_mul]; omega
  | succ n ih =>
    rw [msgOfBinaryVec_def, Fin.sum_univ_castSucc]
    have hinit : msgOfBinaryVec (fun i : Fin (n + 1) ↦ mvec i.castSucc) < 2 ^ (n + 1) :=
      ih fun i ↦ hm i.castSucc
    rw [msgOfBinaryVec_def] at hinit
    simp only [Fin.val_castSucc, Fin.val_last] at hinit ⊢
    have hlast_le : 2 ^ (n + 1) * mvec (Fin.last (n + 1)) ≤ 2 ^ (n + 1) := by
      rcases (isBinaryVec_iff mvec).1 hm (Fin.last (n + 1)) with h0 | h1 <;> simp [*]
    have hpow : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
    omega

/-- `binaryVecOfMsg n m` is always a `{0, 1}`-valued vector. -/
theorem isBinaryVec_binaryVecOfMsg (n m : ℕ) : IsBinaryVec (binaryVecOfMsg n m) := by
  intro i; rw [binaryVecOfMsg_def]; omega

/-- Reassembling the lowest `n + 1` bits of `m` yields `m % 2 ^ (n + 1)`. -/
theorem msgOfBinaryVec_binaryVecOfMsg_mod (n m : ℕ) :
    msgOfBinaryVec (binaryVecOfMsg n m) = m % 2 ^ (n + 1) := by
  induction n with
  | zero => rw [msgOfBinaryVec_def, Fin.sum_univ_one, binaryVecOfMsg_def]; simp
  | succ n ih =>
    rw [msgOfBinaryVec_def, Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin (n + 1), 2 ^ i.castSucc.1 * binaryVecOfMsg (n + 1) m i.castSucc =
        msgOfBinaryVec (binaryVecOfMsg n m) := rfl
    rw [hcast, ih, binaryVecOfMsg_def, Fin.val_last]
    have hpow : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) * 2 := by ring
    have h1 := Nat.div_add_mod m (2 ^ (n + 1))
    have h2 := Nat.div_add_mod (m / 2 ^ (n + 1)) 2
    have hrem_lt : m % 2 ^ (n + 1) + 2 ^ (n + 1) * ((m / 2 ^ (n + 1)) % 2) < 2 ^ (n + 1 + 1) := by
      have hm1 := Nat.mod_lt m (pow_pos (by decide : 0 < 2) (n + 1))
      have hm2 := Nat.mod_lt (m / 2 ^ (n + 1)) (by decide : 0 < 2)
      rw [hpow]; nlinarith
    have hm_eq : m = (m % 2 ^ (n + 1) + 2 ^ (n + 1) * ((m / 2 ^ (n + 1)) % 2)) +
        2 ^ (n + 1 + 1) * ((m / 2 ^ (n + 1)) / 2) := by
      calc m = 2 ^ (n + 1) * (m / 2 ^ (n + 1)) + m % 2 ^ (n + 1) := h1.symm
        _ = 2 ^ (n + 1) * (2 * ((m / 2 ^ (n + 1)) / 2) + (m / 2 ^ (n + 1)) % 2) +
              m % 2 ^ (n + 1) := by rw [h2]
        _ = (m % 2 ^ (n + 1) + 2 ^ (n + 1) * ((m / 2 ^ (n + 1)) % 2)) +
              2 ^ (n + 1 + 1) * ((m / 2 ^ (n + 1)) / 2) := by rw [hpow]; ring
    conv_rhs => rw [hm_eq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]

/-- Round-trip identity `msgOfBinaryVec (binaryVecOfMsg n m) = m` for `m < 2 ^ (n + 1)`. -/
theorem msgOfBinaryVec_binaryVecOfMsg {n m : ℕ} (hm : m < 2 ^ (n + 1)) :
    msgOfBinaryVec (binaryVecOfMsg n m) = m := by
  rw [msgOfBinaryVec_binaryVecOfMsg_mod, Nat.mod_eq_of_lt hm]

/-- Round-trip identity `binaryVecOfMsg n (msgOfBinaryVec mvec) = mvec` for binary vectors. -/
theorem binaryVecOfMsg_msgOfBinaryVec {n : ℕ} {mvec : Fin (n + 1) → ℕ} (hm : IsBinaryVec mvec) :
    binaryVecOfMsg n (msgOfBinaryVec mvec) = mvec := by
  induction n with
  | zero =>
    ext j
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    rw [binaryVecOfMsg_def, msgOfBinaryVec_def, Fin.sum_univ_one]
    have h0 := hm 0; simp only [Fin.val_zero, pow_zero, one_mul, Nat.div_one]; omega
  | succ n ih =>
    have hsum : msgOfBinaryVec mvec =
        mvec 0 + 2 * msgOfBinaryVec (fun k : Fin (n + 1) ↦ mvec k.succ) := by
      rw [msgOfBinaryVec_def, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
        ← Finset.mul_sum, msgOfBinaryVec_def]
    ext j
    refine Fin.cases ?_ ?_ j
    · rw [binaryVecOfMsg_def, hsum]; have h0 := hm 0
      simp only [Fin.val_zero, pow_zero, Nat.div_one]; omega
    · intro k
      rw [binaryVecOfMsg_def, hsum, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      have h0 := hm 0
      have hdiv2 : (mvec 0 + 2 * msgOfBinaryVec (fun r : Fin (n + 1) ↦ mvec r.succ)) / 2 =
          msgOfBinaryVec (fun r : Fin (n + 1) ↦ mvec r.succ) := by omega
      rw [hdiv2]; exact congrFun (ih fun r ↦ hm r.succ) k

/-- The Hamming weight of an `(n + 1)`-bit message is at most `n + 1`. -/
theorem msgHammingWeight_le (n m : ℕ) : msgHammingWeight n m ≤ n + 1 := by
  rw [msgHammingWeight_def]
  calc ∑ i : Fin (n + 1), binaryVecOfMsg n m i ≤ ∑ _ : Fin (n + 1), 1 :=
        Finset.sum_le_sum fun i _ ↦ isBinaryVec_binaryVecOfMsg n m i
    _ = n + 1 := by simp

/-- Hamming weight of `msgOfBinaryVec (chiEquiv n I).1` equals `I.card`. -/
theorem msgHammingWeight_chiEquiv {n : ℕ} (I : Finset (Fin (n + 1))) :
    msgHammingWeight n (msgOfBinaryVec (chiEquiv n I).1) = I.card := by
  rw [msgHammingWeight_def, binaryVecOfMsg_msgOfBinaryVec (chiEquiv n I).2,
    sum_chiEquiv_eq_localHammingWeight, localHammingWeight_def]

/-- NSK encryption `c = ∏_{i=0}^n u_i^{m_i}` in `(ZMod p)ˣ`. -/
def nskEncrypt {p n : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ) (mvec : Fin (n + 1) → ℕ) : (ZMod p)ˣ :=
  ∏ i : Fin (n + 1), u i ^ mvec i

theorem nskEncrypt_def {p n : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ) (mvec : Fin (n + 1) → ℕ) :
    nskEncrypt u mvec = ∏ i : Fin (n + 1), u i ^ mvec i := rfl

/-- Encrypting the characteristic vector `chiEquiv n I` equals the subset product `∏ i ∈ I, u i`. -/
theorem nskEncrypt_chiEquiv {p n : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ) (I : Finset (Fin (n + 1))) :
    nskEncrypt u (chiEquiv n I).1 = ∏ i ∈ I, u i := prod_pow_chiEquiv u I

/-- NSK decryption formula
`m = ∑_{i=0}^n (2^i * (gcd(p_i, c^s mod p) - 1)) / (p_i - 1)`. -/
noncomputable def nskDecrypt (p n s : ℕ) (c : (ZMod p)ˣ) : ℕ :=
  ∑ i : Fin (n + 1),
    (2 ^ i.1 * (Nat.gcd (nthPrime i.1) ((c ^ s : (ZMod p)ˣ) : ZMod p).val - 1)) /
      (nthPrime i.1 - 1)

theorem nskDecrypt_def (p n s : ℕ) (c : (ZMod p)ˣ) :
    nskDecrypt p n s c =
      ∑ i : Fin (n + 1),
        (2 ^ i.1 * (Nat.gcd (nthPrime i.1) ((c ^ s : (ZMod p)ˣ) : ZMod p).val - 1)) /
          (nthPrime i.1 - 1) := rfl

/-- Exact agreement between `(nskDecrypt p n s c : ℚ)` and the rational sum in Section 4.1
(line 394) of the paper for every `p, n, s, c`. -/
theorem nskDecrypt_cast_rat (p n s : ℕ) (c : (ZMod p)ˣ) :
    (nskDecrypt p n s c : ℚ) =
      ∑ i : Fin (n + 1),
        ((2 ^ i.1 : ℚ) / ((nthPrime i.1 : ℚ) - 1)) *
          ((Nat.gcd (nthPrime i.1) ((c ^ s : (ZMod p)ˣ) : ZMod p).val : ℚ) - 1) := by
  rw [nskDecrypt_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set q := nthPrime i.1
  set g := Nat.gcd q ((c ^ s : (ZMod p)ˣ) : ZMod p).val
  have hq : q.Prime := nthPrime_prime i.1
  have hq_ne : (q : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.two_le
    linarith
  rcases hq.eq_one_or_self_of_dvd g (Nat.gcd_dvd_left q _) with hg1 | hgq
  · simp [hg1]
  · rw [hgq, Nat.mul_div_cancel _ (by have := hq.two_le; omega)]; push_cast; field_simp

/-- Correctness of NSK decryption on every binary vector `mvec` under a valid NSK modulus and
public key `u_i ^ s = p_i`. -/
theorem nskDecrypt_nskEncrypt {p n s : ℕ} (hmod : IsValidNskModulus p n)
    {u : Fin (n + 1) → (ZMod p)ˣ}
    (hu : ∀ i : Fin (n + 1),
      u i ^ s =
        ZMod.unitOfCoprime (nthPrime i.1) (hmod.coprime_nthPrime (Nat.le_of_lt_succ i.2)))
    {mvec : Fin (n + 1) → ℕ} (hm : IsBinaryVec mvec) :
    nskDecrypt p n s (nskEncrypt u mvec) = msgOfBinaryVec mvec := by
  have : NeZero p := hmod.neZero
  let P : ℕ := ∏ i : Fin (n + 1), (nthPrime i.1) ^ (mvec i)
  have hP_lt : P < p := by
    have hle : P ≤ ∏ i ∈ Finset.range (n + 1), nthPrime i := by
      calc P ≤ ∏ i : Fin (n + 1), nthPrime i.1 := by
              refine Finset.prod_le_prod fun i _ ↦ ?_
              have h1 : 1 ≤ nthPrime i.1 := (nthPrime_prime i.1).one_le
              rcases (isBinaryVec_iff mvec).1 hm i with h0 | h1m <;> simp [*]
        _ = ∏ i ∈ Finset.range (n + 1), nthPrime i := Fin.prod_univ_eq_prod_range nthPrime (n + 1)
    exact lt_of_le_of_lt hle hmod.2
  have hcs_val : (((nskEncrypt u mvec) ^ s : (ZMod p)ˣ) : ZMod p).val = P := by
    have hcs : ((nskEncrypt u mvec) ^ s : (ZMod p)ˣ) =
        ∏ i : Fin (n + 1),
          (ZMod.unitOfCoprime (nthPrime i.1)
            (hmod.coprime_nthPrime (Nat.le_of_lt_succ i.2))) ^ mvec i := by
      rw [nskEncrypt_def, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, mul_comm, pow_mul, hu i]
    have hcoe : (((nskEncrypt u mvec) ^ s : (ZMod p)ˣ) : ZMod p) = (P : ZMod p) := by
      rw [hcs, Units.coe_prod]
      simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, P, Nat.cast_prod, Nat.cast_pow]
    rw [hcoe, ZMod.val_natCast, Nat.mod_eq_of_lt hP_lt]
  rw [nskDecrypt_def, msgOfBinaryVec_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcs_val]
  rcases (isBinaryVec_iff mvec).1 hm i with h0 | h1
  · have hcop : Nat.Coprime (nthPrime i.1) P := by
      refine Nat.Coprime.prod_right fun j _ ↦ ?_
      rcases eq_or_ne i j with rfl | hij
      · simp [h0]
      · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes (nthPrime_prime i.1)
          (nthPrime_prime j.1)).mpr fun heq ↦ hij (Fin.ext (nthPrime_injective heq)))
    rw [h0, hcop.gcd_eq_one]; simp
  · have hdvd : nthPrime i.1 ∣ P :=
      (by simp [h1] : nthPrime i.1 ∣ (nthPrime i.1) ^ mvec i).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hsub : 0 < nthPrime i.1 - 1 := by have := (nthPrime_prime i.1).two_le; omega
    rw [h1, Nat.gcd_eq_left hdvd, Nat.mul_div_cancel _ hsub, mul_one]

/-- Specialized decryption correctness using `nskPubKeyUnit hmod s hs` and `m < 2 ^ (n + 1)`. -/
theorem nskDecrypt_nskEncrypt_msg {p n s : ℕ} (hmod : IsValidNskModulus p n)
    (hs : Nat.Coprime s (p - 1)) {m : ℕ} (hm : m < 2 ^ (n + 1)) :
    nskDecrypt p n s (nskEncrypt (nskPubKeyUnit hmod s hs) (binaryVecOfMsg n m)) = m := by
  rw [nskDecrypt_nskEncrypt hmod (nskPubKeyUnit_pow_s hmod s hs) (isBinaryVec_binaryVecOfMsg n m),
    msgOfBinaryVec_binaryVecOfMsg hm]

/-- Injectivity of NSK encryption on binary vectors under a valid modulus and public key. -/
theorem nskEncrypt_injective {p n s : ℕ} (hmod : IsValidNskModulus p n)
    {u : Fin (n + 1) → (ZMod p)ˣ}
    (hu : ∀ i : Fin (n + 1),
      u i ^ s =
        ZMod.unitOfCoprime (nthPrime i.1) (hmod.coprime_nthPrime (Nat.le_of_lt_succ i.2)))
    {m₁ m₂ : Fin (n + 1) → ℕ} (hm₁ : IsBinaryVec m₁) (hm₂ : IsBinaryVec m₂)
    (heq : nskEncrypt u m₁ = nskEncrypt u m₂) : m₁ = m₂ := by
  have hdec : msgOfBinaryVec m₁ = msgOfBinaryVec m₂ := by
    rw [← nskDecrypt_nskEncrypt hmod hu hm₁, ← nskDecrypt_nskEncrypt hmod hu hm₂, heq]
  rw [← binaryVecOfMsg_msgOfBinaryVec hm₁, ← binaryVecOfMsg_msgOfBinaryVec hm₂, hdec]

/-! ### 4. Birthday Attack (Algorithm 3) and Reductions -/

/-- Soundness of Algorithm 3: for a valid NSK public key `u` and ciphertext
`c = nskEncrypt u (binaryVecOfMsg n m)` with `m < 2 ^ (n + 1)`, any collision in
`weightLeftSet u I₁ h₁ ∩ weightRightSet u c I₂ h₂` for disjoint `I₁, I₂` recovers an index subset
`I` whose characteristic vector decodes to `m` and has cardinality `msgHammingWeight n m`. -/
theorem alg3_nsk_attack_sound {p n s m : ℕ} (hmod : IsValidNskModulus p n)
    {u : Fin (n + 1) → (ZMod p)ˣ}
    (hu : ∀ i : Fin (n + 1),
      u i ^ s =
        ZMod.unitOfCoprime (nthPrime i.1) (hmod.coprime_nthPrime (Nat.le_of_lt_succ i.2)))
    (hm : m < 2 ^ (n + 1)) {I₁ I₂ : Finset (Fin (n + 1))} (hdisj : Disjoint I₁ I₂)
    {h₁ h₂ : ℕ}
    (hne : (weightLeftSet u I₁ h₁ ∩
      weightRightSet u (nskEncrypt u (binaryVecOfMsg n m)) I₂ h₂).Nonempty) :
    ∃ I : Finset (Fin (n + 1)),
      I ⊆ I₁ ∪ I₂ ∧ msgOfBinaryVec (chiEquiv n I).1 = m ∧ I.card = msgHammingWeight n m := by
  obtain ⟨I, hIsol, hIsub, _⟩ := baMspp_solution_card hdisj hne
  have henc : nskEncrypt u (chiEquiv n I).1 = nskEncrypt u (binaryVecOfMsg n m) := by
    rw [nskEncrypt_chiEquiv]; exact (mem_groupMsppSol_iff).mp hIsol
  have hvec : (chiEquiv n I).1 = binaryVecOfMsg n m :=
    nskEncrypt_injective hmod hu (chiEquiv n I).2 (isBinaryVec_binaryVecOfMsg n m) henc
  refine ⟨I, hIsub, ?_, ?_⟩
  · rw [hvec, msgOfBinaryVec_binaryVecOfMsg hm]
  · rw [← msgHammingWeight_chiEquiv I, hvec, msgOfBinaryVec_binaryVecOfMsg hm]

/-- Completeness of Algorithm 3 for any partition `(I₁, I₂)` of `Fin (n + 1)`: there exists a
weight split `h₁ + h₂ = msgHammingWeight n m` producing a collision in `U_{h₁} ∩ U_{h₂}`. -/
theorem alg3_nsk_attack_complete {p n m : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ)
    (hm : m < 2 ^ (n + 1)) {I₁ I₂ : Finset (Fin (n + 1))} (hdisj : Disjoint I₁ I₂)
    (huniv : I₁ ∪ I₂ = Finset.univ) :
    ∃ h₁ h₂, h₁ + h₂ = msgHammingWeight n m ∧
      (weightLeftSet u I₁ h₁ ∩
        weightRightSet u (nskEncrypt u (binaryVecOfMsg n m)) I₂ h₂).Nonempty := by
  let I : Finset (Fin (n + 1)) :=
    (chiEquiv n).symm ⟨binaryVecOfMsg n m, isBinaryVec_binaryVecOfMsg n m⟩
  have hchi : (chiEquiv n I).1 = binaryVecOfMsg n m :=
    congrArg Subtype.val ((chiEquiv n).apply_symm_apply _)
  have hIsol : I ∈ groupMsppSol u (nskEncrypt u (binaryVecOfMsg n m)) := by
    rw [mem_groupMsppSol_iff, ← prod_pow_chiEquiv, hchi, nskEncrypt_def]
  have hcard : I.card = msgHammingWeight n m := by
    rw [← msgHammingWeight_chiEquiv I, hchi, msgOfBinaryVec_binaryVecOfMsg hm]
  exact baMspp_deterministic_of_partition hdisj huniv hIsol hcard

/-! #### 4.2.1 Reduction of Large Hamming Weight Messages -/

/-- Bitwise complement `2^{n+1} - 1 - m` of an `(n + 1)`-bit message `m`. -/
def complementMsg (n m : ℕ) : ℕ := 2 ^ (n + 1) - 1 - m

theorem complementMsg_def (n m : ℕ) : complementMsg n m = 2 ^ (n + 1) - 1 - m := rfl

/-- `complementMsg n m` lies in `{0, ..., 2^(n + 1) - 1}` whenever `m < 2 ^ (n + 1)`. -/
theorem complementMsg_lt {n m : ℕ} (hm : m < 2 ^ (n + 1)) :
    complementMsg n m < 2 ^ (n + 1) := by
  rw [complementMsg_def]; have hpos : 0 < 2 ^ (n + 1) := pow_pos (by decide) (n + 1); omega

/-- Taking `complementMsg n` twice recovers `m` for `m < 2 ^ (n + 1)`. -/
theorem complementMsg_involutive {n m : ℕ} (hm : m < 2 ^ (n + 1)) :
    complementMsg n (complementMsg n m) = m := by
  rw [complementMsg_def, complementMsg_def]; omega

/-- Each bit of `complementMsg n m` flips the corresponding bit of `m` when `m < 2 ^ (n + 1)`. -/
theorem binaryVecOfMsg_complementMsg {n m : ℕ} (hm : m < 2 ^ (n + 1)) (i : Fin (n + 1)) :
    binaryVecOfMsg n (complementMsg n m) i = 1 - binaryVecOfMsg n m i := by
  let cvec : Fin (n + 1) → ℕ := fun j ↦ 1 - binaryVecOfMsg n m j
  have hcvec_bin : IsBinaryVec cvec := fun j ↦ by simp [cvec]
  have hsum_ones_all : ∀ k : ℕ, msgOfBinaryVec (fun _ : Fin (k + 1) ↦ 1) = 2 ^ (k + 1) - 1 := by
    intro k; induction k with
    | zero => simp [msgOfBinaryVec_def]
    | succ k ih =>
      rw [msgOfBinaryVec_def, Fin.sum_univ_castSucc]
      have hcast : ∑ j : Fin (k + 1), 2 ^ j.castSucc.1 * 1 =
          msgOfBinaryVec (fun _ : Fin (k + 1) ↦ 1) := rfl
      rw [hcast, ih]; simp only [Fin.val_last, mul_one]
      have hpos : 0 < 2 ^ (k + 1) := pow_pos (by decide) (k + 1)
      have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega
  have hadd : msgOfBinaryVec cvec + msgOfBinaryVec (binaryVecOfMsg n m) = 2 ^ (n + 1) - 1 := by
    rw [← hsum_ones_all n, msgOfBinaryVec_def, msgOfBinaryVec_def, msgOfBinaryVec_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := isBinaryVec_binaryVecOfMsg n m j
    have h1 : cvec j + binaryVecOfMsg n m j = 1 := by dsimp [cvec]; omega
    calc 2 ^ j.1 * cvec j + 2 ^ j.1 * binaryVecOfMsg n m j
          = 2 ^ j.1 * (cvec j + binaryVecOfMsg n m j) := by ring
      _ = 2 ^ j.1 * 1 := by rw [h1]
  rw [msgOfBinaryVec_binaryVecOfMsg hm] at hadd
  have hc_eq : msgOfBinaryVec cvec = complementMsg n m := by rw [complementMsg_def]; omega
  rw [← hc_eq, binaryVecOfMsg_msgOfBinaryVec hcvec_bin]

/-- Hamming weight of `complementMsg n m` is `(n + 1) - msgHammingWeight n m`. -/
theorem msgHammingWeight_complementMsg {n m : ℕ} (hm : m < 2 ^ (n + 1)) :
    msgHammingWeight n (complementMsg n m) = (n + 1) - msgHammingWeight n m := by
  have hsum : msgHammingWeight n (complementMsg n m) + msgHammingWeight n m = n + 1 := by
    rw [msgHammingWeight_def, msgHammingWeight_def, ← Finset.sum_add_distrib]
    calc ∑ i : Fin (n + 1), (binaryVecOfMsg n (complementMsg n m) i + binaryVecOfMsg n m i)
          = ∑ _ : Fin (n + 1), 1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [binaryVecOfMsg_complementMsg hm i]
            have hi := isBinaryVec_binaryVecOfMsg n m i; omega
      _ = n + 1 := by simp
  omega

/-- Threshold reduction for large Hamming weight: if `n + 1 - b < msgHammingWeight n m`, then
`msgHammingWeight n (complementMsg n m) < b`. -/
theorem msgHammingWeight_complementMsg_lt {n m b : ℕ} (hm : m < 2 ^ (n + 1))
    (hheavy : n + 1 - b < msgHammingWeight n m) :
    msgHammingWeight n (complementMsg n m) < b := by
  have hle := msgHammingWeight_le n m; rw [msgHammingWeight_complementMsg hm]; omega

/-- Ciphertext transformation `c' = c⁻¹ * ∏_{i=0}^n u_i` corresponding to bitwise
complementation. -/
def nskComplementCiphertext {p n : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ) (c : (ZMod p)ˣ) :
    (ZMod p)ˣ := c⁻¹ * ∏ i : Fin (n + 1), u i

theorem nskComplementCiphertext_def {p n : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ) (c : (ZMod p)ˣ) :
    nskComplementCiphertext u c = c⁻¹ * ∏ i : Fin (n + 1), u i := rfl

/-- `nskComplementCiphertext` transforms `nskEncrypt u (binaryVecOfMsg n m)` into
`nskEncrypt u (binaryVecOfMsg n (complementMsg n m))`. -/
theorem nskComplementCiphertext_nskEncrypt {p n : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ) {m : ℕ}
    (hm : m < 2 ^ (n + 1)) :
    nskComplementCiphertext u (nskEncrypt u (binaryVecOfMsg n m)) =
      nskEncrypt u (binaryVecOfMsg n (complementMsg n m)) := by
  rw [nskComplementCiphertext_def, nskEncrypt_def, nskEncrypt_def, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [binaryVecOfMsg_complementMsg hm i]
  rcases (isBinaryVec_iff _).1 (isBinaryVec_binaryVecOfMsg n m) i with h0 | h1 <;> simp [*]

/-- Decrypting `nskComplementCiphertext u (nskEncrypt u (binaryVecOfMsg n m))` yields
`complementMsg n m` for every `m < 2 ^ (n + 1)`. -/
theorem nskDecrypt_nskComplementCiphertext {p n s : ℕ} (hmod : IsValidNskModulus p n)
    {u : Fin (n + 1) → (ZMod p)ˣ}
    (hu : ∀ i : Fin (n + 1),
      u i ^ s =
        ZMod.unitOfCoprime (nthPrime i.1) (hmod.coprime_nthPrime (Nat.le_of_lt_succ i.2)))
    {m : ℕ} (hm : m < 2 ^ (n + 1)) :
    nskDecrypt p n s (nskComplementCiphertext u (nskEncrypt u (binaryVecOfMsg n m))) =
      complementMsg n m := by
  rw [nskComplementCiphertext_nskEncrypt u hm,
    nskDecrypt_nskEncrypt hmod hu (isBinaryVec_binaryVecOfMsg n (complementMsg n m)),
    msgOfBinaryVec_binaryVecOfMsg (complementMsg_lt hm)]

/-- Paper's top-bit-1 ciphertext `c' = c⁻¹ * u_n^2 * ∏_{i < n} u_i` from Section 4.2.1
(line 424). -/
def nskTopBitComplementCiphertext {p n : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ) (c : (ZMod p)ˣ) :
    (ZMod p)ˣ := c⁻¹ * u (Fin.last n) ^ 2 * ∏ i : Fin n, u i.castSucc

/-- When `2 ^ n ≤ m < 2 ^ (n + 1)` (so bit `n` is `1`), `nskTopBitComplementCiphertext` decrypts to
`2 ^ (n + 1) + 2 ^ n - m - 1` with Hamming weight `(n + 2) - msgHammingWeight n m`. -/
theorem nskDecrypt_nskTopBitComplementCiphertext_of_topBit {p n s : ℕ}
    (hmod : IsValidNskModulus p n) {u : Fin (n + 1) → (ZMod p)ˣ}
    (hu : ∀ i : Fin (n + 1),
      u i ^ s =
        ZMod.unitOfCoprime (nthPrime i.1) (hmod.coprime_nthPrime (Nat.le_of_lt_succ i.2)))
    {m : ℕ} (hlo : 2 ^ n ≤ m) (hhi : m < 2 ^ (n + 1)) :
    let m' := 2 ^ (n + 1) + 2 ^ n - m - 1
    nskDecrypt p n s (nskTopBitComplementCiphertext u (nskEncrypt u (binaryVecOfMsg n m))) = m' ∧
      msgHammingWeight n m' = (n + 2) - msgHammingWeight n m := by
  dsimp only
  set m' := 2 ^ (n + 1) + 2 ^ n - m - 1
  have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  have hm'_eq : m' = complementMsg n m + 2 ^ n := by rw [complementMsg_def]; omega
  have hcomp_lt : complementMsg n m < 2 ^ n := by rw [complementMsg_def]; omega
  have hm'_lt : m' < 2 ^ (n + 1) := by rw [hm'_eq, hpow2]; omega
  have htop_bit : binaryVecOfMsg n m (Fin.last n) = 1 := by
    have hdiv : m / 2 ^ n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [binaryVecOfMsg_def, Fin.val_last, hdiv]
  have hbit' : ∀ i : Fin (n + 1),
      binaryVecOfMsg n m' i = if i = Fin.last n then 1 else 1 - binaryVecOfMsg n m i := by
    intro i; rw [hm'_eq]
    refine Fin.lastCases ?_ ?_ i
    · simp only [↓reduceIte, binaryVecOfMsg_def, Fin.val_last]
      rw [Nat.add_div_right _ (pow_pos (by decide) n), Nat.div_eq_of_lt hcomp_lt]
    · intro k
      simp only [Fin.castSucc_ne_last, ↓reduceIte, binaryVecOfMsg_def, Fin.val_castSucc]
      have hpow : 2 ^ n = 2 ^ k.1 * 2 ^ (n - k.1) := by rw [← pow_add]; congr 1; omega
      rcases (dvd_pow_self 2 (by omega : n - k.1 ≠ 0)) with ⟨t, ht⟩
      rw [hpow, ht, Nat.add_mul_div_left _ _ (pow_pos (by decide) k.1), Nat.add_mul_mod_self_left]
      exact binaryVecOfMsg_complementMsg hhi k.castSucc
  have htop_prod :
      nskTopBitComplementCiphertext u (nskEncrypt u (binaryVecOfMsg n m)) =
        nskEncrypt u (binaryVecOfMsg n m') := by
    rw [nskTopBitComplementCiphertext, nskEncrypt_def, nskEncrypt_def, Fin.prod_univ_castSucc,
      Fin.prod_univ_castSucc, mul_inv_rev, htop_bit, hbit' (Fin.last n)]
    simp only [↓reduceIte, pow_one]
    have hinit_prod :
        (∏ i : Fin n, u i.castSucc ^ binaryVecOfMsg n m i.castSucc)⁻¹ *
            ∏ i : Fin n, u i.castSucc =
          ∏ i : Fin n, u i.castSucc ^ binaryVecOfMsg n m' i.castSucc := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [hbit' k.castSucc]; simp only [Fin.castSucc_ne_last, ↓reduceIte]
      rcases (isBinaryVec_iff _).1 (isBinaryVec_binaryVecOfMsg n m) k.castSucc with h0 | h1 <;>
        simp [*]
    rw [← hinit_prod, sq]
    set a := u (Fin.last n)
    set B := (∏ i : Fin n, u i.castSucc ^ binaryVecOfMsg n m i.castSucc)⁻¹
    set C := ∏ i : Fin n, u i.castSucc
    calc a⁻¹ * B * (a * a) * C = (a⁻¹ * a * a) * (B * C) := by
          rw [mul_comm a⁻¹ B, mul_assoc B, ← mul_assoc a⁻¹, mul_comm B, mul_assoc (a⁻¹ * a * a)]
      _ = (B * C) * a := by rw [inv_mul_cancel, one_mul, mul_comm a]
  refine ⟨?_, ?_⟩
  · rw [htop_prod, nskDecrypt_nskEncrypt hmod hu (isBinaryVec_binaryVecOfMsg n m'),
      msgOfBinaryVec_binaryVecOfMsg hm'_lt]
  · have hw_split : msgHammingWeight n m' + msgHammingWeight n m = n + 2 := by
      rw [msgHammingWeight_def, msgHammingWeight_def, ← Finset.sum_add_distrib,
        Fin.sum_univ_castSucc, hbit' (Fin.last n)]
      simp only [↓reduceIte, htop_bit]
      have hinit_sum : ∑ k : Fin n,
          (binaryVecOfMsg n m' k.castSucc + binaryVecOfMsg n m k.castSucc) = n := by
        calc ∑ k : Fin n, (binaryVecOfMsg n m' k.castSucc + binaryVecOfMsg n m k.castSucc)
              = ∑ _ : Fin n, 1 := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [hbit' k.castSucc]; simp only [Fin.castSucc_ne_last, ↓reduceIte]
                have hk := isBinaryVec_binaryVecOfMsg n m k.castSucc; omega
          _ = n := by simp
      rw [hinit_sum]
    omega

/-! #### 4.2.2 Reduction When Some Message Bits Are Known -/

/-- Partial ciphertext `∏_{i ∈ K} u_i^{known_i}` contributed by known bit positions `K`. -/
def knownBitsCiphertext {p n : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ)
    (K : Finset (Fin (n + 1))) (known : Fin (n + 1) → ℕ) : (ZMod p)ˣ :=
  ∏ i ∈ K, u i ^ known i

theorem knownBitsCiphertext_def {p n : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ)
    (K : Finset (Fin (n + 1))) (known : Fin (n + 1) → ℕ) :
    knownBitsCiphertext u K known = ∏ i ∈ K, u i ^ known i := rfl

/-- Reduced target ciphertext `c * (∏_{i ∈ K} u_i^{known_i})⁻¹` after stripping known bits `K`. -/
def reducedTargetCiphertext {p n : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ) (c : (ZMod p)ˣ)
    (K : Finset (Fin (n + 1))) (known : Fin (n + 1) → ℕ) : (ZMod p)ˣ :=
  c * (knownBitsCiphertext u K known)⁻¹

theorem reducedTargetCiphertext_def {p n : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ) (c : (ZMod p)ˣ)
    (K : Finset (Fin (n + 1))) (known : Fin (n + 1) → ℕ) :
    reducedTargetCiphertext u c K known = c * (knownBitsCiphertext u K known)⁻¹ := rfl

/-- Residual Hamming weight `H_m - ∑_{i ∈ K} known_i` over unknown bit positions. -/
def residualHammingWeight {n : ℕ} (K : Finset (Fin (n + 1)))
    (known : Fin (n + 1) → ℕ) (H_m : ℕ) : ℕ :=
  H_m - ∑ i ∈ K, known i

theorem residualHammingWeight_def {n : ℕ} (K : Finset (Fin (n + 1)))
    (known : Fin (n + 1) → ℕ) (H_m : ℕ) :
    residualHammingWeight K known H_m = H_m - ∑ i ∈ K, known i := rfl

/-- Exact equivalence for Section 4.2.2: `J ⊆ univ \ K` solves the reduced MSPP for
`reducedTargetCiphertext u c K known` iff splicing `known` on `K` with `chiEquiv n J` off `K`
encrypts to `c`. -/
theorem known_bits_reduction_iff {p n : ℕ} (u : Fin (n + 1) → (ZMod p)ˣ) (c : (ZMod p)ˣ)
    (K : Finset (Fin (n + 1))) (known : Fin (n + 1) → ℕ)
    {J : Finset (Fin (n + 1))} (hJ : J ⊆ Finset.univ \ K) :
    J ∈ groupMsppSol u (reducedTargetCiphertext u c K known) ↔
      nskEncrypt u (fun i ↦ if i ∈ K then known i else (chiEquiv n J).1 i) = c := by
  have huniv : K ∪ (Finset.univ \ K) = Finset.univ := Finset.union_sdiff_of_subset (subset_univ K)
  have hsplit : nskEncrypt u (fun i ↦ if i ∈ K then known i else (chiEquiv n J).1 i) =
      knownBitsCiphertext u K known * ∏ i ∈ J, u i := by
    rw [nskEncrypt_def, ← huniv, Finset.prod_union disjoint_sdiff, knownBitsCiphertext_def]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    · calc ∏ i ∈ Finset.univ \ K, u i ^ (if i ∈ K then known i else (chiEquiv n J).1 i)
            = ∏ i ∈ Finset.univ \ K, if i ∈ J then u i else 1 := by
              refine Finset.prod_congr rfl fun i hi ↦ ?_
              have hiK : i ∉ K := (Finset.mem_sdiff.mp hi).2
              simp only [hiK, ↓reduceIte, chiEquiv_apply]; split_ifs <;> simp
        _ = ∏ i ∈ (Finset.univ \ K).filter (· ∈ J), u i := (Finset.prod_filter (· ∈ J) u).symm
        _ = ∏ i ∈ J, u i := by rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hJ]
  rw [mem_groupMsppSol_iff, reducedTargetCiphertext_def, hsplit, mul_comm, eq_inv_mul_iff_mul_eq]

/-- Soundness of Algorithm 3 with known bit positions `K`: any collision in
`weightLeftSet u I₁ h₁ ∩ weightRightSet u (reducedTargetCiphertext u c K known) I₂ h₂` for
disjoint `I₁, I₂ ⊆ univ \ K` reconstructs `m` with residual cardinality
`residualHammingWeight K known (msgHammingWeight n m)`. -/
theorem alg3_known_bits_attack_sound {p n s m : ℕ} (hmod : IsValidNskModulus p n)
    {u : Fin (n + 1) → (ZMod p)ˣ}
    (hu : ∀ i : Fin (n + 1),
      u i ^ s =
        ZMod.unitOfCoprime (nthPrime i.1) (hmod.coprime_nthPrime (Nat.le_of_lt_succ i.2)))
    (hm : m < 2 ^ (n + 1)) (K : Finset (Fin (n + 1))) (known : Fin (n + 1) → ℕ)
    (hK : ∀ i ∈ K, binaryVecOfMsg n m i = known i)
    {I₁ I₂ : Finset (Fin (n + 1))} (hdisj : Disjoint I₁ I₂)
    (hI₁ : I₁ ⊆ Finset.univ \ K) (hI₂ : I₂ ⊆ Finset.univ \ K) {h₁ h₂ : ℕ}
    (hne : (weightLeftSet u I₁ h₁ ∩
      weightRightSet u (reducedTargetCiphertext u (nskEncrypt u (binaryVecOfMsg n m)) K known)
        I₂ h₂).Nonempty) :
    ∃ J : Finset (Fin (n + 1)),
      J ⊆ Finset.univ \ K ∧
        msgOfBinaryVec (fun i ↦ if i ∈ K then known i else (chiEquiv n J).1 i) = m ∧
        J.card = residualHammingWeight K known (msgHammingWeight n m) := by
  obtain ⟨J, hJsol, hJsub, _⟩ := baMspp_solution_card hdisj hne
  have hJunk : J ⊆ Finset.univ \ K := hJsub.trans (Finset.union_subset hI₁ hI₂)
  let mvec' : Fin (n + 1) → ℕ := fun i ↦ if i ∈ K then known i else (chiEquiv n J).1 i
  have hmvec'_bin : IsBinaryVec mvec' := by
    intro i; dsimp only [mvec']
    split_ifs with hi
    · rw [← hK i hi]; exact isBinaryVec_binaryVecOfMsg n m i
    · exact (chiEquiv n J).2 i
  have henc : nskEncrypt u mvec' = nskEncrypt u (binaryVecOfMsg n m) :=
    (known_bits_reduction_iff u (nskEncrypt u (binaryVecOfMsg n m)) K known hJunk).mp hJsol
  have hvec_eq : mvec' = binaryVecOfMsg n m :=
    nskEncrypt_injective hmod hu hmvec'_bin (isBinaryVec_binaryVecOfMsg n m) henc
  have hJ_eq : J = (Finset.univ \ K).filter (fun i ↦ binaryVecOfMsg n m i = 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hiJ
      have hiK : i ∉ K := (Finset.mem_sdiff.mp (hJunk hiJ)).2
      have hval : mvec' i = binaryVecOfMsg n m i := congrFun hvec_eq i
      dsimp only [mvec'] at hval; simp only [hiK, ↓reduceIte, chiEquiv_apply, hiJ] at hval
      exact ⟨hiK, hval.symm⟩
    · rintro ⟨hiK, hbit1⟩
      have hval : mvec' i = binaryVecOfMsg n m i := congrFun hvec_eq i
      dsimp only [mvec'] at hval; simp only [hiK, ↓reduceIte, chiEquiv_apply, hbit1] at hval
      split_ifs at hval with hiJ; exact hiJ
  have hcard_eq : J.card = residualHammingWeight K known (msgHammingWeight n m) := by
    have huniv : K ∪ (Finset.univ \ K) = Finset.univ := Finset.union_sdiff_of_subset (subset_univ K)
    have hpart : (∑ i ∈ K, known i) + J.card = msgHammingWeight n m := by
      rw [msgHammingWeight_def, ← huniv, Finset.sum_union disjoint_sdiff]
      congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ (hK i hi).symm
      · rw [hJ_eq]
        calc ((Finset.univ \ K).filter (fun i ↦ binaryVecOfMsg n m i = 1)).card
              = ∑ i ∈ Finset.univ \ K, if binaryVecOfMsg n m i = 1 then 1 else 0 := by simp
          _ = ∑ i ∈ Finset.univ \ K, binaryVecOfMsg n m i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rcases (isBinaryVec_iff _).1 (isBinaryVec_binaryVecOfMsg n m) i with h0 | h1 <;>
                  simp [*]
    rw [residualHammingWeight_def]; omega
  refine ⟨J, hJunk, ?_, hcard_eq⟩
  change msgOfBinaryVec mvec' = m; rw [hvec_eq, msgOfBinaryVec_binaryVecOfMsg hm]

/-! ### 5. Concrete Witness (`p = 7, n = 1, s = 5`) and Lemma 4.1 Counterexample -/

private lemma isValidNskModulus_seven_one : IsValidNskModulus 7 1 := by
  rw [isValidNskModulus_iff, Finset.prod_range_succ, Finset.prod_range_one, nthPrime_zero,
    nthPrime_one]; decide

private lemma nskPubKeyUnit_seven_five_vals (hmod : IsValidNskModulus 7 1)
    (hs : Nat.Coprime 5 (7 - 1)) :
    ((nskPubKeyUnit hmod 5 hs 0 : (ZMod 7)ˣ) : ZMod 7) = 4 ∧
      ((nskPubKeyUnit hmod 5 hs 1 : (ZMod 7)ˣ) : ZMod 7) = 5 := by
  have hlt := nskSecretInv_lt 7 5 hmod.1 hs
  have hmul := nskSecretInv_mul_modEq 7 5 hmod.1 hs
  change (5 * nskSecretInv 7 5 hmod.1 hs) % (7 - 1) = 1 % (7 - 1) at hmul
  have hinv : nskSecretInv 7 5 hmod.1 hs = 5 := by omega
  refine ⟨?_, ?_⟩
  · rw [nskPubKeyUnit_def, hinv]; push_cast
    rw [ZMod.coe_unitOfCoprime, Fin.val_zero, nthPrime_zero]; decide
  · rw [nskPubKeyUnit_def, hinv]; push_cast
    rw [ZMod.coe_unitOfCoprime, Fin.val_one, nthPrime_one]; decide

/-- Counterexample to Lemma 4.1 (Section 4.2.1, lines 425–427) when the top bit is `0`: for
`p = 7`, `n = 1`, `s = 5`, and `m = 1` (`01₂`, `H_m = 1`, `ε = 1`),
`m' = 2^2 + 2^1 - 1 - 1 = 4 ≥ 2^2` has Hamming weight `1 ≠ ε + 1 = 2`, and
`nskTopBitComplementCiphertext` decrypts to `1 ≠ 4`. -/
theorem section4_topBit_formula_counterexample :
    ∃ (p n s m : ℕ) (hmod : IsValidNskModulus p n) (hs : Nat.Coprime s (p - 1)),
      IsSafePrime p ∧ m < 2 ^ (n + 1) ∧
        let u := nskPubKeyUnit hmod s hs
        let c := nskEncrypt u (binaryVecOfMsg n m)
        let m' := 2 ^ (n + 1) + 2 ^ n - m - 1
        2 ^ (n + 1) ≤ m' ∧
          nskDecrypt p n s (nskTopBitComplementCiphertext u c) ≠ m' := by
  have hs : Nat.Coprime 5 (7 - 1) := by decide
  refine ⟨7, 1, 5, 1, isValidNskModulus_seven_one, hs, isSafePrime_seven, by decide, ?_⟩
  dsimp only; refine ⟨by decide, ?_⟩
  obtain ⟨_, hu1⟩ := nskPubKeyUnit_seven_five_vals isValidNskModulus_seven_one hs
  have hc'_unit :
      nskTopBitComplementCiphertext (nskPubKeyUnit isValidNskModulus_seven_one 5 hs)
        (nskEncrypt (nskPubKeyUnit isValidNskModulus_seven_one 5 hs) (binaryVecOfMsg 1 1)) =
      (nskPubKeyUnit isValidNskModulus_seven_one 5 hs 1) ^ 2 := by
    rw [nskTopBitComplementCiphertext, nskEncrypt_def, Fin.prod_univ_two, Fin.prod_univ_one]
    have hb0 : binaryVecOfMsg 1 1 0 = 1 := by rw [binaryVecOfMsg_def]; decide
    have hb1 : binaryVecOfMsg 1 1 1 = 0 := by rw [binaryVecOfMsg_def]; decide
    rw [hb0, hb1, pow_one, pow_zero, mul_one]
    change (nskPubKeyUnit isValidNskModulus_seven_one 5 hs 0)⁻¹ *
      (nskPubKeyUnit isValidNskModulus_seven_one 5 hs 1) ^ 2 *
      nskPubKeyUnit isValidNskModulus_seven_one 5 hs 0 = _
    rw [mul_right_comm, inv_mul_cancel, one_mul]
  have hc' : ((nskTopBitComplementCiphertext (nskPubKeyUnit isValidNskModulus_seven_one 5 hs)
      (nskEncrypt (nskPubKeyUnit isValidNskModulus_seven_one 5 hs) (binaryVecOfMsg 1 1)) :
        (ZMod 7)ˣ) : ZMod 7) = 4 := by
    rw [hc'_unit]; push_cast; rw [hu1]; decide
  rw [nskDecrypt_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, nthPrime_zero, nthPrime_one]
  have hpow5 : (((nskTopBitComplementCiphertext (nskPubKeyUnit isValidNskModulus_seven_one 5 hs)
      (nskEncrypt (nskPubKeyUnit isValidNskModulus_seven_one 5 hs) (binaryVecOfMsg 1 1)) ^ 5 :
        (ZMod 7)ˣ) : ZMod 7)) = 2 := by
    push_cast; rw [hc']; decide
  rw [hpow5]; decide

/-- End-to-end concrete witness for `(p = 7, n = 1, s = 5)` and message `m = 2` (`10₂`, weight `1`):
verifies `IsSafePrime 7`, `IsValidNskModulus 7 1`, key generation (`u_0 = 4, u_1 = 5 mod 7`),
encryption (`c = 5 mod 7`), decryption (`nskDecrypt 7 1 5 c = 2`), and Algorithm 3 `BA_MSPP`
collision recovery on `I₁ = {0}, I₂ = {1}` with `(h₁, h₂) = (0, 1)`. -/
theorem nsk_concrete_witness_7 :
    ∃ (hmod : IsValidNskModulus 7 1) (hs : Nat.Coprime 5 (7 - 1)),
      IsSafePrime 7 ∧
        let u := nskPubKeyUnit hmod 5 hs
        let c := nskEncrypt u (binaryVecOfMsg 1 2)
        ((u 0 : (ZMod 7)ˣ) : ZMod 7) = 4 ∧
          ((u 1 : (ZMod 7)ˣ) : ZMod 7) = 5 ∧
          ((c : (ZMod 7)ˣ) : ZMod 7) = 5 ∧
          nskDecrypt 7 1 5 c = 2 ∧
          (weightLeftSet u {0} 0 ∩ weightRightSet u c {1} 1).Nonempty := by
  have hs : Nat.Coprime 5 (7 - 1) := by decide
  refine ⟨isValidNskModulus_seven_one, hs, isSafePrime_seven, ?_⟩
  dsimp only
  obtain ⟨hu0, hu1⟩ := nskPubKeyUnit_seven_five_vals isValidNskModulus_seven_one hs
  have hc_eq : nskEncrypt (nskPubKeyUnit isValidNskModulus_seven_one 5 hs) (binaryVecOfMsg 1 2) =
      nskPubKeyUnit isValidNskModulus_seven_one 5 hs 1 := by
    rw [nskEncrypt_def, Fin.prod_univ_two]
    have hb0 : binaryVecOfMsg 1 2 0 = 0 := by rw [binaryVecOfMsg_def]; decide
    have hb1 : binaryVecOfMsg 1 2 1 = 1 := by rw [binaryVecOfMsg_def]; decide
    rw [hb0, hb1, pow_zero, pow_one, one_mul]
  have hc_val : ((nskEncrypt (nskPubKeyUnit isValidNskModulus_seven_one 5 hs)
      (binaryVecOfMsg 1 2) : (ZMod 7)ˣ) : ZMod 7) = 5 := by rw [hc_eq, hu1]
  have hdec : nskDecrypt 7 1 5
      (nskEncrypt (nskPubKeyUnit isValidNskModulus_seven_one 5 hs) (binaryVecOfMsg 1 2)) = 2 :=
    nskDecrypt_nskEncrypt_msg isValidNskModulus_seven_one hs (by decide : 2 < 2 ^ (1 + 1))
  have hcoll :
      (weightLeftSet (nskPubKeyUnit isValidNskModulus_seven_one 5 hs) {0} 0 ∩
        weightRightSet (nskPubKeyUnit isValidNskModulus_seven_one 5 hs)
          (nskEncrypt (nskPubKeyUnit isValidNskModulus_seven_one 5 hs) (binaryVecOfMsg 1 2))
          {1} 1).Nonempty := by
    refine ⟨1, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact mem_weightLeftSet_iff.mpr ⟨∅, Finset.empty_subset _, by decide, by simp⟩
    · refine mem_weightRightSet_iff.mpr ⟨{1}, Finset.Subset.refl _, by decide, ?_⟩
      rw [hc_eq, Finset.prod_singleton, mul_inv_cancel]
  exact ⟨hu0, hu1, hc_val, hdec, hcoll⟩

end Papers.arxiv_2002_07095
