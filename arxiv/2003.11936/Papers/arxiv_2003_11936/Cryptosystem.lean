module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalika Prasad, Hrishikesh Mahato,
   "Cryptography using generalized Fibonacci matrices with Affine-Hill cipher", arXiv:2003.11936
   (v1), https://arxiv.org/abs/2003.11936v1, DOI: https://doi.org/10.1080/09720529.2020.1838744.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2003_11936.MultinacciMatrices

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Classical Ciphers, ElGamal Multinacci Protocol, and Numerical Examples

This module formalizes Sections 2, 4.1, 4.2, and 5.3 of Kalika Prasad and Hrishikesh Mahato,
*Cryptography using generalized Fibonacci matrices with Affine-Hill cipher* (`arXiv:2003.11936v1`),
under standard Lean axioms.

## Main declarations

* Classical Hill, Affine, and Affine-Hill ciphers:
  `hillDecrypt_hillEncrypt`, `hillEncrypt_hillDecrypt`, `hillDecrypt_blocks_encrypt`,
  `isUnit_det_map_zmod_of_coprime`, `hillDecrypt_hillEncrypt_zmod`,
  `hillEncrypt_hillDecrypt_zmod`, `hill_left_mulVec_ne_id`,
  `affineDecrypt_affineEncrypt`, `affineEncrypt_affineDecrypt`,
  `isUnit_zmod26_iff_coprime`, `affineDecrypt_affineEncrypt_zmod26`,
  `affineEncrypt_affineDecrypt_zmod26`, `affineHillDecrypt_affineHillEncrypt`,
  `affineHillEncrypt_affineHillDecrypt`, `affineHillDecrypt_blocks_encrypt`,
  `affineHillEncrypt_blocks_decrypt`, `affineHillDecrypt_affineHillEncrypt_zmod`.
* ElGamal key exchange and primitive-root characterizations:
  `isPrimitiveRoot_totient_iff_least_pow_eq_one`, `isPrimitiveRoot_totient_iff_orderOf`,
  `elGamal_pow_chain`, `elGamalRecoverOrder_eq`, `elGamalSignature_pos`,
  `elGamalSharedOrder_pos`, `elGamal_publicKey_and_signature_nontrivial`.
* Proposed Multinacci-Affine-Hill scheme and $\mathbb{Z}/n\mathbb{Z}$ ring generalization:
  `affineHillEncrypt_multinacciQ_zpow`, `affineHillDecrypt_multinacciQ_zpow`,
  `multinacciSchemeDecrypt_encrypt`, `multinacciSchemeEncrypt_decrypt`,
  `multinacciSchemeDecrypt_blocks_encrypt`, `multinacciQ_zpow_mul_neg_zmod`,
  `multinacciSchemeDecrypt_encrypt_zmod`, `multinacciSchemeEncrypt_decrypt_zmod`,
  `affineHillDecrypt_multinacciQ_zpow_encrypt_zmod`, `elGamal_multinacci_protocol_correct`.
* Numerical examples ($p = 37$, $\alpha = 5$, $D = 13$, $e = 22$, `HELLO2019`):
  `example1_prime_37`, `example1_totient_37`, `example1_privKey_bounds`,
  `example1_primitiveRoot_5`, `example1_publicKey`, `example2_ephemeral_bounds`,
  `example2_signature_and_order`, `example1_example2_protocol_instance`,
  `example2_tribonacci_table`, `example2_keyMatrix`, `example2_keyMatrix_mod37`,
  `example2_invMatrix`, `example2_invMatrix_mod37`, `example2_keyMatrix_mul_invMatrix_mod37`,
  `example2_encrypt_blocks`, `example2_decrypt_blocks`, `example2_printed_block2_decrypt_ne`.

## Source correspondence

* `KalikaFibonacciAffine.tex`, Section 2, lines 57-92: `hillDecrypt_hillEncrypt`,
  `hillEncrypt_hillDecrypt`, `hillDecrypt_blocks_encrypt`, `isUnit_det_map_zmod_of_coprime`,
  `hillDecrypt_hillEncrypt_zmod`, `hillEncrypt_hillDecrypt_zmod`.
* `KalikaFibonacciAffine.tex`, Section 2, lines 93-105: `affineDecrypt_affineEncrypt`,
  `affineEncrypt_affineDecrypt`, `isUnit_zmod26_iff_coprime`,
  `affineDecrypt_affineEncrypt_zmod26`, `affineEncrypt_affineDecrypt_zmod26`.
* `KalikaFibonacciAffine.tex`, Section 2, lines 107-113:
  `affineHillDecrypt_affineHillEncrypt`, `affineHillEncrypt_affineHillDecrypt`,
  `affineHillDecrypt_blocks_encrypt`, `affineHillEncrypt_blocks_decrypt`,
  `affineHillDecrypt_affineHillEncrypt_zmod`.
* `KalikaFibonacciAffine.tex`, Section 2.1, lines 115-136 (,
  , , line 118 footnote):
  `isPrimitiveRoot_totient_iff_least_pow_eq_one`, `isPrimitiveRoot_totient_iff_orderOf`,
  `elGamal_pow_chain`, `elGamalRecoverOrder_eq`, `elGamalSignature_pos`,
  `elGamalSharedOrder_pos`, `elGamal_publicKey_and_signature_nontrivial`.
* `KalikaFibonacciAffine.tex`, Section 4.1, lines 493-512:
  `affineHillEncrypt_multinacciQ_zpow`, `affineHillDecrypt_multinacciQ_zpow`,
  `multinacciSchemeDecrypt_encrypt`, `multinacciSchemeEncrypt_decrypt`,
  `multinacciSchemeDecrypt_blocks_encrypt`, `elGamal_multinacci_protocol_correct`.
* `KalikaFibonacciAffine.tex`, Section 4.2, lines 513-666 (, Examples 1 and 2):
  `example1_prime_37`, `example1_totient_37`, `example1_privKey_bounds`,
  `example1_primitiveRoot_5`, `example1_publicKey`, `example2_ephemeral_bounds`,
  `example2_signature_and_order`, `example1_example2_protocol_instance`,
  `example2_tribonacci_table`, `example2_keyMatrix`, `example2_keyMatrix_mod37`,
  `example2_invMatrix`, `example2_invMatrix_mod37`, `example2_keyMatrix_mul_invMatrix_mod37`,
  `example2_encrypt_blocks`, `example2_decrypt_blocks`.
* `KalikaFibonacciAffine.tex`, Section 5.3, lines 741-748: `multinacciQ_zpow_mul_neg_zmod`,
  `multinacciSchemeDecrypt_encrypt_zmod`, `multinacciSchemeEncrypt_decrypt_zmod`,
  `affineHillDecrypt_multinacciQ_zpow_encrypt_zmod`.

## Formalization Notes

* In `KalikaFibonacciAffine.tex`, Section 2, line 89, Hill decryption of $1 \times n$ row blocks
  encrypted on the right via $C_i \equiv P_i K \pmod p$ is written as left multiplication
  $K^{-1} C_i$ rather than right multiplication $C_i K^{-1}$; disproved on $Q_3$ over
  $\mathbb{Z}/5\mathbb{Z}$ in `hill_left_mulVec_ne_id` and repaired in `hillDecrypt_hillEncrypt`.
* In `KalikaFibonacciAffine.tex`, Section 4.2, line 641, the second ciphertext block substituted
  into the decryption display is printed as $[31, 25, 06]$ instead of $C_2 = [35, 29, 08]$ from
  line 585; `example2_printed_block2_decrypt_ne` proves that $[31, 25, 06]$ decrypts to
  $[11, 14, 26] \neq [11, 14, 28]$, whereas `example2_decrypt_blocks` verifies that
  $C_2 = [35, 29, 08]$ decrypts to $P_2 = [11, 14, 28]$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2003_11936

open Matrix

/-! ### Classical Hill, Affine, and Affine-Hill ciphers -/

/-- Right-multiplication Hill decryption inverts Hill encryption whenever `K.det` is a unit. -/
theorem hillDecrypt_hillEncrypt {n : ℕ} {R : Type*} [CommRing R]
    {K : Matrix (Fin n) (Fin n) R} (hK : IsUnit K.det) (P : Fin n → R) :
    hillDecrypt K (hillEncrypt K P) = P := by
  rw [hillEncrypt_def, hillDecrypt_def, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv K hK,
    Matrix.vecMul_one]

/-- Hill encryption inverts right-multiplication Hill decryption whenever `K.det` is a unit. -/
theorem hillEncrypt_hillDecrypt {n : ℕ} {R : Type*} [CommRing R]
    {K : Matrix (Fin n) (Fin n) R} (hK : IsUnit K.det) (C : Fin n → R) :
    hillEncrypt K (hillDecrypt K C) = C := by
  rw [hillDecrypt_def, hillEncrypt_def, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul K hK,
    Matrix.vecMul_one]

/-- Multi-block Hill cipher decryption recovers all $m$ plaintext blocks of length $n$. -/
theorem hillDecrypt_blocks_encrypt {m n : ℕ} {R : Type*} [CommRing R]
    {K : Matrix (Fin n) (Fin n) R} (hK : IsUnit K.det) (P : Fin m → Fin n → R) :
    (fun i ↦ hillDecrypt K (hillEncrypt K (P i))) = P := by
  funext i
  exact hillDecrypt_hillEncrypt hK (P i)

/-- If an integer matrix `K` satisfies `gcd(|det(K)|, p) = 1`, its reduction modulo `p` has unit
determinant in `ZMod p`. -/
theorem isUnit_det_map_zmod_of_coprime {n p : ℕ} {K : Matrix (Fin n) (Fin n) ℤ}
    (hcop : Nat.Coprime K.det.natAbs p) :
    IsUnit (K.map (Int.castRingHom (ZMod p))).det := by
  have hdet : (K.map (Int.castRingHom (ZMod p))).det = (K.det : ZMod p) := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (Int.castRingHom (ZMod p)) K).symm
  rw [hdet]
  have hunit : IsUnit (K.det.natAbs : ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases Int.natAbs_eq K.det with hpos | hneg
  · rw [hpos, Int.cast_natCast]
    exact hunit
  · rw [hneg, Int.cast_neg, Int.cast_natCast]
    exact hunit.neg

/-- Modular Hill cipher decryption inverts encryption over `ZMod p` for any integer key matrix `K`
whose determinant is coprime to `p`. -/
theorem hillDecrypt_hillEncrypt_zmod {n p : ℕ} {K : Matrix (Fin n) (Fin n) ℤ}
    (hcop : Nat.Coprime K.det.natAbs p) (P : Fin n → ZMod p) :
    hillDecrypt (K.map (Int.castRingHom (ZMod p)))
        (hillEncrypt (K.map (Int.castRingHom (ZMod p))) P) = P :=
  hillDecrypt_hillEncrypt (isUnit_det_map_zmod_of_coprime hcop) P

/-- Modular Hill cipher encryption inverts decryption over `ZMod p` for any integer key matrix `K`
whose determinant is coprime to `p`. -/
theorem hillEncrypt_hillDecrypt_zmod {n p : ℕ} {K : Matrix (Fin n) (Fin n) ℤ}
    (hcop : Nat.Coprime K.det.natAbs p) (C : Fin n → ZMod p) :
    hillEncrypt (K.map (Int.castRingHom (ZMod p)))
        (hillDecrypt (K.map (Int.castRingHom (ZMod p))) C) = C :=
  hillEncrypt_hillDecrypt (isUnit_det_map_zmod_of_coprime hcop) C

/-- Counterexample to left-multiplication Hill decryption on row vectors: for the invertible key
matrix $K = Q_3$ over $\mathbb{Z}/5\mathbb{Z}$ and plaintext row $P = [1, 0, 0]$, left
multiplication $K^{-1} (P K)$ does not recover $P$. -/
theorem hill_left_mulVec_ne_id :
    IsUnit (multinacciQ (ZMod 5) 3).det ∧
      (multinacciQ (ZMod 5) 3)⁻¹ *ᵥ
          hillEncrypt (multinacciQ (ZMod 5) 3) (![1, 0, 0] : Fin 3 → ZMod 5) ≠
        ![1, 0, 0] := by
  refine ⟨isUnit_det_multinacciQ (ZMod 5) (by decide), fun h ↦ ?_⟩
  rw [inv_multinacciQ (ZMod 5) (by decide), hillEncrypt_def, multinacciQ_three,
    multinacciInvQ_three] at h
  have h1 := congrFun h 1
  revert h1
  decide

/-- Affine cipher decryption $x = a^{-1}(y - b)$ inverts $y = a x + b$ in `ZMod m` when `a` is a
unit. -/
theorem affineDecrypt_affineEncrypt {m : ℕ} {a : ZMod m} (ha : IsUnit a) (b x : ZMod m) :
    affineDecrypt a b (affineEncrypt a b x) = x := by
  rw [affineEncrypt_def, affineDecrypt_def, add_sub_cancel_right, ← mul_assoc,
    ZMod.inv_mul_of_unit a ha, one_mul]

/-- Affine cipher encryption $y = a x + b$ inverts $x = a^{-1}(y - b)$ in `ZMod m` when `a` is a
unit. -/
theorem affineEncrypt_affineDecrypt {m : ℕ} {a : ZMod m} (ha : IsUnit a) (b y : ZMod m) :
    affineEncrypt a b (affineDecrypt a b y) = y := by
  rw [affineDecrypt_def, affineEncrypt_def, ← mul_assoc, ZMod.mul_inv_of_unit a ha, one_mul,
    sub_add_cancel]

/-- Unit characterization in `ZMod 26`: `(a : ZMod 26)` has a multiplicative inverse if and only
if `gcd(a, 26) = 1`. -/
theorem isUnit_zmod26_iff_coprime (a : ℕ) :
    IsUnit (a : ZMod 26) ↔ Nat.Coprime a 26 :=
  ZMod.isUnit_iff_coprime a 26

/-- Classical alphabet-26 affine cipher decryption inverts encryption whenever `gcd(a, 26) = 1`. -/
theorem affineDecrypt_affineEncrypt_zmod26 {a : ℕ} (ha : Nat.Coprime a 26) (b x : ZMod 26) :
    affineDecrypt (a : ZMod 26) b (affineEncrypt (a : ZMod 26) b x) = x :=
  affineDecrypt_affineEncrypt ((isUnit_zmod26_iff_coprime a).mpr ha) b x

/-- Classical alphabet-26 affine cipher encryption inverts decryption whenever `gcd(a, 26) = 1`. -/
theorem affineEncrypt_affineDecrypt_zmod26 {a : ℕ} (ha : Nat.Coprime a 26) (b y : ZMod 26) :
    affineEncrypt (a : ZMod 26) b (affineDecrypt (a : ZMod 26) b y) = y :=
  affineEncrypt_affineDecrypt ((isUnit_zmod26_iff_coprime a).mpr ha) b y

/-- Affine-Hill decryption $(C - B) K^{-1}$ inverts encryption $P K + B$ whenever `K.det` is a
unit. -/
theorem affineHillDecrypt_affineHillEncrypt {n : ℕ} {R : Type*} [CommRing R]
    {K : Matrix (Fin n) (Fin n) R} (hK : IsUnit K.det) (B P : Fin n → R) :
    affineHillDecrypt K B (affineHillEncrypt K B P) = P := by
  rw [affineHillEncrypt_def, affineHillDecrypt_def, add_sub_cancel_right, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv K hK, Matrix.vecMul_one]

/-- Affine-Hill encryption $P K + B$ inverts decryption $(C - B) K^{-1}$ whenever `K.det` is a
unit. -/
theorem affineHillEncrypt_affineHillDecrypt {n : ℕ} {R : Type*} [CommRing R]
    {K : Matrix (Fin n) (Fin n) R} (hK : IsUnit K.det) (B C : Fin n → R) :
    affineHillEncrypt K B (affineHillDecrypt K B C) = C := by
  rw [affineHillDecrypt_def, affineHillEncrypt_def, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul K hK, Matrix.vecMul_one, sub_add_cancel]

/-- Multi-block Affine-Hill decryption recovers every block of an $m$-block message. -/
theorem affineHillDecrypt_blocks_encrypt {m n : ℕ} {R : Type*} [CommRing R]
    {K : Matrix (Fin n) (Fin n) R} (hK : IsUnit K.det) (B : Fin n → R)
    (P : Fin m → Fin n → R) :
    (fun i ↦ affineHillDecrypt K B (affineHillEncrypt K B (P i))) = P := by
  funext i
  exact affineHillDecrypt_affineHillEncrypt hK B (P i)

/-- Multi-block Affine-Hill encryption inverts blockwise decryption on $m$ ciphertext blocks. -/
theorem affineHillEncrypt_blocks_decrypt {m n : ℕ} {R : Type*} [CommRing R]
    {K : Matrix (Fin n) (Fin n) R} (hK : IsUnit K.det) (B : Fin n → R)
    (C : Fin m → Fin n → R) :
    (fun i ↦ affineHillEncrypt K B (affineHillDecrypt K B (C i))) = C := by
  funext i
  exact affineHillEncrypt_affineHillDecrypt hK B (C i)

/-- Modular Affine-Hill decryption inverts encryption over `ZMod p` for any integer key matrix `K`
whose determinant is coprime to `p`. -/
theorem affineHillDecrypt_affineHillEncrypt_zmod {n p : ℕ} {K : Matrix (Fin n) (Fin n) ℤ}
    (hcop : Nat.Coprime K.det.natAbs p) (B P : Fin n → ZMod p) :
    affineHillDecrypt (K.map (Int.castRingHom (ZMod p))) B
        (affineHillEncrypt (K.map (Int.castRingHom (ZMod p))) B P) = P :=
  affineHillDecrypt_affineHillEncrypt (isUnit_det_map_zmod_of_coprime hcop) B P

/-! ### ElGamal key exchange and primitive-root characterizations -/

/-- Least-positive-exponent characterization of a primitive root modulo `p` for `1 < p`: `α` is a
primitive root of order `φ(p)` in `ZMod p` if and only if `α ^ φ(p) = 1` and `α ^ k ≠ 1` for all
`0 < k < φ(p)`. -/
theorem isPrimitiveRoot_totient_iff_least_pow_eq_one {p : ℕ} (hp : 1 < p) (α : ZMod p) :
    IsPrimitiveRoot α (Nat.totient p) ↔
      α ^ Nat.totient p = 1 ∧ ∀ k : ℕ, 0 < k → k < Nat.totient p → α ^ k ≠ 1 := by
  have htot : 0 < Nat.totient p := Nat.totient_pos.mpr (by omega)
  rw [IsPrimitiveRoot.iff_orderOf, orderOf_eq_iff htot]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun k hk0 hkl ↦ h2 k hkl hk0⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun k hkl hk0 ↦ h2 k hk0 hkl⟩⟩

/-- Multiplicative-order characterization of a primitive root modulo `p` for `1 < p`: `α` is a
primitive root of order `φ(p)` in `ZMod p` if and only if `orderOf α = φ(p)`. -/
theorem isPrimitiveRoot_totient_iff_orderOf {p : ℕ} (α : ZMod p) (hp : 1 < p) :
    IsPrimitiveRoot α (Nat.totient p) ↔ orderOf α = Nat.totient p := by
  have htot : 0 < Nat.totient p := Nat.totient_pos.mpr (by omega)
  rw [isPrimitiveRoot_totient_iff_least_pow_eq_one hp α, orderOf_eq_iff htot]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun k hkl hk0 ↦ h2 k hk0 hkl⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun k hk0 hkl ↦ h2 k hkl hk0⟩⟩

/-- Modular power chain underlying ElGamal shared-key recovery in `ZMod p`:
`k^D = (E₁^e)^D = (E₁^D)^e = E₂^e`. -/
theorem elGamal_pow_chain {p : ℕ} [NeZero p] (E₁ : ZMod p) (D e : ℕ) :
    (elGamalSignature E₁ e : ZMod p) ^ D = (E₁ ^ e) ^ D ∧
      (E₁ ^ e) ^ D = (E₁ ^ D) ^ e ∧
      (E₁ ^ D) ^ e = elGamalPublicSecond E₁ D ^ e := by
  rw [elGamalSignature_def, elGamalPublicSecond_def, ZMod.natCast_zmod_val]
  exact ⟨rfl, by rw [← pow_mul, mul_comm, pow_mul], rfl⟩

/-- Bob's ElGamal recovery computation `k^D mod p` equals Alice's shared matrix order `E₂^e mod p`
for every nonzero modulus `p`. -/
theorem elGamalRecoverOrder_eq {p : ℕ} [NeZero p] (E₁ : ZMod p) (D e : ℕ) :
    elGamalRecoverOrder p (elGamalSignature E₁ e) D =
      elGamalSharedOrder (elGamalPublicSecond E₁ D) e := by
  rw [elGamalRecoverOrder_def, elGamalSharedOrder_def, (elGamal_pow_chain E₁ D e).1,
    (elGamal_pow_chain E₁ D e).2.1, (elGamal_pow_chain E₁ D e).2.2]

private theorem primitiveRoot_totient_ne_zero {p : ℕ} (hp : p.Prime) {α : ZMod p}
    (hα : IsPrimitiveRoot α (Nat.totient p)) : α ≠ 0 := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have htot : Nat.totient p ≠ 0 := (Nat.totient_pos.mpr hp.pos).ne'
  intro h0
  have h1 := hα.pow_eq_one
  rw [h0, zero_pow htot] at h1
  exact zero_ne_one h1

/-- For prime `p` and any primitive root `α` of `ZMod p`, Alice's ElGamal signature `k` is strictly
positive for every exponent `e`. -/
theorem elGamalSignature_pos {p : ℕ} (hp : p.Prime) {α : ZMod p}
    (hα : IsPrimitiveRoot α (Nat.totient p)) (e : ℕ) :
    0 < elGamalSignature α e := by
  have hfp : Fact p.Prime := ⟨hp⟩
  rw [elGamalSignature_def]
  have hne : α ^ e ≠ 0 := pow_ne_zero e (primitiveRoot_totient_ne_zero hp hα)
  exact Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp hne)

/-- For prime `p` and any primitive root `α` of `ZMod p`, the ElGamal shared matrix order `λ` is
strictly positive for all exponents `D` and `e`. -/
theorem elGamalSharedOrder_pos {p : ℕ} (hp : p.Prime) {α : ZMod p}
    (hα : IsPrimitiveRoot α (Nat.totient p)) (D e : ℕ) :
    0 < elGamalSharedOrder (elGamalPublicSecond α D) e := by
  have hfp : Fact p.Prime := ⟨hp⟩
  rw [elGamalSharedOrder_def, elGamalPublicSecond_def]
  have hne : (α ^ D) ^ e ≠ 0 :=
    pow_ne_zero e (pow_ne_zero D (primitiveRoot_totient_ne_zero hp hα))
  exact Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp hne)

/-- Under the strict ElGamal exponent bounds `1 < D < φ(p)` and `1 < e < φ(p)`, the public key
component `E₂ = α^D` is distinct from `0`, `1`, and `α`, and the ephemeral signature `k` satisfies
`1 < k < p` and `(k : ZMod p) ≠ α`. -/
theorem elGamal_publicKey_and_signature_nontrivial {p : ℕ} (hp : p.Prime) {α : ZMod p}
    (hα : IsPrimitiveRoot α (Nat.totient p)) {D e : ℕ} (hD1 : 1 < D)
    (hD2 : D < Nat.totient p) (he1 : 1 < e) (he2 : e < Nat.totient p) :
    elGamalPublicSecond α D ≠ 0 ∧
      elGamalPublicSecond α D ≠ 1 ∧
      elGamalPublicSecond α D ≠ α ∧
      1 < elGamalSignature α e ∧
      elGamalSignature α e < p ∧
      (elGamalSignature α e : ZMod p) ≠ α := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have hα0 : α ≠ 0 := primitiveRoot_totient_ne_zero hp hα
  have hleast := (isPrimitiveRoot_totient_iff_least_pow_eq_one hp.one_lt α).mp hα
  have hE0 : elGamalPublicSecond α D ≠ 0 := by
    rw [elGamalPublicSecond_def]
    exact pow_ne_zero D hα0
  have hE1 : elGamalPublicSecond α D ≠ 1 := by
    rw [elGamalPublicSecond_def]
    exact hleast.2 D (by omega) hD2
  have hEα : elGamalPublicSecond α D ≠ α := by
    rw [elGamalPublicSecond_def]
    intro hEq
    have hsub : α ^ (D - 1) * α = 1 * α := by
      rw [one_mul, ← pow_succ, show D - 1 + 1 = D by omega, hEq]
    exact hleast.2 (D - 1) (by omega) (by omega) (mul_right_cancel₀ hα0 hsub)
  have hk_ne1 : α ^ e ≠ 1 := hleast.2 e (by omega) he2
  have hk_pos : 0 < elGamalSignature α e := elGamalSignature_pos hp hα e
  have hk_ne_one_nat : elGamalSignature α e ≠ 1 := by
    rw [elGamalSignature_def]
    intro hv
    apply hk_ne1
    have hcast : ((α ^ e).val : ZMod p) = (1 : ℕ) := congrArg Nat.cast hv
    simpa [ZMod.natCast_zmod_val] using hcast
  have hk_lt : elGamalSignature α e < p := by
    rw [elGamalSignature_def]
    exact ZMod.val_lt (α ^ e)
  have hk_ne_α : (elGamalSignature α e : ZMod p) ≠ α := by
    rw [elGamalSignature_def, ZMod.natCast_zmod_val]
    intro hEq
    have hsub : α ^ (e - 1) * α = 1 * α := by
      rw [one_mul, ← pow_succ, show e - 1 + 1 = e by omega, hEq]
    exact hleast.2 (e - 1) (by omega) (by omega) (mul_right_cancel₀ hα0 hsub)
  exact ⟨hE0, hE1, hEα, by omega, hk_lt, hk_ne_α⟩

/-! ### Proposed Multinacci-Affine-Hill scheme and $\mathbb{Z}/n\mathbb{Z}$ generalization -/

/-- Affine-Hill encryption with key matrix $Q_\lambda^k$ coincides with `multinacciSchemeEncrypt`
using the explicit multinacci entry matrix for all $\lambda \ge 1$ and $k \in \mathbb{Z}$. -/
theorem affineHillEncrypt_multinacciQ_zpow {R : Type*} [CommRing R] {lam : ℕ} (hlam : 0 < lam)
    (k : ℤ) (B P : Fin lam → R) :
    affineHillEncrypt (multinacciQ R lam ^ k) B P = multinacciSchemeEncrypt lam k B P := by
  rw [affineHillEncrypt_def, multinacciSchemeEncrypt_def, multinacciQ_zpow R hlam k]

/-- Affine-Hill decryption with key matrix $Q_\lambda^k$ coincides with `multinacciSchemeDecrypt`
using the negative-index multinacci entry matrix for all $\lambda \ge 1$ and $k \in \mathbb{Z}$. -/
theorem affineHillDecrypt_multinacciQ_zpow {R : Type*} [CommRing R] {lam : ℕ} (hlam : 0 < lam)
    (k : ℤ) (B C : Fin lam → R) :
    affineHillDecrypt (multinacciQ R lam ^ k) B C = multinacciSchemeDecrypt lam k B C := by
  rw [affineHillDecrypt_def, multinacciSchemeDecrypt_def, inv_multinacciQ_zpow R hlam k,
    multinacciQ_zpow R hlam (-k)]

/-- Decryption inverts encryption in the multinacci Affine-Hill scheme over any commutative ring
`R` for all $\lambda \ge 1$ and $k \in \mathbb{Z}$. -/
theorem multinacciSchemeDecrypt_encrypt {R : Type*} [CommRing R] {lam : ℕ} (hlam : 0 < lam)
    (k : ℤ) (B P : Fin lam → R) :
    multinacciSchemeDecrypt lam k B (multinacciSchemeEncrypt lam k B P) = P := by
  rw [multinacciSchemeEncrypt_def, multinacciSchemeDecrypt_def, add_sub_cancel_right,
    Matrix.vecMul_vecMul, multinacciKeyMod_mul_neg R hlam k, Matrix.vecMul_one]

/-- Encryption inverts decryption in the multinacci Affine-Hill scheme over any commutative ring
`R` for all $\lambda \ge 1$ and $k \in \mathbb{Z}$. -/
theorem multinacciSchemeEncrypt_decrypt {R : Type*} [CommRing R] {lam : ℕ} (hlam : 0 < lam)
    (k : ℤ) (B C : Fin lam → R) :
    multinacciSchemeEncrypt lam k B (multinacciSchemeDecrypt lam k B C) = C := by
  rw [multinacciSchemeDecrypt_def, multinacciSchemeEncrypt_def, Matrix.vecMul_vecMul,
    multinacciKeyMod_neg_mul R hlam k, Matrix.vecMul_one, sub_add_cancel]

/-- Multi-block decryption inverts multi-block encryption in the multinacci Affine-Hill scheme
over any commutative ring `R`. -/
theorem multinacciSchemeDecrypt_blocks_encrypt {R : Type*} [CommRing R] {m lam : ℕ}
    (hlam : 0 < lam) (k : ℤ) (B : Fin lam → R) (P : Fin m → Fin lam → R) :
    (fun i ↦ multinacciSchemeDecrypt lam k B (multinacciSchemeEncrypt lam k B (P i))) = P := by
  funext i
  exact multinacciSchemeDecrypt_encrypt hlam k B (P i)

/-- Over any residue ring `ZMod n` (without assuming `n` is prime), $Q_\lambda^k$ and
$Q_\lambda^{-k}$ satisfy $Q_\lambda^k Q_\lambda^{-k} = I_\lambda$ whenever $\lambda \ge 1$. -/
theorem multinacciQ_zpow_mul_neg_zmod (n : ℕ) {lam : ℕ} (hlam : 0 < lam) (k : ℤ) :
    multinacciQ (ZMod n) lam ^ k * multinacciQ (ZMod n) lam ^ (-k) = 1 := by
  rw [multinacciQ_zpow (ZMod n) hlam k, multinacciQ_zpow (ZMod n) hlam (-k),
    multinacciKeyMod_mul_neg (ZMod n) hlam k]

/-- Over any residue ring `ZMod n` ($n \in \mathbb{N}$), multinacci Affine-Hill decryption inverts
encryption without requiring `ZMod n` to be a field. -/
theorem multinacciSchemeDecrypt_encrypt_zmod (n : ℕ) {lam : ℕ} (hlam : 0 < lam) (k : ℤ)
    (B P : Fin lam → ZMod n) :
    multinacciSchemeDecrypt lam k B (multinacciSchemeEncrypt lam k B P) = P :=
  multinacciSchemeDecrypt_encrypt hlam k B P

/-- Over any residue ring `ZMod n` ($n \in \mathbb{N}$), multinacci Affine-Hill encryption inverts
decryption without requiring `ZMod n` to be a field. -/
theorem multinacciSchemeEncrypt_decrypt_zmod (n : ℕ) {lam : ℕ} (hlam : 0 < lam) (k : ℤ)
    (B C : Fin lam → ZMod n) :
    multinacciSchemeEncrypt lam k B (multinacciSchemeDecrypt lam k B C) = C :=
  multinacciSchemeEncrypt_decrypt hlam k B C

/-- Over any residue ring `ZMod n` ($n \in \mathbb{N}$), Affine-Hill decryption with key matrix
$Q_\lambda^k$ recovers every plaintext block encrypted under $Q_\lambda^k$. -/
theorem affineHillDecrypt_multinacciQ_zpow_encrypt_zmod (n : ℕ) {lam : ℕ} (hlam : 0 < lam)
    (k : ℤ) (B P : Fin lam → ZMod n) :
    affineHillDecrypt (multinacciQ (ZMod n) lam ^ k) B
        (affineHillEncrypt (multinacciQ (ZMod n) lam ^ k) B P) = P :=
  affineHillDecrypt_affineHillEncrypt
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_multinacciQ_zpow (ZMod n) hlam k)) B P

/-- End-to-end correctness of the ElGamal key-exchange and Multinacci-Affine-Hill protocol: for
prime `p`, primitive root `α` modulo `p`, private key `1 < D < φ(p)`, and ephemeral exponent `e`,
the derived matrix order `λ` is positive, Bob's recovered order `k^D mod p` equals `λ`, the key
matrix $Q_\lambda^k$ over `ZMod p` has unit determinant, and both `affineHillDecrypt` and
`multinacciSchemeDecrypt` recover every plaintext block `P`. -/
theorem elGamal_multinacci_protocol_correct {p : ℕ} (hp : p.Prime) {α : ZMod p}
    (hα : IsPrimitiveRoot α (Nat.totient p)) {D e : ℕ} (hD1 : 1 < D)
    (hD2 : D < Nat.totient p) :
    let E₂ := elGamalPublicSecond α D
    let k := elGamalSignature α e
    let lam := elGamalSharedOrder E₂ e
    0 < lam ∧
      elGamalRecoverOrder p k D = lam ∧
      IsUnit (multinacciQ (ZMod p) lam ^ (k : ℤ)).det ∧
      ∀ B P : Fin lam → ZMod p,
        affineHillDecrypt (multinacciQ (ZMod p) lam ^ (k : ℤ)) B
            (affineHillEncrypt (multinacciQ (ZMod p) lam ^ (k : ℤ)) B P) = P ∧
          multinacciSchemeDecrypt lam (k : ℤ) B
            (multinacciSchemeEncrypt lam (k : ℤ) B P) = P := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have htot_gt : 1 < Nat.totient p := lt_trans hD1 hD2
  have hα0 : α ≠ 0 := by
    intro h0
    have h1 := hα.pow_eq_one
    rw [h0, zero_pow (by omega : Nat.totient p ≠ 0)] at h1
    exact zero_ne_one h1
  dsimp only
  have hlam : 0 < elGamalSharedOrder (elGamalPublicSecond α D) e := by
    rw [elGamalSharedOrder_def, elGamalPublicSecond_def]
    have hne : (α ^ D) ^ e ≠ 0 := pow_ne_zero e (pow_ne_zero D hα0)
    exact Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp hne)
  have hdet :
      IsUnit
        (multinacciQ (ZMod p) (elGamalSharedOrder (elGamalPublicSecond α D) e) ^
          (elGamalSignature α e : ℤ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_multinacciQ_zpow (ZMod p) hlam (elGamalSignature α e : ℤ))
  refine ⟨hlam, elGamalRecoverOrder_eq α D e, hdet, fun B P ↦ ?_⟩
  exact ⟨affineHillDecrypt_affineHillEncrypt hdet B P,
    multinacciSchemeDecrypt_encrypt hlam (elGamalSignature α e : ℤ) B P⟩

/-! ### Worked numerical examples ($p = 37$, $\alpha = 5$, $D = 13$, $e = 22$, `HELLO2019`) -/

/-- Primality of the alphabet modulus `p = 37`. -/
theorem example1_prime_37 : Nat.Prime 37 := by
  norm_num

/-- Euler's totient value `φ(37) = 36`. -/
theorem example1_totient_37 : Nat.totient 37 = 36 := by
  rw [Nat.totient_prime example1_prime_37]

/-- Bob's private key `D = 13` satisfies `1 < 13 < φ(37)`. -/
theorem example1_privKey_bounds : 1 < 13 ∧ 13 < Nat.totient 37 := by
  rw [example1_totient_37]
  decide

/-- `α = 5` is a primitive root modulo `37` of order `φ(37) = 36`. -/
theorem example1_primitiveRoot_5 : IsPrimitiveRoot (5 : ZMod 37) (Nat.totient 37) := by
  rw [example1_totient_37, IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : (5 : ZMod 37) ^ (l % 36) = 1 := by
    have hdiv : l = 36 * (l / 36) + l % 36 := (Nat.div_add_mod l 36).symm
    rw [hdiv, pow_add, pow_mul, show (5 : ZMod 37) ^ 36 = 1 by decide, one_pow, one_mul] at hl
    exact hl
  have hfin : ∀ r : Fin 36, (5 : ZMod 37) ^ (r : ℕ) = 1 → (r : ℕ) = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (hfin ⟨l % 36, Nat.mod_lt l (by decide)⟩ hmod)

/-- Bob's second public-key component is $E_2 = 5^{13} \equiv 13 \pmod{37}$. -/
theorem example1_publicKey : elGamalPublicSecond (5 : ZMod 37) 13 = 13 := by
  rw [elGamalPublicSecond_def]
  decide

/-- Alice's ephemeral exponent `e = 22` satisfies `1 < 22 < φ(37)`. -/
theorem example2_ephemeral_bounds : 1 < 22 ∧ 22 < Nat.totient 37 := by
  rw [example1_totient_37]
  decide

/-- Alice's signature $k = 5^{22} \bmod 37 = 4$, Alice's shared matrix order
$\lambda = 13^{22} \bmod 37 = 3$, and Bob's recovered order $4^{13} \bmod 37 = 3$. -/
theorem example2_signature_and_order :
    elGamalSignature (5 : ZMod 37) 22 = 4 ∧
      elGamalSharedOrder (13 : ZMod 37) 22 = 3 ∧
      elGamalRecoverOrder 37 4 13 = 3 := by
  rw [elGamalSignature_def, elGamalSharedOrder_def, elGamalRecoverOrder_def]
  decide

/-- Concrete instantiation of `elGamal_multinacci_protocol_correct` on the worked parameter tuple
`(p, α, D, e) = (37, 5, 13, 22)`, witnessing joint satisfiability of all protocol hypotheses. -/
theorem example1_example2_protocol_instance :
    let E₂ := elGamalPublicSecond (5 : ZMod 37) 13
    let k := elGamalSignature (5 : ZMod 37) 22
    let lam := elGamalSharedOrder E₂ 22
    0 < lam ∧
      elGamalRecoverOrder 37 k 13 = lam ∧
      IsUnit (multinacciQ (ZMod 37) lam ^ (k : ℤ)).det ∧
      ∀ B P : Fin lam → ZMod 37,
        affineHillDecrypt (multinacciQ (ZMod 37) lam ^ (k : ℤ)) B
            (affineHillEncrypt (multinacciQ (ZMod 37) lam ^ (k : ℤ)) B P) = P ∧
          multinacciSchemeDecrypt lam (k : ℤ) B
            (multinacciSchemeEncrypt lam (k : ℤ) B P) = P :=
  elGamal_multinacci_protocol_correct example1_prime_37 example1_primitiveRoot_5
    example1_privKey_bounds.1 example1_privKey_bounds.2

/-- Bilateral Tribonacci values `multinacci 3 n` for `-8 ≤ n ≤ 8`. -/
theorem example2_tribonacci_table :
    List.map (multinacci 3) [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8] =
      [-8, 4, 1, -3, 2, 0, -1, 1, 0, 0, 1, 1, 2, 4, 7, 13, 24] := by
  have hf0 : multinacci 3 0 = 0 := multinacci_eq_zero_of_lt (lam := 3) (n := 0) (by decide)
  have hf1 : multinacci 3 1 = 0 := multinacci_eq_zero_of_lt (lam := 3) (n := 1) (by decide)
  have hf2 : multinacci 3 2 = 1 := by simpa using multinacci_sub_one (lam := 3) (by decide)
  have hr (n : ℤ) := multinacci_three_add_three n
  have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3; have h4 := hr 4
  have h5 := hr 5; have hm1 := hr (-1); have hm2 := hr (-2); have hm3 := hr (-3)
  have hm4 := hr (-4); have hm5 := hr (-5); have hm6 := hr (-6); have hm7 := hr (-7)
  have hm8 := hr (-8)
  norm_num at h0 h1 h2 h3 h4 h5 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8
  simp only [List.map, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hf0, hf1, hf2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Explicit $3 \times 3$ integer encryption key matrix $K = Q_3^4$. -/
theorem example2_keyMatrix :
    multinacciEntryMatrix 3 4 = Matrix.of ![![7, 6, 4], ![4, 3, 2], ![2, 2, 1]] := by
  have ht := example2_tribonacci_table
  simp only [List.map, List.cons.injEq, and_true] at ht
  rcases ht with ⟨_, _, _, _, _, _, _, _, _, _, hf2, hf3, hf4, hf5, hf6, _, _⟩
  rw [multinacciEntryMatrix_three 4]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hf2, hf3, hf4, hf5, hf6]

/-- Reduction of the encryption key matrix $K = Q_3^4$ modulo `37`. -/
theorem example2_keyMatrix_mod37 :
    multinacciKeyMod (ZMod 37) 3 4 = Matrix.of ![![7, 6, 4], ![4, 3, 2], ![2, 2, 1]] := by
  rw [multinacciKeyMod_def, example2_keyMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit $3 \times 3$ integer decryption key matrix $K^* = Q_3^{-4}$. -/
theorem example2_invMatrix :
    multinacciEntryMatrix 3 (-4) = Matrix.of ![![-1, 2, 0], ![0, -1, 2], ![2, -2, -3]] := by
  have ht := example2_tribonacci_table
  simp only [List.map, List.cons.injEq, and_true] at ht
  rcases ht with ⟨_, _, hfm6, hfm5, hfm4, hfm3, hfm2, _, _, _, _, _, _, _, _, _, _⟩
  rw [multinacciEntryMatrix_three (-4)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hfm2, hfm3, hfm4, hfm5, hfm6]

/-- Reduction of the decryption key matrix $K^* = Q_3^{-4}$ modulo `37`. -/
theorem example2_invMatrix_mod37 :
    multinacciKeyMod (ZMod 37) 3 (-4) = Matrix.of ![![36, 2, 0], ![0, 36, 2], ![2, 35, 34]] := by
  rw [multinacciKeyMod_def, example2_invMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit verification of $K \cdot K^* \equiv I_3 \pmod{37}$ for $K = Q_3^4$ and
$K^* = Q_3^{-4}$. -/
theorem example2_keyMatrix_mul_invMatrix_mod37 :
    multinacciKeyMod (ZMod 37) 3 4 * multinacciKeyMod (ZMod 37) 3 (-4) = 1 :=
  multinacciKeyMod_mul_neg (ZMod 37) (by decide) 4

/-- Encryption of the three `HELLO2019` blocks `P₁ = [7, 4, 11]`, `P₂ = [11, 14, 28]`, and
`P₃ = [26, 27, 35]` under $K = Q_3^4$ and shift `B = [31, 13, 19]` modulo `37`, yielding
`C₁ = [7, 15, 29]`, `C₂ = [35, 29, 8]`, and `C₃ = [21, 24, 27]` (`HP393IVY1`). -/
theorem example2_encrypt_blocks :
    multinacciSchemeEncrypt 3 4 (![31, 13, 19] : Fin 3 → ZMod 37) ![7, 4, 11] =
        ![7, 15, 29] ∧
      multinacciSchemeEncrypt 3 4 (![31, 13, 19] : Fin 3 → ZMod 37) ![11, 14, 28] =
        ![35, 29, 8] ∧
      multinacciSchemeEncrypt 3 4 (![31, 13, 19] : Fin 3 → ZMod 37) ![26, 27, 35] =
        ![21, 24, 27] := by
  simp only [multinacciSchemeEncrypt_def, example2_keyMatrix_mod37]
  refine ⟨?_, ?_, ?_⟩ <;> (ext j; fin_cases j <;> decide)

/-- Decryption of the ciphertext blocks `C₁ = [7, 15, 29]`, `C₂ = [35, 29, 8]`, and
`C₃ = [21, 24, 27]` under $K^* = Q_3^{-4}$ and shift `B = [31, 13, 19]` modulo `37`, recovering
`P₁ = [7, 4, 11]`, `P₂ = [11, 14, 28]`, and `P₃ = [26, 27, 35]` (`HELLO2019`). -/
theorem example2_decrypt_blocks :
    multinacciSchemeDecrypt 3 4 (![31, 13, 19] : Fin 3 → ZMod 37) ![7, 15, 29] =
        ![7, 4, 11] ∧
      multinacciSchemeDecrypt 3 4 (![31, 13, 19] : Fin 3 → ZMod 37) ![35, 29, 8] =
        ![11, 14, 28] ∧
      multinacciSchemeDecrypt 3 4 (![31, 13, 19] : Fin 3 → ZMod 37) ![21, 24, 27] =
        ![26, 27, 35] := by
  rcases example2_encrypt_blocks with ⟨h1, h2, h3⟩
  rw [← h1, ← h2, ← h3]
  exact ⟨multinacciSchemeDecrypt_encrypt (by decide) 4 _ _,
    multinacciSchemeDecrypt_encrypt (by decide) 4 _ _,
    multinacciSchemeDecrypt_encrypt (by decide) 4 _ _⟩

/-- Decrypting the vector `[31, 25, 6]` with $K^* = Q_3^{-4}$ and shift `B = [31, 13, 19]` modulo
`37` yields `[11, 14, 26]`, which is distinct from `P₂ = [11, 14, 28]`. -/
theorem example2_printed_block2_decrypt_ne :
    multinacciSchemeDecrypt 3 4 (![31, 13, 19] : Fin 3 → ZMod 37) ![31, 25, 6] =
        ![11, 14, 26] ∧
      (![11, 14, 26] : Fin 3 → ZMod 37) ≠ ![11, 14, 28] := by
  refine ⟨?_, ?_⟩
  · rw [multinacciSchemeDecrypt_def, example2_invMatrix_mod37]
    ext j
    fin_cases j <;> decide
  · intro h
    have h2 := congrFun h 2
    revert h2
    decide

end Papers.arxiv_2003_11936
