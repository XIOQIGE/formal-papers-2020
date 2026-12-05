module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides Dasso, Ana Funes, Daniel Riesco,
   Germán Montejano, "Computing Power, Key Length and Cryptanalysis. An Unending Battle?",
   arXiv:2011.00985, https://arxiv.org/abs/2011.00985. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.RSAAttacks
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# RSA Cryptosystem, Jevons' Factorization, and Factoring Attacks

Formalizes Sections 1, 2, and 3.2 (Equations (1) and (3), and the unnumbered Section 2
decryption equation) of Aristides Dasso, Ana Funes, Daniel Riesco, and Germán Montejano,
"Computing Power, Key Length and Cryptanalysis. An Unending Battle?" (`arXiv:2011.00985`).

## Main definitions

* `Papers.arxiv_2011_00985.jevonsNumber`, `jevonsPrime₁`, `jevonsPrime₂`:
  W. S. Jevons' 1874 semiprime `8,616,460,799 = 89,681 × 96,079` (Section 1).
* `Papers.arxiv_2011_00985.RSAPublicKey`, `RSADesc`, `rsaEncrypt`, `rsaDecrypt`:
  re-exports of the canonical `CslibFrontier` RSA carriers (`RSATrapdoor`) matching Section 2.
* `Papers.arxiv_2011_00985.securityLevelSteps`:
  security level `b ↦ 2 ^ b` (Section 3, Table 1).
* `Papers.arxiv_2011_00985.recoverPrivateExponent`:
  deterministic private-exponent recovery `e⁻¹ mod ((p - 1) * (q - 1))` from factors `p, q`
  (Section 3.2, Equation (3)).
* `Papers.arxiv_2011_00985.jevonsRSADesc`:
  concrete non-degenerate RSA key pair on Jevons' primes with public exponent `e = 65537`.

## Main results

* `jevonsPrime₁_prime`, `jevonsPrime₂_prime`, `jevons_factorization`,
  `jevons_unique_nontrivial_factorization`: complete verified factorization of Jevons' number.
* `rsa_totient_eq`, `rsa_decryption_coprime`, `rsa_decrypt_encrypt`, `rsa_encrypt_decrypt`,
  `rsa_encrypt_bijective`, `rsa_zmod_decrypt_encrypt`, `rsa_zmod_encrypt_decrypt`:
  correctness and bijectivity of RSA encryption/decryption (Section 2, Equation (1) and the
  unnumbered decryption equation).
* `factoring_attack_recovers_private_key`, `factoring_attack_decrypts`,
  `factoring_attack_decrypts_zmod`: deterministic 3-step factoring attack (Section 3.2, Eq. (3)).
* `rsa_factoring_reduction_prob`, `rsa_oneWay_implies_factoringHard`,
  `rsa_totientHard_iff_factoringHard`: probabilistic polynomial-time factoring-to-RSA reductions
  delegated directly to `CslibFrontier.Crypto.Computational.RSAAttacks`.
-/

public section

namespace Papers.arxiv_2011_00985

open Cslib.Crypto

/-! ### Fast modular exponentiation helper for Pratt primality certificates -/

private def modPowFuel (a e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 =>
    if e = 0 then
      1 % m
    else
      let half := modPowFuel a (e / 2) m k
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private theorem modPowFuel_eq (a m : ℕ) :
    ∀ k e, e < 2 ^ k → modPowFuel a e m k = a ^ e % m
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0
    simp [modPowFuel]
  | k + 1, e, he => by
    unfold modPowFuel
    split_ifs with h0 hpar
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
      rw [modPowFuel_eq a m k (e / 2) hlt]
      have hdecomp : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [hdecomp, pow_add]
      rw [Nat.mul_mod]
    · have hlt : e / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
      rw [modPowFuel_eq a m k (e / 2) hlt]
      have hdecomp : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [hdecomp, pow_succ, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]

private theorem zmod_pow_eq_one_of_modPowFuel {p a e k : ℕ}
    (hk : e < 2 ^ k) (h : modPowFuel a e p k = 1 % p) : (a : ZMod p) ^ e = 1 := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← modPowFuel_eq a p k e hk, h, ZMod.natCast_mod,
    Nat.cast_one]

private theorem zmod_pow_ne_one_of_modPowFuel {p a e k : ℕ}
    (hp : 1 < p) (hk : e < 2 ^ k) (h : modPowFuel a e p k ≠ 1) : (a : ZMod p) ^ e ≠ 1 := by
  have : Fact (1 < p) := ⟨hp⟩
  intro heq
  apply h
  rw [modPowFuel_eq a p k e hk]
  have h1 : ((a ^ e % p : ℕ) : ZMod p) = (1 : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_pow, heq]
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_one] at h2
  exact h2

/-! ### Section 1: Jevons' Semiprime Factorization (1874) -/

/-- W. S. Jevons' 1874 challenge composite `8,616,460,799` (Section 1). -/
@[expose] def jevonsNumber : ℕ := 8616460799

/-- The smaller prime factor `89,681` of Jevons' number. -/
@[expose] def jevonsPrime₁ : ℕ := 89681

/-- The larger prime factor `96,079` of Jevons' number. -/
@[expose] def jevonsPrime₂ : ℕ := 96079

/-- Primality of `jevonsPrime₁ = 89,681`, proved via Lucas' primality test with base `3` and
prime factorization `89,680 = 2⁴ · 5 · 19 · 59`. -/
theorem jevonsPrime₁_prime : Nat.Prime jevonsPrime₁ := by
  apply lucas_primality 89681 (3 : ZMod 89681)
  · exact zmod_pow_eq_one_of_modPowFuel (k := 17) (by norm_num) rfl
  · intro q hq hdvd
    have hfac : (89681 - 1 : ℕ) = 2 ^ 4 * 5 * 19 * 59 := by norm_num
    rw [hfac] at hdvd
    have hmem : q = 2 ∨ q = 5 ∨ q = 19 ∨ q = 59 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h59
      · rcases hq.dvd_mul.mp h1 with h2 | h19
        · rcases hq.dvd_mul.mp h2 with h2pow | h5
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
              (hq.dvd_of_dvd_pow h2pow))
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h19)))
      · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h59)))
    rcases hmem with rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_modPowFuel (k := 17) (by omega) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_modPowFuel (k := 17) (by omega) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_modPowFuel (k := 17) (by omega) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_modPowFuel (k := 17) (by omega) (by norm_num) (by decide)

/-- Primality of `jevonsPrime₂ = 96,079`, proved via Lucas' primality test with base `3` and
prime factorization `96,078 = 2 · 3 · 67 · 239`. -/
theorem jevonsPrime₂_prime : Nat.Prime jevonsPrime₂ := by
  apply lucas_primality 96079 (3 : ZMod 96079)
  · exact zmod_pow_eq_one_of_modPowFuel (k := 17) (by norm_num) rfl
  · intro q hq hdvd
    have hfac : (96079 - 1 : ℕ) = 2 * 3 * 67 * 239 := by norm_num
    rw [hfac] at hdvd
    have hmem : q = 2 ∨ q = 3 ∨ q = 67 ∨ q = 239 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h239
      · rcases hq.dvd_mul.mp h1 with h2 | h67
        · rcases hq.dvd_mul.mp h2 with h2' | h3
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2')
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h67)))
      · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h239)))
    rcases hmem with rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_modPowFuel (k := 17) (by omega) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_modPowFuel (k := 17) (by omega) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_modPowFuel (k := 17) (by omega) (by norm_num) (by decide)
    · exact zmod_pow_ne_one_of_modPowFuel (k := 17) (by omega) (by norm_num) (by decide)

/-- Jevons' composite equals the product of its two prime factors `89,681 × 96,079`
(Section 1). -/
theorem jevons_factorization : jevonsPrime₁ * jevonsPrime₂ = jevonsNumber := by
  norm_num [jevonsPrime₁, jevonsPrime₂, jevonsNumber]

/-- `89,681 × 96,079` is the unique ordered nontrivial factorization of Jevons' number. -/
theorem jevons_unique_nontrivial_factorization {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hab : a ≤ b) (hmul : a * b = jevonsNumber) :
    a = jevonsPrime₁ ∧ b = jevonsPrime₂ := by
  have hprod : a * b = jevonsPrime₁ * jevonsPrime₂ := hmul.trans jevons_factorization.symm
  have hdvd : jevonsPrime₁ ∣ a * b := ⟨jevonsPrime₂, hprod⟩
  rcases jevonsPrime₁_prime.dvd_mul.mp hdvd with hda | hdb
  · rcases hda with ⟨k, rfl⟩
    have hkb : k * b = jevonsPrime₂ := by
      have := hprod
      rw [mul_assoc] at this
      exact Nat.eq_of_mul_eq_mul_left jevonsPrime₁_prime.pos this
    rcases (Nat.dvd_prime jevonsPrime₂_prime).mp ⟨b, hkb.symm⟩ with rfl | rfl
    · simp only [one_mul] at hkb
      exact ⟨mul_one _, hkb⟩
    · have hb1 : b = 1 := by nlinarith [jevonsPrime₂_prime.pos]
      omega
  · rcases hdb with ⟨k, rfl⟩
    have hka : a * k = jevonsPrime₂ := by
      have := hprod
      rw [mul_left_comm] at this
      exact Nat.eq_of_mul_eq_mul_left jevonsPrime₁_prime.pos this
    rcases (Nat.dvd_prime jevonsPrime₂_prime).mp ⟨k, hka.symm⟩ with rfl | rfl
    · omega
    · have hk1 : k = 1 := by nlinarith [jevonsPrime₂_prime.pos]
      subst hk1
      have : jevonsPrime₂ ≤ jevonsPrime₁ := by simpa using hab
      norm_num [jevonsPrime₁, jevonsPrime₂] at this

/-- Euler's totient of Jevons' number equals `(89,681 - 1) * (96,079 - 1)`. -/
theorem jevons_totient :
    Nat.totient jevonsNumber = (jevonsPrime₁ - 1) * (jevonsPrime₂ - 1) := by
  rw [← jevons_factorization,
    Nat.totient_mul ((Nat.coprime_primes jevonsPrime₁_prime jevonsPrime₂_prime).mpr (by decide)),
    Nat.totient_prime jevonsPrime₁_prime, Nat.totient_prime jevonsPrime₂_prime]

/-! ### Section 2: Asymmetric Encryption — RSA (Equation (1) and Unnumbered Decryption Equation) -/

/-- RSA public key `k_pub = (n, e)` (Section 2), reusing `Cslib.Crypto`. -/
abbrev RSAPublicKey := Cslib.Crypto.RSAPublicKey

/-- Full RSA key parameters `(p, q, e, d)` with distinct primes `p, q`, `gcd(e, φ(n)) = 1`, and
`e * d ≡ 1 [MOD φ(n)]` (Section 2 & Eq. (3)), reusing `Cslib.Crypto.RSADesc`. -/
abbrev RSADesc := Cslib.Crypto.RSADesc

/-- RSA encryption function `C = e(M) = M^e mod n` (Section 2, Eq. (1)). -/
abbrev rsaEncrypt : ℕ → ℕ → ℕ → ℕ := Cslib.Crypto.rsaEval

/-- RSA decryption function `M = d(C) = C^d mod n` (Section 2, unnumbered decryption equation). -/
abbrev rsaDecrypt : ℕ → ℕ → ℕ → ℕ := Cslib.Crypto.rsaInvert

/-- Euler's totient of an RSA modulus `n = p * q` for distinct primes `p, q` equals
`Φ(n) = (p - 1) * (q - 1)` (Section 2). -/
theorem rsa_totient_eq (desc : RSADesc) : Nat.totient desc.modulus = desc.totient := by
  rw [RSADesc.modulus,
    Nat.totient_mul ((Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq),
    Nat.totient_prime desc.hp, Nat.totient_prime desc.hq]

/-- Distinctness `p ≠ q` is necessary for the formula `Φ(p * q) = (p - 1) * (q - 1)`:
for `p = q` prime, `φ(p * p) = p * (p - 1) ≠ (p - 1) * (p - 1)`. -/
theorem totient_prime_sq_ne {p : ℕ} (hp : p.Prime) :
    Nat.totient (p * p) ≠ (p - 1) * (p - 1) := by
  intro h
  rw [← sq, Nat.totient_prime_pow hp (by omega), show 2 - 1 = 1 by omega, pow_one] at h
  have hp2 : 2 ≤ p := hp.two_le
  have heq : p = p - 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) h
  omega

/-- The RSA private exponent `d` is relatively prime to `Φ(n) = (p - 1) * (q - 1)`
(Section 2). -/
theorem rsa_decryption_coprime (desc : RSADesc) : Nat.Coprime desc.d desc.totient := by
  refine Nat.coprime_of_dvd fun r hr hrd hrφ => ?_
  have h1 : r ∣ desc.e * desc.d := dvd_mul_of_dvd_right hrd desc.e
  have hmod : desc.e * desc.d ≡ 1 [MOD r] := desc.hed.of_dvd hrφ
  rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_of_lt hr.one_lt] at hmod
  exact zero_ne_one hmod

/-- RSA decryption inverts encryption on residues `M < n` (Section 2). -/
theorem rsa_decrypt_encrypt (desc : RSADesc) {M : ℕ} (hM : M < desc.modulus) :
    rsaDecrypt desc.modulus desc.d (rsaEncrypt desc.modulus desc.e M) = M :=
  Cslib.Crypto.rsaInvert_rsaEval desc hM

/-- RSA encryption inverts decryption on ciphertexts `C < n` (Section 2). -/
theorem rsa_encrypt_decrypt (desc : RSADesc) {C : ℕ} (hC : C < desc.modulus) :
    rsaEncrypt desc.modulus desc.e (rsaDecrypt desc.modulus desc.d C) = C :=
  Cslib.Crypto.rsaEval_rsaInvert desc hC

/-- RSA encryption `M ↦ M^e mod n` is a bijection on `Fin n` (Section 2). -/
theorem rsa_encrypt_bijective (desc : RSADesc) : Function.Bijective desc.publicKey.eval :=
  Cslib.Crypto.rsaEval_bijective_fin desc

/-- RSA decryption inverts encryption directly in `ZMod n` for all `M ∈ ℤ_n`
(Section 2). -/
theorem rsa_zmod_decrypt_encrypt (desc : RSADesc) (M : ZMod desc.modulus) :
    (M ^ desc.e) ^ desc.d = M := by
  rw [← pow_mul]
  have h := Cslib.Crypto.rsa_pow_mul_modEq desc M.val
  rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val] at h

/-- RSA encryption inverts decryption directly in `ZMod n` for all `C ∈ ℤ_n`
(Section 2). -/
theorem rsa_zmod_encrypt_decrypt (desc : RSADesc) (C : ZMod desc.modulus) :
    (C ^ desc.d) ^ desc.e = C := by
  rw [← pow_mul, mul_comm]
  have h := Cslib.Crypto.rsa_pow_mul_modEq desc C.val
  rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.natCast_zmod_val] at h

/-- Concrete non-degenerate intended-domain RSA key built on Jevons' primes
`p = 89,681`, `q = 96,079` with standard public exponent `e = 65,537` and private exponent
`d = 4,548,008,033`. -/
@[expose] def jevonsRSADesc : RSADesc where
  p := jevonsPrime₁
  q := jevonsPrime₂
  e := 65537
  d := 4548008033
  hp := jevonsPrime₁_prime
  hq := jevonsPrime₂_prime
  hpq := by decide
  he := by decide
  hed := by decide

/-- Jevons' RSA instance has modulus equal to Jevons' 1874 semiprime `8,616,460,799`. -/
theorem jevonsRSADesc_modulus : jevonsRSADesc.modulus = jevonsNumber :=
  jevons_factorization

/-! ### Section 3: Security Levels and Factoring Attacks on RSA (Equation (3)) -/

/-- An algorithm has security level `b` bits when the best known attack requires `2^b` steps
(Section 3, citing Paar & Pelzl [22]). -/
@[expose] def securityLevelSteps (b : ℕ) : ℕ := 2 ^ b

/-- Each additional bit of security doubles the required attack effort. -/
theorem securityLevelSteps_succ (b : ℕ) :
    securityLevelSteps (b + 1) = 2 * securityLevelSteps b := by
  simp [securityLevelSteps, pow_succ, mul_comm]

/-- Attack effort is strictly increasing in the security level `b`. -/
theorem securityLevelSteps_strictMono : StrictMono securityLevelSteps :=
  fun _ _ h => Nat.pow_lt_pow_right (by omega) h

/-- Deterministic private-exponent recovery in step 2 of the factoring attack
(Section 3.2, Eq. (3)): given prime factors `p, q` and public exponent `e`,
compute `d = e⁻¹ mod ((p - 1) * (q - 1))`. -/
@[expose] def recoverPrivateExponent (p q e : ℕ) : ℕ :=
  ((e : ZMod ((p - 1) * (q - 1)))⁻¹).val

/-- Step 1 and Step 2 of Eq. (3) (Section 3.2):
given distinct prime factors `p, q` of `n = p * q` and public exponent `e` coprime to
`Φ(n) = (p - 1) * (q - 1)`, `recoverPrivateExponent p q e` satisfies
`e * d ≡ 1 [MOD Φ(n)]`. -/
theorem factoring_attack_recovers_private_key {p q e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : Nat.Coprime e ((p - 1) * (q - 1))) :
    e * recoverPrivateExponent p q e ≡ 1 [MOD (p - 1) * (q - 1)] := by
  have hφ : 1 < (p - 1) * (q - 1) := by
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    exact Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, by omega⟩
  have : NeZero ((p - 1) * (q - 1)) := ⟨by omega⟩
  unfold recoverPrivateExponent
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
  exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime e _).mpr he)

/-- Step 3 of Eq. (3) (Section 3.2):
an attacker who factors `n = p * q` computes `Φ(n) = (p - 1) * (q - 1)`, recovers
`d = recoverPrivateExponent p q e`, and decrypts any ciphertext `C = rsaEncrypt n e M` back to
`M` for every `M < n`. -/
theorem factoring_attack_decrypts {p q e M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : Nat.Coprime e ((p - 1) * (q - 1))) (hM : M < p * q) :
    rsaDecrypt (p * q) (recoverPrivateExponent p q e) (rsaEncrypt (p * q) e M) = M := by
  let desc : RSADesc :=
    { p := p, q := q, e := e, d := recoverPrivateExponent p q e
      hp := hp, hq := hq, hpq := hpq, he := he
      hed := factoring_attack_recovers_private_key hp hq hpq he }
  exact rsa_decrypt_encrypt desc hM

/-- Step 3 of Eq. (3) stated directly in `ZMod (p * q)` (Section 3.2):
for every plaintext `M ∈ ℤ_{p * q}`, raising ciphertext `C = M^e` to the recovered private key
`d = recoverPrivateExponent p q e` yields `M`. -/
theorem factoring_attack_decrypts_zmod {p q e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : Nat.Coprime e ((p - 1) * (q - 1))) (M : ZMod (p * q)) :
    (M ^ e) ^ recoverPrivateExponent p q e = M := by
  let desc : RSADesc :=
    { p := p, q := q, e := e, d := recoverPrivateExponent p q e
      hp := hp, hq := hq, hpq := hpq, he := he
      hed := factoring_attack_recovers_private_key hp hq hpq he }
  exact rsa_zmod_decrypt_encrypt desc M

/-- Quantitative PPT reduction from RSA inversion to integer factoring
(Section 3.2, Eq. (3)), directly referencing
`Cslib.Crypto.succProbability_modulusFactoringGame_le_rsaInversionGame`. -/
theorem rsa_factoring_reduction_prob (gen : RSAGen)
    (F : ℕ → ℕ → Cslib.ProbComp (ℕ × ℕ)) (n : ℕ) :
    Cslib.Crypto.Game.succProbability
        (modulusFactoringGame (fun k ↦ (gen k).map RSADesc.modulus) F n) ≤
      Cslib.Crypto.Game.succProbability (rsaInversionGame gen (factorToRSA F) n) :=
  Cslib.Crypto.succProbability_modulusFactoringGame_le_rsaInversionGame gen F n

/-- Security of RSA (one-wayness) implies hardness of factoring the RSA modulus
(Section 2 & Section 3.2, Eq. (3)), directly referencing
`Cslib.Crypto.RSAOneWay.modulusFactoringHard`. -/
theorem rsa_oneWay_implies_factoringHard {gen : RSAGen} (h : RSAOneWay gen) :
    ModulusFactoringHard (fun n ↦ (gen n).map RSADesc.modulus) :=
  h.modulusFactoringHard

/-- Computing Euler's totient `Φ(n)` is polynomial-time equivalent to factoring `n = p * q`
(Section 3.2, Eq. (3), Step 1), directly referencing
`Cslib.Crypto.totientHard_iff_modulusFactoringHard`. -/
theorem rsa_totientHard_iff_factoringHard (gen : RSAGen) :
    TotientHard gen ↔ ModulusFactoringHard (fun n ↦ (gen n).map RSADesc.modulus) :=
  Cslib.Crypto.totientHard_iff_modulusFactoringHard gen

end Papers.arxiv_2011_00985
