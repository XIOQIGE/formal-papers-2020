module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadesh Neupane, "A brief history on
   Homomorphic learning: A privacy-focused approach to machine learning", arXiv:2009.04587,
   https://arxiv.org/abs/2009.04587. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric-Key Integer Somewhat Homomorphic Encryption (`arXiv:2009.04587`)

Formalizes the symmetric-key integer somewhat homomorphic encryption (SHE) scheme presented in
Section *The Promised Prince* of Aadesh Neupane, *"A brief history on Homomorphic learning:
A privacy-focused approach to machine learning"* (`arXiv:2009.04587`, `main.tex:L293-L303`,
`L323`), following Gentry (2009) and van Dijk–Gentry–Halevi–Vaikuntanathan (2010).

## Main definitions

* `centeredMod`: centered modular reduction `c mod± p` into `(-p/2, p/2)` for odd `p > 0`.
* `intEncrypt`, `intNoise`, `intDecrypt`: integer encryption `c = b + 2 * x + k * p` and
  centered parity decryption `b ← (c mod± p) mod 2` (`main.tex:L293-L295`).
* `IsValidIntCiphertext`: noise-bounded ciphertext invariant `c = r + k * p` with `|r| ≤ N`
  and parity `b`.
* `BoolArithExpr`: Boolean arithmetic circuits over `{+, *}` (`xor`, `and`) with exact
  ciphertext evaluator `evalCipher` and noise budget `noiseBound`.
* `rippleCarryAddCipher`: homomorphic `w`-bit binary ripple-carry adder built solely from
  integer `+` and `*`.

## Main results

* `intDecrypt_intEncrypt`: decryption recovers `b` whenever `b + 2 * x ∈ [-N, N]` and
  `2 * N < p` (`main.tex:L293-L295`).
* `isValidIntCiphertext_add`, `isValidIntCiphertext_mul`, `intDecrypt_add`, `intDecrypt_mul`:
  homomorphic XOR (`+`) and AND (`*`) correctness under additive and multiplicative noise
  growth (`main.tex:L293-L295`, `L323`).
* `intDecrypt_evalCipher`, `noiseBound_le_pow_two_pow_depth`: arbitrary arithmetic circuit
  correctness and exponential-in-depth `n ^ (2 ^ d)` noise growth (`main.tex:L289`, `L323`).
* `natOfBits_intDecrypt_rippleCarryAddCipher`: exact carry-propagating `w`-bit homomorphic
  addition recovering `(a + b) % 2 ^ w` (`main.tex:L300-L303`).
* `intDecryptEuclid_eq_not_of_neg_noise`, `euclidDecrypt_fails_negative_noise`,
  `toyExample_p5_boundary_failure`, `toyExample_p5_bitwise_xor_vs_add`: formalization notes
  analyzing centered vs. Euclidean reduction and the concrete `p = 5` example
  (`main.tex:L293-L303`).
-/

public section

namespace Papers.arxiv_2009_04587

/-! ### Centered modular reduction -/

/-- Centered modular representative of `c` modulo `p`: returns `c % p` when `2 * (c % p) < p`
and `(c % p) - p` otherwise, landing in `(-p / 2, p / 2)` for every positive odd `p`. -/
def centeredMod (c p : ℤ) : ℤ :=
  let r := c % p
  if 2 * r < p then r else r - p

/-- `centeredMod c p` is congruent to `c` modulo `p`. -/
theorem centeredMod_modEq (c p : ℤ) : centeredMod c p ≡ c [ZMOD p] := by
  dsimp only [centeredMod]
  split_ifs
  · exact Int.mod_modEq c p
  · rw [Int.ModEq, Int.sub_emod_right]
    exact Int.emod_emod c p

/-- Adding any multiple of `p` leaves `centeredMod · p` invariant. -/
@[simp]
theorem centeredMod_add_mul (r k p : ℤ) : centeredMod (r + k * p) p = centeredMod r p := by
  simp only [centeredMod, Int.add_mul_emod_self_right]

/-- `centeredMod 0 p = 0` for positive `p`. -/
@[simp]
theorem centeredMod_zero {p : ℤ} (hp : 0 < p) : centeredMod 0 p = 0 := by
  simp only [centeredMod, Int.zero_emod, mul_zero, hp, ↓reduceIte]

/-- For every positive `p`, `2 * |centeredMod c p| ≤ p`. -/
theorem two_mul_abs_centeredMod_le {p : ℤ} (hp : 0 < p) (c : ℤ) :
    2 * |centeredMod c p| ≤ p := by
  dsimp only [centeredMod]
  have h0 : 0 ≤ c % p := Int.emod_nonneg c hp.ne'
  have hlt : c % p < p := Int.emod_lt_of_pos c hp
  split_ifs with h
  · rw [abs_of_nonneg h0]; omega
  · rw [abs_of_neg (by omega)]; omega

/-- For every positive odd `p`, `centeredMod c p` lies strictly inside `(-p / 2, p / 2)`. -/
theorem two_mul_abs_centeredMod_lt {p : ℤ} (hp : 0 < p) (hodd : Odd p) (c : ℤ) :
    2 * |centeredMod c p| < p := by
  rcases hodd with ⟨m, rfl⟩
  have hle := two_mul_abs_centeredMod_le hp c
  omega

/-- Any integer `r` with `2 * |r| < p` is fixed by `centeredMod · p`. -/
theorem centeredMod_eq_self_of_two_mul_abs_lt {r p : ℤ} (hr : 2 * |r| < p) :
    centeredMod r p = r := by
  have hp : 0 < p := by
    have h0 : 0 ≤ |r| := abs_nonneg r
    omega
  dsimp only [centeredMod]
  by_cases hnonneg : 0 ≤ r
  · have hlt : r < p := by rw [abs_of_nonneg hnonneg] at hr; omega
    have hmod : r % p = r := Int.emod_eq_of_lt hnonneg hlt
    have h2r : 2 * r < p := by rw [abs_of_nonneg hnonneg] at hr; exact hr
    simp only [hmod, h2r, ↓reduceIte]
  · push Not at hnonneg
    have hneg : -p < 2 * r := by rw [abs_of_neg hnonneg] at hr; omega
    have hrp0 : 0 ≤ r + p := by omega
    have hrplt : r + p < p := by omega
    have hmod : r % p = r + p := by
      have h1 : (r + p) % p = r % p := Int.add_emod_right r p
      rw [← h1, Int.emod_eq_of_lt hrp0 hrplt]
    have hnot : ¬ 2 * (r + p) < p := by omega
    simp only [hmod, hnot, ↓reduceIte]
    omega

/-- If `c = r + k * p` with `2 * |r| < p`, then `centeredMod c p = r`. -/
theorem centeredMod_add_mul_eq_of_two_mul_abs_lt {r k p : ℤ} (hr : 2 * |r| < p) :
    centeredMod (r + k * p) p = r := by
  rw [centeredMod_add_mul, centeredMod_eq_self_of_two_mul_abs_lt hr]

/-! ### Integer encryption, noise, and decryption (`main.tex:L293-L295`) -/

/-- Canonical embedding of a plaintext bit into `ℤ` (`false ↦ 0`, `true ↦ 1`). -/
def bitToInt (b : Bool) : ℤ :=
  if b then 1 else 0

@[simp]
theorem bitToInt_false : bitToInt false = 0 := by rfl

@[simp]
theorem bitToInt_true : bitToInt true = 1 := by rfl

/-- `|bitToInt b| ≤ 1` for every bit `b`. -/
theorem abs_bitToInt_le_one (b : Bool) : |bitToInt b| ≤ 1 := by
  cases b <;> simp [bitToInt]

/-- Parity of `bitToInt b` recovers `b`. -/
theorem decide_bitToInt_emod_two_ne_zero (b : Bool) :
    decide (bitToInt b % 2 ≠ 0) = b := by
  cases b <;> decide

/-- Fresh noise integer `b + 2 * x` with the same parity as `b` (`main.tex:L293-L294`). -/
def intNoise (b : Bool) (x : ℤ) : ℤ :=
  bitToInt b + 2 * x

/-- Explicit formula for `intNoise`. -/
theorem intNoise_eq (b : Bool) (x : ℤ) : intNoise b x = bitToInt b + 2 * x := by rfl

/-- The fresh noise `b + 2 * x` always has the same parity as `b`. -/
theorem decide_intNoise_emod_two_ne_zero (b : Bool) (x : ℤ) :
    decide (intNoise b x % 2 ≠ 0) = b := by
  cases b <;> simp only [intNoise, bitToInt, Bool.false_eq_true, ↓reduceIte, zero_add]
  · simp [Int.mul_emod_right]
  · simp [Int.add_emod, Int.mul_emod_right]

/-- Symmetric-key integer encryption `c = b + 2 * x + k * p` (`main.tex:L293`). -/
def intEncrypt (p : ℤ) (b : Bool) (x k : ℤ) : ℤ :=
  intNoise b x + k * p

/-- Explicit formula for `intEncrypt`. -/
theorem intEncrypt_eq (p : ℤ) (b : Bool) (x k : ℤ) :
    intEncrypt p b x k = bitToInt b + 2 * x + k * p := by rfl

/-- Centered modular decryption `b ← (c mod± p) mod 2` (`main.tex:L293`). -/
def intDecrypt (p c : ℤ) : Bool :=
  decide (centeredMod c p % 2 ≠ 0)

/-- Explicit formula for `intDecrypt` in terms of `centeredMod`. -/
theorem intDecrypt_eq (p c : ℤ) :
    intDecrypt p c = decide (centeredMod c p % 2 ≠ 0) := by rfl

/-- Non-negative Euclidean modular decryption `(c % p) % 2`, used to contrast centered vs.
Euclidean reduction modulo an odd key `p`. -/
def intDecryptEuclid (p c : ℤ) : Bool :=
  decide ((c % p) % 2 ≠ 0)

/-- **Decryption correctness (`main.tex:L293-L295`)**: whenever `p > 2 * N` and
`b + 2 * x ∈ [-N, N]`, centered decryption recovers `b`. -/
theorem intDecrypt_intEncrypt {p N : ℤ} (hp : 2 * N < p) (b : Bool) (x k : ℤ)
    (hnoise : intNoise b x ∈ Set.Icc (-N) N) :
    intDecrypt p (intEncrypt p b x k) = b := by
  have habs : |intNoise b x| ≤ N := abs_le.mpr hnoise
  have hlt : 2 * |intNoise b x| < p := by linarith
  simp only [intDecrypt, intEncrypt, centeredMod_add_mul_eq_of_two_mul_abs_lt hlt,
    decide_intNoise_emod_two_ne_zero]

/-- **Decryption correctness under the fresh-randomness range `2 * |x| < n` (`main.tex:L293`)**:
if `x` satisfies `2 * |x| < n` (the integer form of `x ∈ (-n / 2, n / 2)`) and `n ≤ N` with
`2 * N < p`, then `intNoise b x ∈ [-N, N]` and decryption recovers `b`. -/
theorem intDecrypt_intEncrypt_of_range {p N n : ℤ} (hp : 2 * N < p) (hnN : n ≤ N)
    (b : Bool) (x k : ℤ) (hx : 2 * |x| < n) :
    intDecrypt p (intEncrypt p b x k) = b := by
  apply intDecrypt_intEncrypt hp
  have habs : |intNoise b x| ≤ N := by
    have h1 : |intNoise b x| ≤ |bitToInt b| + |2 * x| := abs_add_le _ _
    have h2 : |bitToInt b| ≤ 1 := abs_bitToInt_le_one b
    have h3 : |2 * x| = 2 * |x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    omega
  exact abs_le.mp habs

/-! ### Noise-bounded ciphertext validity & homomorphic operations (`main.tex:L293-L295`, `L323`) -/

/-- A ciphertext `c` is a valid encryption of bit `b` under key `p` with noise bound `N`
when `c = r + k * p` for some integer noise `r` satisfying `|r| ≤ N` and parity matching `b`. -/
def IsValidIntCiphertext (p N : ℤ) (b : Bool) (c : ℤ) : Prop :=
  ∃ r k : ℤ, c = r + k * p ∧ |r| ≤ N ∧ decide (r % 2 ≠ 0) = b

/-- Characterization of `IsValidIntCiphertext` via `centeredMod` when `2 * N < p`. -/
theorem isValidIntCiphertext_iff_centeredMod {p N : ℤ} (hp : 2 * N < p) (b : Bool) (c : ℤ) :
    IsValidIntCiphertext p N b c ↔ |centeredMod c p| ≤ N ∧ intDecrypt p c = b := by
  constructor
  · rintro ⟨r, k, rfl, hN, hpar⟩
    have hlt : 2 * |r| < p := by linarith
    have hcm := centeredMod_add_mul_eq_of_two_mul_abs_lt (k := k) hlt
    exact ⟨by simpa [hcm] using hN, by simp [intDecrypt, hcm, hpar]⟩
  · rintro ⟨hN, hdec⟩
    have hmod := centeredMod_modEq c p
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    refine ⟨centeredMod c p, k, ?_, hN, hdec⟩
    linarith

/-- Any fresh encryption with `|b + 2 * x| ≤ N` is a valid ciphertext with noise bound `N`. -/
theorem isValidIntCiphertext_intEncrypt {p N : ℤ} (b : Bool) (x k : ℤ)
    (hnoise : |intNoise b x| ≤ N) :
    IsValidIntCiphertext p N b (intEncrypt p b x k) :=
  ⟨intNoise b x, k, rfl, hnoise, decide_intNoise_emod_two_ne_zero b x⟩

/-- Noise bounds are monotone: any ciphertext valid at bound `N₁` is valid at `N₂ ≥ N₁`. -/
theorem IsValidIntCiphertext.mono {p N₁ N₂ : ℤ} {b : Bool} {c : ℤ}
    (h : IsValidIntCiphertext p N₁ b c) (hle : N₁ ≤ N₂) :
    IsValidIntCiphertext p N₂ b c := by
  rcases h with ⟨r, k, hc, hr, hpar⟩
  exact ⟨r, k, hc, hr.trans hle, hpar⟩

/-- Every valid ciphertext with noise bound `N` decrypts correctly whenever `2 * N < p`. -/
theorem intDecrypt_of_isValidIntCiphertext {p N : ℤ} {b : Bool} {c : ℤ}
    (hp : 2 * N < p) (h : IsValidIntCiphertext p N b c) :
    intDecrypt p c = b :=
  ((isValidIntCiphertext_iff_centeredMod hp b c).mp h).2

/-- A constant bit `bitToInt b` is a valid ciphertext with noise bound `1`. -/
theorem isValidIntCiphertext_const (p : ℤ) (b : Bool) :
    IsValidIntCiphertext p 1 b (bitToInt b) :=
  ⟨bitToInt b, 0, by ring, abs_bitToInt_le_one b, decide_bitToInt_emod_two_ne_zero b⟩

private theorem decide_add_emod_two (r₁ r₂ : ℤ) :
    decide ((r₁ + r₂) % 2 ≠ 0) =
      Bool.xor (decide (r₁ % 2 ≠ 0)) (decide (r₂ % 2 ≠ 0)) := by
  have h1 : r₁ % 2 = 0 ∨ r₁ % 2 = 1 := by omega
  have h2 : r₂ % 2 = 0 ∨ r₂ % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [Int.add_emod, h1, h2]

private theorem decide_mul_emod_two (r₁ r₂ : ℤ) :
    decide ((r₁ * r₂) % 2 ≠ 0) =
      (decide (r₁ % 2 ≠ 0) && decide (r₂ % 2 ≠ 0)) := by
  have h1 : r₁ % 2 = 0 ∨ r₁ % 2 = 1 := by omega
  have h2 : r₂ % 2 = 0 ∨ r₂ % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [Int.mul_emod, h1, h2]

/-- **Homomorphic addition (XOR) (`main.tex:L293-L295`, `L323`)**: adding ciphertexts adds
their noise bounds and XORs their plaintexts. -/
theorem isValidIntCiphertext_add {p N₁ N₂ : ℤ} {b₁ b₂ : Bool} {c₁ c₂ : ℤ}
    (h₁ : IsValidIntCiphertext p N₁ b₁ c₁) (h₂ : IsValidIntCiphertext p N₂ b₂ c₂) :
    IsValidIntCiphertext p (N₁ + N₂) (Bool.xor b₁ b₂) (c₁ + c₂) := by
  rcases h₁ with ⟨r₁, k₁, rfl, hN₁, hp₁⟩
  rcases h₂ with ⟨r₂, k₂, rfl, hN₂, hp₂⟩
  refine ⟨r₁ + r₂, k₁ + k₂, by ring, ?_, ?_⟩
  · exact (abs_add_le r₁ r₂).trans (add_le_add hN₁ hN₂)
  · rw [decide_add_emod_two, hp₁, hp₂]

/-- **Homomorphic multiplication (AND) (`main.tex:L293-L295`, `L323`)**: multiplying ciphertexts
multiplies their noise bounds and ANDs their plaintexts. -/
theorem isValidIntCiphertext_mul {p N₁ N₂ : ℤ} {b₁ b₂ : Bool} {c₁ c₂ : ℤ}
    (h₁ : IsValidIntCiphertext p N₁ b₁ c₁) (h₂ : IsValidIntCiphertext p N₂ b₂ c₂) :
    IsValidIntCiphertext p (N₁ * N₂) (b₁ && b₂) (c₁ * c₂) := by
  rcases h₁ with ⟨r₁, k₁, rfl, hN₁, hp₁⟩
  rcases h₂ with ⟨r₂, k₂, rfl, hN₂, hp₂⟩
  refine ⟨r₁ * r₂, k₁ * r₂ + k₂ * r₁ + k₁ * k₂ * p, by ring, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul hN₁ hN₂ (abs_nonneg r₂) ((abs_nonneg r₁).trans hN₁)
  · rw [decide_mul_emod_two, hp₁, hp₂]

/-- **Homomorphic negation (`1 - c`)**: negates the plaintext bit at additive noise cost `+1`. -/
theorem isValidIntCiphertext_not {p N : ℤ} {b : Bool} {c : ℤ}
    (h : IsValidIntCiphertext p N b c) :
    IsValidIntCiphertext p (N + 1) (!b) (1 - c) := by
  rcases h with ⟨r, k, rfl, hN, hpar⟩
  refine ⟨1 - r, -k, by ring, ?_, ?_⟩
  · have h1 : |1 - r| ≤ |1| + |r| := abs_sub 1 r
    simp only [abs_one] at h1
    linarith
  · have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
    rcases hr with hr | hr
    · have hb : b = false := by simpa [hr] using hpar.symm
      subst hb
      have h1r : (1 - r) % 2 = 1 := by omega
      simp [h1r]
    · have hb : b = true := by simpa [hr] using hpar.symm
      subst hb
      have h1r : (1 - r) % 2 = 0 := by omega
      simp [h1r]

/-- **Homomorphic NAND (`1 - c₁ * c₂`)**: universal Boolean gate built from `{+, *}` with
noise bound `N₁ * N₂ + 1`. -/
theorem isValidIntCiphertext_nand {p N₁ N₂ : ℤ} {b₁ b₂ : Bool} {c₁ c₂ : ℤ}
    (h₁ : IsValidIntCiphertext p N₁ b₁ c₁) (h₂ : IsValidIntCiphertext p N₂ b₂ c₂) :
    IsValidIntCiphertext p (N₁ * N₂ + 1) (!(b₁ && b₂)) (1 - c₁ * c₂) :=
  isValidIntCiphertext_not (isValidIntCiphertext_mul h₁ h₂)

/-- Decryption of a ciphertext sum equals `Bool.xor b₁ b₂` when `2 * (N₁ + N₂) < p`. -/
theorem intDecrypt_add {p N₁ N₂ : ℤ} {b₁ b₂ : Bool} {c₁ c₂ : ℤ}
    (hp : 2 * (N₁ + N₂) < p)
    (h₁ : IsValidIntCiphertext p N₁ b₁ c₁) (h₂ : IsValidIntCiphertext p N₂ b₂ c₂) :
    intDecrypt p (c₁ + c₂) = Bool.xor b₁ b₂ :=
  intDecrypt_of_isValidIntCiphertext hp (isValidIntCiphertext_add h₁ h₂)

/-- Decryption of a ciphertext product equals `b₁ && b₂` when `2 * (N₁ * N₂) < p`. -/
theorem intDecrypt_mul {p N₁ N₂ : ℤ} {b₁ b₂ : Bool} {c₁ c₂ : ℤ}
    (hp : 2 * (N₁ * N₂) < p)
    (h₁ : IsValidIntCiphertext p N₁ b₁ c₁) (h₂ : IsValidIntCiphertext p N₂ b₂ c₂) :
    intDecrypt p (c₁ * c₂) = (b₁ && b₂) :=
  intDecrypt_of_isValidIntCiphertext hp (isValidIntCiphertext_mul h₁ h₂)

/-! ### Arbitrary `{+, *}` Boolean arithmetic circuits & depth bound (`main.tex:L289`, `L323`) -/

/-- Boolean arithmetic circuits over `𝔽₂` built from variables, constants, XOR (`+`),
and AND (`*`). -/
inductive BoolArithExpr (m : ℕ) : Type
  /-- Input wire `i`. -/
  | var : Fin m → BoolArithExpr m
  /-- Constant Boolean gate `b`. -/
  | const : Bool → BoolArithExpr m
  /-- Addition modulo `2` (XOR) gate. -/
  | xor : BoolArithExpr m → BoolArithExpr m → BoolArithExpr m
  /-- Multiplication modulo `2` (AND) gate. -/
  | and : BoolArithExpr m → BoolArithExpr m → BoolArithExpr m

namespace BoolArithExpr

variable {m : ℕ}

/-- Plaintext evaluation of a `BoolArithExpr` on Boolean inputs. -/
def evalPlain : BoolArithExpr m → (Fin m → Bool) → Bool
  | var i, bs => bs i
  | const b, _ => b
  | xor e₁ e₂, bs => Bool.xor (e₁.evalPlain bs) (e₂.evalPlain bs)
  | and e₁ e₂, bs => e₁.evalPlain bs && e₂.evalPlain bs

@[simp] theorem evalPlain_var (i : Fin m) (bs : Fin m → Bool) :
    (var i).evalPlain bs = bs i := by rfl

@[simp] theorem evalPlain_const (b : Bool) (bs : Fin m → Bool) :
    (const (m := m) b).evalPlain bs = b := by rfl

@[simp] theorem evalPlain_xor (e₁ e₂ : BoolArithExpr m) (bs : Fin m → Bool) :
    (xor e₁ e₂).evalPlain bs = Bool.xor (e₁.evalPlain bs) (e₂.evalPlain bs) := by rfl

@[simp] theorem evalPlain_and (e₁ e₂ : BoolArithExpr m) (bs : Fin m → Bool) :
    (and e₁ e₂).evalPlain bs = (e₁.evalPlain bs && e₂.evalPlain bs) := by rfl

/-- Homomorphic evaluation of a `BoolArithExpr` on integer ciphertexts via `+` and `*`. -/
def evalCipher : BoolArithExpr m → (Fin m → ℤ) → ℤ
  | var i, cs => cs i
  | const b, _ => bitToInt b
  | xor e₁ e₂, cs => e₁.evalCipher cs + e₂.evalCipher cs
  | and e₁ e₂, cs => e₁.evalCipher cs * e₂.evalCipher cs

@[simp] theorem evalCipher_var (i : Fin m) (cs : Fin m → ℤ) :
    (var i).evalCipher cs = cs i := by rfl

@[simp] theorem evalCipher_const (b : Bool) (cs : Fin m → ℤ) :
    (const (m := m) b).evalCipher cs = bitToInt b := by rfl

@[simp] theorem evalCipher_xor (e₁ e₂ : BoolArithExpr m) (cs : Fin m → ℤ) :
    (xor e₁ e₂).evalCipher cs = e₁.evalCipher cs + e₂.evalCipher cs := by rfl

@[simp] theorem evalCipher_and (e₁ e₂ : BoolArithExpr m) (cs : Fin m → ℤ) :
    (and e₁ e₂).evalCipher cs = e₁.evalCipher cs * e₂.evalCipher cs := by rfl

/-- Circuit depth (maximum number of gates on a root-to-leaf path). -/
def depth : BoolArithExpr m → ℕ
  | var _ => 0
  | const _ => 0
  | xor e₁ e₂ => max e₁.depth e₂.depth + 1
  | and e₁ e₂ => max e₁.depth e₂.depth + 1

@[simp] theorem depth_var (i : Fin m) : (var i).depth = 0 := by rfl
@[simp] theorem depth_const (b : Bool) : (const (m := m) b).depth = 0 := by rfl
@[simp] theorem depth_xor (e₁ e₂ : BoolArithExpr m) :
    (xor e₁ e₂).depth = max e₁.depth e₂.depth + 1 := by rfl
@[simp] theorem depth_and (e₁ e₂ : BoolArithExpr m) :
    (and e₁ e₂).depth = max e₁.depth e₂.depth + 1 := by rfl

/-- Exact worst-case noise bound propagated through `e` from input noise bound `n`. -/
def noiseBound (n : ℤ) : BoolArithExpr m → ℤ
  | var _ => n
  | const _ => 1
  | xor e₁ e₂ => e₁.noiseBound n + e₂.noiseBound n
  | and e₁ e₂ => e₁.noiseBound n * e₂.noiseBound n

@[simp] theorem noiseBound_var (n : ℤ) (i : Fin m) : (var i).noiseBound n = n := by rfl
@[simp] theorem noiseBound_const (n : ℤ) (b : Bool) :
    (const (m := m) b).noiseBound n = 1 := by rfl
@[simp] theorem noiseBound_xor (n : ℤ) (e₁ e₂ : BoolArithExpr m) :
    (xor e₁ e₂).noiseBound n = e₁.noiseBound n + e₂.noiseBound n := by rfl
@[simp] theorem noiseBound_and (n : ℤ) (e₁ e₂ : BoolArithExpr m) :
    (and e₁ e₂).noiseBound n = e₁.noiseBound n * e₂.noiseBound n := by rfl

/-- `noiseBound n e` is nonnegative whenever `0 ≤ n`. -/
theorem noiseBound_nonneg {n : ℤ} (hn : 0 ≤ n) (e : BoolArithExpr m) :
    0 ≤ e.noiseBound n := by
  induction e with
  | var _ => exact hn
  | const _ => norm_num
  | xor _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact mul_nonneg ih₁ ih₂

/-- **Doubly-exponential depth noise bound (`main.tex:L289`)**: for fresh noise `n ≥ 2`,
every `{+, *}` circuit of depth `d` has output noise bounded by `n ^ (2 ^ d)`. -/
theorem noiseBound_le_pow_two_pow_depth {n : ℤ} (hn : 2 ≤ n) (e : BoolArithExpr m) :
    e.noiseBound n ≤ n ^ (2 ^ e.depth) := by
  have hn1 : 1 ≤ n := by omega
  have hmono : ∀ a b : ℕ, a ≤ b → n ^ (2 ^ a) ≤ n ^ (2 ^ b) := fun a b hab =>
    pow_le_pow_right₀ hn1 (Nat.pow_le_pow_right (by omega) hab)
  induction e with
  | var _ => simp
  | const _ => simpa using hn1
  | xor e₁ e₂ ih₁ ih₂ =>
    simp only [noiseBound_xor, depth_xor]
    set d := max e₁.depth e₂.depth
    have h1 : e₁.noiseBound n ≤ n ^ (2 ^ d) := ih₁.trans (hmono _ _ (le_max_left _ _))
    have h2 : e₂.noiseBound n ≤ n ^ (2 ^ d) := ih₂.trans (hmono _ _ (le_max_right _ _))
    have hpow2 : 2 ≤ n ^ (2 ^ d) := by
      calc (2 : ℤ) ≤ n := hn
        _ = n ^ (2 ^ 0) := by simp
        _ ≤ n ^ (2 ^ d) := hmono 0 d (Nat.zero_le d)
    have hsq : n ^ (2 ^ (d + 1)) = n ^ (2 ^ d) * n ^ (2 ^ d) := by
      rw [pow_succ, mul_two, pow_add]
    rw [hsq]
    nlinarith
  | and e₁ e₂ ih₁ ih₂ =>
    simp only [noiseBound_and, depth_and]
    set d := max e₁.depth e₂.depth
    have h1 : e₁.noiseBound n ≤ n ^ (2 ^ d) := ih₁.trans (hmono _ _ (le_max_left _ _))
    have h2 : e₂.noiseBound n ≤ n ^ (2 ^ d) := ih₂.trans (hmono _ _ (le_max_right _ _))
    have hnn1 : 0 ≤ e₁.noiseBound n := noiseBound_nonneg (by omega) e₁
    have hnn2 : 0 ≤ e₂.noiseBound n := noiseBound_nonneg (by omega) e₂
    have hpow0 : 0 ≤ n ^ (2 ^ d) := pow_nonneg (by omega) _
    have hsq : n ^ (2 ^ (d + 1)) = n ^ (2 ^ d) * n ^ (2 ^ d) := by
      rw [pow_succ, mul_two, pow_add]
    rw [hsq]
    exact mul_le_mul h1 h2 hnn2 hpow0

end BoolArithExpr

/-- Homomorphic evaluation of any `BoolArithExpr` preserves `IsValidIntCiphertext` with
exact noise bound `e.noiseBound n`. -/
theorem isValidIntCiphertext_evalCipher {m : ℕ} {p n : ℤ} {bs : Fin m → Bool} {cs : Fin m → ℤ}
    (hcs : ∀ i, IsValidIntCiphertext p n (bs i) (cs i)) (e : BoolArithExpr m) :
    IsValidIntCiphertext p (e.noiseBound n) (e.evalPlain bs) (e.evalCipher cs) := by
  induction e with
  | var i => exact hcs i
  | const b => exact isValidIntCiphertext_const p b
  | xor _ _ ih₁ ih₂ => exact isValidIntCiphertext_add ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact isValidIntCiphertext_mul ih₁ ih₂

/-- **Arbitrary `{+, *}` circuit correctness (`main.tex:L289`, `L323`)**: evaluating any
circuit `e` on encrypted inputs decrypts to `e.evalPlain bs` whenever `2 * e.noiseBound n < p`. -/
theorem intDecrypt_evalCipher {m : ℕ} {p n : ℤ} {bs : Fin m → Bool} {cs : Fin m → ℤ}
    (hcs : ∀ i, IsValidIntCiphertext p n (bs i) (cs i)) (e : BoolArithExpr m)
    (hp : 2 * e.noiseBound n < p) :
    intDecrypt p (e.evalCipher cs) = e.evalPlain bs :=
  intDecrypt_of_isValidIntCiphertext hp (isValidIntCiphertext_evalCipher hcs e)

/-- **Depth-bounded circuit correctness (`main.tex:L289`, `L293-L295`)**: for fresh noise
`n ≥ 2` and key `p > 2 * n ^ (2 ^ e.depth)`, homomorphic evaluation of `e` decrypts correctly. -/
theorem intDecrypt_evalCipher_of_depth {m : ℕ} {p n : ℤ} {bs : Fin m → Bool} {cs : Fin m → ℤ}
    (hn : 2 ≤ n) (hcs : ∀ i, IsValidIntCiphertext p n (bs i) (cs i)) (e : BoolArithExpr m)
    (hp : 2 * n ^ (2 ^ e.depth) < p) :
    intDecrypt p (e.evalCipher cs) = e.evalPlain bs := by
  have hle := e.noiseBound_le_pow_two_pow_depth hn
  exact intDecrypt_evalCipher hcs e (by linarith)

/-! ### Homomorphic `w`-bit binary ripple-carry adder (`main.tex:L300-L303`, `L323`) -/

/-- Decodes a `w`-bit little-endian Boolean vector to a natural number in `[0, 2 ^ w)`. -/
def natOfBits (w : ℕ) (bs : Fin w → Bool) : ℕ :=
  ∑ i : Fin w, if bs i then 2 ^ (i : ℕ) else 0

/-- 1-bit plaintext full-adder sum bit `b₁ ⊕ b₂ ⊕ c_in`. -/
def fullAdderSumBit (b₁ b₂ cIn : Bool) : Bool :=
  Bool.xor (Bool.xor b₁ b₂) cIn

/-- 1-bit plaintext full-adder carry-out bit `(b₁ ∧ b₂) ⊕ (b₁ ∧ c_in) ⊕ (b₂ ∧ c_in)`. -/
def fullAdderCarryBit (b₁ b₂ cIn : Bool) : Bool :=
  Bool.xor (Bool.xor (b₁ && b₂) (b₁ && cIn)) (b₂ && cIn)

private theorem fullAdder_nat_eq (b₁ b₂ cIn : Bool) :
    b₁.toNat + b₂.toNat + cIn.toNat =
      (fullAdderSumBit b₁ b₂ cIn).toNat + 2 * (fullAdderCarryBit b₁ b₂ cIn).toNat := by
  cases b₁ <;> cases b₂ <;> cases cIn <;> decide

/-- Homomorphic 1-bit full-adder sum ciphertext `c₁ + c₂ + c_in`. -/
def fullAdderSumCipher (c₁ c₂ cIn : ℤ) : ℤ :=
  c₁ + c₂ + cIn

/-- Homomorphic 1-bit full-adder carry ciphertext `c₁ * c₂ + c₁ * c_in + c₂ * c_in`. -/
def fullAdderCarryCipher (c₁ c₂ cIn : ℤ) : ℤ :=
  c₁ * c₂ + c₁ * cIn + c₂ * cIn

/-- Carry ciphertext into bit position `k` of a `w`-bit ripple-carry addition. -/
def rippleCarryCipher {w : ℕ} (cs₁ cs₂ : Fin w → ℤ) : (k : ℕ) → k ≤ w → ℤ
  | 0, _ => 0
  | k + 1, hk =>
    fullAdderCarryCipher (cs₁ ⟨k, hk⟩) (cs₂ ⟨k, hk⟩) (rippleCarryCipher cs₁ cs₂ k (Nat.le_of_lt hk))

/-- Plaintext carry bit into bit position `k` of adding `a` and `b`. -/
def rippleCarryBit (a b : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => fullAdderCarryBit (a.testBit k) (b.testBit k) (rippleCarryBit a b k)

/-- Worst-case noise bound of `rippleCarryCipher` at bit position `k` from input noise `n`. -/
def carryNoise (n : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => n * n + 2 * n * carryNoise n k

@[simp] theorem carryNoise_zero (n : ℤ) : carryNoise n 0 = 0 := by rfl
@[simp] theorem carryNoise_succ (n : ℤ) (k : ℕ) :
    carryNoise n (k + 1) = n * n + 2 * n * carryNoise n k := by rfl

/-- Homomorphic `w`-bit ripple-carry binary adder on encrypted little-endian bit vectors. -/
def rippleCarryAddCipher (w : ℕ) (cs₁ cs₂ : Fin w → ℤ) (i : Fin w) : ℤ :=
  fullAdderSumCipher (cs₁ i) (cs₂ i) (rippleCarryCipher cs₁ cs₂ i.1 (Nat.le_of_lt i.2))

private theorem isValidIntCiphertext_rippleCarryCipher {w : ℕ} {p n : ℤ} {a b : ℕ}
    {cs₁ cs₂ : Fin w → ℤ}
    (h₁ : ∀ i : Fin w, IsValidIntCiphertext p n (a.testBit i.1) (cs₁ i))
    (h₂ : ∀ i : Fin w, IsValidIntCiphertext p n (b.testBit i.1) (cs₂ i)) :
    ∀ (k : ℕ) (hk : k ≤ w),
      IsValidIntCiphertext p (carryNoise n k) (rippleCarryBit a b k)
        (rippleCarryCipher cs₁ cs₂ k hk)
  | 0, _ => ⟨0, 0, by simp [rippleCarryCipher], by simp, by simp [rippleCarryBit]⟩
  | k + 1, hk => by
    have ih := isValidIntCiphertext_rippleCarryCipher h₁ h₂ k (Nat.le_of_lt hk)
    have h1k := h₁ ⟨k, hk⟩
    have h2k := h₂ ⟨k, hk⟩
    have h12 := isValidIntCiphertext_mul h1k h2k
    have h1c := isValidIntCiphertext_mul h1k ih
    have h2c := isValidIntCiphertext_mul h2k ih
    have hsum := isValidIntCiphertext_add (isValidIntCiphertext_add h12 h1c) h2c
    have hneq : n * n + n * carryNoise n k + n * carryNoise n k = carryNoise n (k + 1) := by
      simp only [carryNoise_succ]; ring
    simpa only [rippleCarryCipher, fullAdderCarryCipher, rippleCarryBit, fullAdderCarryBit, hneq]
      using hsum

/-- Each output bit `i` of `rippleCarryAddCipher` is a valid encryption of the `i`-th sum bit
with noise bound `2 * n + carryNoise n i`. -/
theorem isValidIntCiphertext_rippleCarryAddCipher {w : ℕ} {p n : ℤ} {a b : ℕ}
    {cs₁ cs₂ : Fin w → ℤ}
    (h₁ : ∀ i : Fin w, IsValidIntCiphertext p n (a.testBit i.1) (cs₁ i))
    (h₂ : ∀ i : Fin w, IsValidIntCiphertext p n (b.testBit i.1) (cs₂ i))
    (i : Fin w) :
    IsValidIntCiphertext p (2 * n + carryNoise n i.1)
      (fullAdderSumBit (a.testBit i.1) (b.testBit i.1) (rippleCarryBit a b i.1))
      (rippleCarryAddCipher w cs₁ cs₂ i) := by
  have hc := isValidIntCiphertext_rippleCarryCipher h₁ h₂ i.1 (Nat.le_of_lt i.2)
  have hsum := isValidIntCiphertext_add (isValidIntCiphertext_add (h₁ i) (h₂ i)) hc
  have hneq : n + n + carryNoise n i.1 = 2 * n + carryNoise n i.1 := by ring
  simpa only [rippleCarryAddCipher, fullAdderSumCipher, fullAdderSumBit, hneq] using hsum

private theorem nat_mod_two_pow_add_carry (a b : ℕ) :
    ∀ k : ℕ,
      a % 2 ^ k + b % 2 ^ k =
        (∑ i : Fin k, if fullAdderSumBit (a.testBit i.1) (b.testBit i.1) (rippleCarryBit a b i.1)
          then 2 ^ i.1 else 0) +
        (rippleCarryBit a b k).toNat * 2 ^ k
  | 0 => by simp [rippleCarryBit, Nat.mod_one]
  | k + 1 => by
    have ih := nat_mod_two_pow_add_carry a b k
    have hsplit : ∀ x : ℕ, x % 2 ^ (k + 1) = x % 2 ^ k + (x.testBit k).toNat * 2 ^ k := by
      intro x
      have hdiv : (x / 2 ^ k) % 2 = (x.testBit k).toNat := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
        have hlt : x / 2 ^ k % 2 = 0 ∨ x / 2 ^ k % 2 = 1 := by omega
        rcases hlt with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [pow_succ, Nat.mod_mul, hdiv, mul_comm]
    rw [hsplit a, hsplit b, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hfa := congrArg (· * 2 ^ k)
      (fullAdder_nat_eq (a.testBit k) (b.testBit k) (rippleCarryBit a b k))
    have hite :
        (if fullAdderSumBit (a.testBit k) (b.testBit k) (rippleCarryBit a b k)
          then 2 ^ k else 0) =
        (fullAdderSumBit (a.testBit k) (b.testBit k) (rippleCarryBit a b k)).toNat * 2 ^ k := by
      cases fullAdderSumBit (a.testBit k) (b.testBit k) (rippleCarryBit a b k) <;> simp
    rw [hite, rippleCarryBit, pow_succ]
    linarith

private theorem natOfBits_lt_two_pow (w : ℕ) (bs : Fin w → Bool) :
    natOfBits w bs < 2 ^ w := by
  induction w with
  | zero => simp [natOfBits]
  | succ k ih =>
    unfold natOfBits
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : (∑ i : Fin k, if bs i.castSucc then 2 ^ i.1 else 0) < 2 ^ k := by
      simpa [natOfBits] using ih (fun i : Fin k => bs i.castSucc)
    cases bs (Fin.last k) <;> simp only [↓reduceIte, Bool.false_eq_true, pow_succ] <;> omega

/-- **Homomorphic `w`-bit binary addition (`main.tex:L300-L303`, `L323`)**: decrypting the
output of `rippleCarryAddCipher` and decoding as a `w`-bit integer recovers `(a + b) % 2 ^ w`. -/
theorem natOfBits_intDecrypt_rippleCarryAddCipher {w : ℕ} {p n : ℤ} {a b : ℕ}
    {cs₁ cs₂ : Fin w → ℤ}
    (h₁ : ∀ i : Fin w, IsValidIntCiphertext p n (a.testBit i.1) (cs₁ i))
    (h₂ : ∀ i : Fin w, IsValidIntCiphertext p n (b.testBit i.1) (cs₂ i))
    (hp : ∀ i : Fin w, 2 * (2 * n + carryNoise n i.1) < p) :
    natOfBits w (fun i => intDecrypt p (rippleCarryAddCipher w cs₁ cs₂ i)) =
      (a + b) % 2 ^ w := by
  have hdec : ∀ i : Fin w,
      intDecrypt p (rippleCarryAddCipher w cs₁ cs₂ i) =
        fullAdderSumBit (a.testBit i.1) (b.testBit i.1) (rippleCarryBit a b i.1) := fun i =>
    intDecrypt_of_isValidIntCiphertext (hp i) (isValidIntCiphertext_rippleCarryAddCipher h₁ h₂ i)
  simp only [natOfBits, hdec]
  have hmod := nat_mod_two_pow_add_carry a b w
  set S := ∑ i : Fin w,
    if fullAdderSumBit (a.testBit i.1) (b.testBit i.1) (rippleCarryBit a b i.1)
    then 2 ^ i.1 else 0
  have hSlt : S < 2 ^ w := natOfBits_lt_two_pow w _
  have hab : (a + b) % 2 ^ w = (a % 2 ^ w + b % 2 ^ w) % 2 ^ w := Nat.add_mod a b (2 ^ w)
  rw [hab, hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hSlt]

/-! ### Formalization notes & concrete example analysis (`main.tex:L293-L303`) -/

/-- **Why decryption requires centered reduction modulo odd `p` (`main.tex:L293-L295`)**:
for any positive odd key `p`, any negative noise `r` with `-p < 2 * r < 0`, and any `k : ℤ`,
non-negative Euclidean reduction `(c % p) % 2` returns the negated bit `!(r % 2 ≠ 0)`,
whereas centered decryption `intDecrypt` recovers the true bit. -/
theorem intDecryptEuclid_eq_not_of_neg_noise {p r k : ℤ} (hodd : Odd p)
    (hlo : -p < 2 * r) (hneg : r < 0) :
    intDecryptEuclid p (r + k * p) = !(decide (r % 2 ≠ 0)) := by
  have hp : 0 < p := by omega
  have hrp0 : 0 ≤ r + p := by omega
  have hrplt : r + p < p := by omega
  have hmod : (r + k * p) % p = r + p := by
    rw [Int.add_mul_emod_self_right, ← Int.add_emod_right r p,
      Int.emod_eq_of_lt hrp0 hrplt]
  rcases hodd with ⟨m, rfl⟩
  simp only [intDecryptEuclid, hmod]
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  rcases hr with hr | hr
  · have h1 : (r + (2 * m + 1)) % 2 = 1 := by omega
    simp [hr, h1]
  · have h1 : (r + (2 * m + 1)) % 2 = 0 := by omega
    simp [hr, h1]

/-- Concrete witness (`p = 5`, `N = 2`, `b = false`, `x = -1`, `k = 2`) where `b + 2 * x = -2`
lies in `[-N, N] = [-2, 2]` and centered decryption succeeds, while Euclidean decryption fails. -/
theorem euclidDecrypt_fails_negative_noise :
    Odd (5 : ℤ) ∧
    intNoise false (-1) ∈ Set.Icc (-2 : ℤ) 2 ∧
    intDecrypt 5 (intEncrypt 5 false (-1) 2) = false ∧
    intDecryptEuclid 5 (intEncrypt 5 false (-1) 2) = true := by
  refine ⟨⟨2, by norm_num⟩, ?_, ?_, ?_⟩
  · simp [intNoise, bitToInt]
  · decide
  · decide

/-- Concrete witness for the `p = 5`, `x ∈ [-1, 1]` parameter choice (`main.tex:L300`):
any integer interval `[-N, N] ⊂ (-5/2, 5/2)` satisfies `N ≤ 2`, so choosing `x = 1 ∈ [-1, 1]`
on bit `b = true` produces noise `b + 2 * x = 3 > 2`, causing centered decryption to fail. -/
theorem toyExample_p5_boundary_failure :
    (∀ N : ℤ, 2 * N < 5 → N ≤ 2) ∧
    intNoise true 1 = 3 ∧
    intDecrypt 5 (intEncrypt 5 true 1 2) = false := by
  refine ⟨fun N hN => by omega, ?_, ?_⟩
  · simp [intNoise, bitToInt]
  · decide

/-- Concrete analysis of the `b₁ = 3`, `b₂ = 4`, `b₃ = 5` balance example (`main.tex:L300-L303`):
with `p = 5`, `x = 0`, `k = 2`, bitwise ciphertext addition decrypts to bitwise XOR, which
agrees with integer addition on `3 + 4 = 7` (no carries) but yields `3 ^^^ 5 = 6 ≠ 8` on `3 + 5`. -/
theorem toyExample_p5_bitwise_xor_vs_add :
    natOfBits 5 (fun i : Fin 5 =>
      intDecrypt 5 (intEncrypt 5 ((3 : ℕ).testBit i.1) 0 2 +
        intEncrypt 5 ((4 : ℕ).testBit i.1) 0 2)) = 7 ∧
    natOfBits 5 (fun i : Fin 5 =>
      intDecrypt 5 (intEncrypt 5 ((3 : ℕ).testBit i.1) 0 2 +
        intEncrypt 5 ((5 : ℕ).testBit i.1) 0 2)) = 6 := by
  constructor <;> decide

/-- Concrete non-degenerate witness of the homomorphic 5-bit ripple-carry adder on the
paper's exact balances `b₁ = 3`, `b₂ = 4`, `b₃ = 5` (`main.tex:L300`) with nontrivial fresh
noise `x = 1` (`|b + 2 * 1| ≤ 3`) and odd key `p = 20001`: both `3 + 5 = 8` and
`(3 + 4) + 5 = 12` decrypt accurately with carry propagation. -/
theorem toyExample_rippleCarryAdd_balances :
    let enc (a : ℕ) (i : Fin 5) : ℤ := intEncrypt 20001 (a.testBit i.1) 1 2
    natOfBits 5 (fun i => intDecrypt 20001 (rippleCarryAddCipher 5 (enc 3) (enc 5) i)) = 8 ∧
    natOfBits 5 (fun i => intDecrypt 20001 (rippleCarryAddCipher 5 (enc 3) (enc 4) i)) = 7 ∧
    natOfBits 5 (fun i => intDecrypt 20001 (rippleCarryAddCipher 5 (enc 7) (enc 5) i)) = 12 := by
  intro enc
  have hvalid : ∀ a (i : Fin 5), IsValidIntCiphertext 20001 3 (a.testBit i.1) (enc a i) := by
    intro a i
    apply isValidIntCiphertext_intEncrypt
    cases a.testBit i.1 <;> simp [intNoise, bitToInt]
  have hp : ∀ i : Fin 5, 2 * (2 * (3 : ℤ) + carryNoise 3 i.1) < 20001 := by
    intro i; fin_cases i <;> norm_num [carryNoise]
  refine ⟨?_, ?_, ?_⟩
  · rw [natOfBits_intDecrypt_rippleCarryAddCipher (hvalid 3) (hvalid 5) hp]; norm_num
  · rw [natOfBits_intDecrypt_rippleCarryAddCipher (hvalid 3) (hvalid 4) hp]; norm_num
  · rw [natOfBits_intDecrypt_rippleCarryAddCipher (hvalid 7) (hvalid 5) hp]; norm_num

end Papers.arxiv_2009_04587
