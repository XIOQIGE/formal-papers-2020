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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2009_04587.IntegerSHE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Depth Bounds and `Recrypt` Bootstrapping (`arXiv:2009.04587`)

Formalizes the noise-threshold depth analysis and abstract `Recrypt` bootstrapping iteration
presented in Section *The Promised Prince* of Aadesh Neupane, *"A brief history on Homomorphic
learning: A privacy-focused approach to machine learning"* (`arXiv:2009.04587`,
`main.tex:L289-L291`), together with a concrete non-degenerate instantiation on the symmetric-key
integer scheme from `Papers.arxiv_2009_04587.IntegerSHE`.

## Main definitions

* `RecryptableNoiseScheme`: noise-bounded homomorphic encryption scheme supporting `add`,
  `mul`, and a `recrypt` refresh map reducing valid ciphertext noise strictly below `√N`
  (`main.tex:L289-L291`).
* `RecryptableNoiseScheme.bootstrappedAdd`, `bootstrappedMul`, `evalBootstrapped`: refreshed
  homomorphic gates and arbitrary-depth circuit evaluation.
* `intRecryptableScheme`: concrete instantiation of `RecryptableNoiseScheme ℤ` on the integer
  scheme (`main.tex:L293-L295`).

## Main results

* `pow_two_pow_lt_iff_lt_logb_log`: exact equivalence
  `n ^ (2 ^ d) < N ↔ d < log₂(log N) - log₂(log n)` (`main.tex:L289`).
* `pow_two_pow_lt_sqrt_iff`: exact equivalence
  `n ^ (2 ^ d) < √N ↔ d < log₂(log N) - log₂(log n) - 1`, linking the decryption depth
  margin and `√N` refresh threshold (`main.tex:L291`).
* `intDecrypt_evalCipher_of_log_log_depth`: depth-bounded circuit correctness for `IntegerSHE`
  directly under the `log₂(log N) - log₂(log n)` bound (`main.tex:L289`, `L293-L295`).
* `RecryptableNoiseScheme.evalBootstrapped_spec`: arbitrary-depth circuit evaluation preserves
  both plaintext correctness and noise `< N` (`main.tex:L291`).
* `intRecryptableScheme_nonvacuity`: unconditional non-degenerate witness (`p = 101`, `N = 25`,
  `x = 1`, `k = 3`).
-/

public section

namespace Papers.arxiv_2009_04587

/-! ### Exact `log₂(log N) - log₂(log n)` depth bounds (`main.tex:L289`, `L291`) -/

/-- **Exact depth-threshold equivalence (`main.tex:L289`)**: for real fresh noise `n > 1`
and noise threshold `N > 1`, doubly-exponential noise growth `n ^ (2 ^ d)` stays strictly
below `N` if and only if the circuit depth `d` satisfies
`d < log₂(log N) - log₂(log n)`. -/
theorem pow_two_pow_lt_iff_lt_logb_log {n N : ℝ} (hn : 1 < n) (hN : 1 < N) (d : ℕ) :
    n ^ (2 ^ d) < N ↔ (d : ℝ) < Real.logb 2 (Real.log N) - Real.logb 2 (Real.log n) := by
  have hn_pos : 0 < n := by linarith
  have hN_pos : 0 < N := by linarith
  have hlog_n : 0 < Real.log n := Real.log_pos hn
  have hlog_N : 0 < Real.log N := Real.log_pos hN
  have hpow_pos : 0 < n ^ (2 ^ d) := pow_pos hn_pos (2 ^ d)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hdiv_pos : 0 < Real.log N / Real.log n := div_pos hlog_N hlog_n
  calc
    n ^ (2 ^ d) < N
      ↔ Real.log (n ^ (2 ^ d)) < Real.log N := (Real.log_lt_log_iff hpow_pos hN_pos).symm
    _ ↔ ((2 ^ d : ℕ) : ℝ) * Real.log n < Real.log N := by rw [Real.log_pow]
    _ ↔ (2 : ℝ) ^ d < Real.log N / Real.log n := by
      rw [Nat.cast_pow, Nat.cast_ofNat, lt_div_iff₀ hlog_n]
    _ ↔ Real.logb 2 ((2 : ℝ) ^ d) < Real.logb 2 (Real.log N / Real.log n) :=
      (Real.logb_lt_logb_iff (by norm_num) h2_pos hdiv_pos).symm
    _ ↔ (d : ℝ) < Real.logb 2 (Real.log N) - Real.logb 2 (Real.log n) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_div hlog_N.ne' hlog_n.ne']

/-- **Exact `Recrypt` depth-margin equivalence (`main.tex:L291`)**: for `n > 1` and `N > 1`,
a decryption circuit of depth `d` produces noise `n ^ (2 ^ d) < √N` if and only if
`d < log₂(log N) - log₂(log n) - 1`, leaving room for an additional multiplicative gate
before exceeding `N`. -/
theorem pow_two_pow_lt_sqrt_iff {n N : ℝ} (hn : 1 < n) (hN : 1 < N) (d : ℕ) :
    n ^ (2 ^ d) < Real.sqrt N ↔
      (d : ℝ) < Real.logb 2 (Real.log N) - Real.logb 2 (Real.log n) - 1 := by
  have hn_nonneg : 0 ≤ n := by linarith
  have hpow_nonneg : 0 ≤ n ^ (2 ^ d) := pow_nonneg hn_nonneg (2 ^ d)
  have hsq : (n ^ (2 ^ d)) ^ 2 = n ^ (2 ^ (d + 1)) := by
    rw [← pow_mul, pow_succ]
  calc
    n ^ (2 ^ d) < Real.sqrt N
      ↔ (n ^ (2 ^ d)) ^ 2 < N := Real.lt_sqrt hpow_nonneg
    _ ↔ n ^ (2 ^ (d + 1)) < N := by rw [hsq]
    _ ↔ ((d + 1 : ℕ) : ℝ) < Real.logb 2 (Real.log N) - Real.logb 2 (Real.log n) :=
      pow_two_pow_lt_iff_lt_logb_log hn hN (d + 1)
    _ ↔ (d : ℝ) < Real.logb 2 (Real.log N) - Real.logb 2 (Real.log n) - 1 := by
      push_cast
      constructor <;> intro h <;> linarith

/-- **Integer SHE circuit correctness under the `log₂(log N) - log₂(log n)` depth bound
(`main.tex:L289`, `L293-L295`)**: any `{+, *}` circuit of depth strictly below
`log₂(log N) - log₂(log n)` decrypts correctly under key `p > 2 * N`. -/
theorem intDecrypt_evalCipher_of_log_log_depth {m : ℕ} {p n N : ℤ} {bs : Fin m → Bool}
    {cs : Fin m → ℤ} (hn : 2 ≤ n) (hN : 1 < N) (hp : 2 * N < p)
    (hcs : ∀ i, IsValidIntCiphertext p n (bs i) (cs i)) (e : BoolArithExpr m)
    (hdepth : (e.depth : ℝ) <
      Real.logb 2 (Real.log (N : ℝ)) - Real.logb 2 (Real.log (n : ℝ))) :
    intDecrypt p (e.evalCipher cs) = e.evalPlain bs := by
  have hn_real : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) < n)
  have hN_real : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt_real : (n : ℝ) ^ (2 ^ e.depth) < (N : ℝ) :=
    (pow_two_pow_lt_iff_lt_logb_log hn_real hN_real e.depth).mpr hdepth
  have hlt_int : n ^ (2 ^ e.depth) < N := by exact_mod_cast hlt_real
  exact intDecrypt_evalCipher_of_depth hn hcs e (by linarith)

/-! ### Abstract `Recrypt` bootstrapping for arbitrary-depth circuits (`main.tex:L291`) -/

/-- If `0 ≤ a < √N` and `0 ≤ b < √N`, then `a * b < N`. -/
private theorem mul_lt_of_lt_sqrt {a b N : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a < Real.sqrt N) (hb : b < Real.sqrt N) : a * b < N := by
  have hN0 : 0 ≤ N := by
    by_contra hneg
    push Not at hneg
    have hsq : Real.sqrt N = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
    linarith
  calc
    a * b < Real.sqrt N * Real.sqrt N := mul_lt_mul'' ha hb ha0 hb0
    _ = N := Real.mul_self_sqrt hN0

/-- If `4 ≤ N` and `a, b < √N`, then `a + b < N` (since `2 * √N ≤ N`). -/
private theorem add_lt_of_lt_sqrt {a b N : ℝ} (hN : 4 ≤ N)
    (ha : a < Real.sqrt N) (hb : b < Real.sqrt N) : a + b < N := by
  have h2sqrt : 2 * Real.sqrt N ≤ N := by
    have hsq : (2 * Real.sqrt N) ^ 2 ≤ N ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ N)]
      nlinarith
    have h0 : 0 ≤ 2 * Real.sqrt N := by positivity
    nlinarith
  linarith

/-- A noise-bounded homomorphic encryption scheme equipped with a `recrypt` refresh operation
reducing any valid ciphertext's noise strictly below `√threshold` (`main.tex:L289-L291`). -/
structure RecryptableNoiseScheme (CT : Type*) where
  /-- Decryption noise threshold `N`. -/
  threshold : ℝ
  /-- Threshold lower bound `4 ≤ N`, ensuring `2 * √N ≤ N` for refreshed additions. -/
  four_le_threshold : 4 ≤ threshold
  /-- Decryption map from ciphertexts to plaintext bits. -/
  decrypt : CT → Bool
  /-- Nonnegative noise parameter attached to each ciphertext. -/
  noise : CT → ℝ
  /-- Ciphertext noise is nonnegative. -/
  noise_nonneg : ∀ c, 0 ≤ noise c
  /-- Encryption of a constant bit. -/
  constCipher : Bool → CT
  /-- Constant ciphertexts decrypt to their bit. -/
  decrypt_constCipher : ∀ b, decrypt (constCipher b) = b
  /-- Constant ciphertexts have noise strictly below `threshold`. -/
  noise_constCipher_lt : ∀ b, noise (constCipher b) < threshold
  /-- Homomorphic XOR (`Add`). -/
  add : CT → CT → CT
  /-- Homomorphic AND (`Mult`). -/
  mul : CT → CT → CT
  /-- `Add` preserves XOR whenever the summed noise remains below `threshold`. -/
  decrypt_add : ∀ c₁ c₂, noise c₁ + noise c₂ < threshold →
    decrypt (add c₁ c₂) = Bool.xor (decrypt c₁) (decrypt c₂)
  /-- `Add` increases noise at most additively below `threshold`. -/
  noise_add_le : ∀ c₁ c₂, noise c₁ + noise c₂ < threshold →
    noise (add c₁ c₂) ≤ noise c₁ + noise c₂
  /-- `Mult` preserves AND whenever the multiplied noise remains below `threshold`. -/
  decrypt_mul : ∀ c₁ c₂, noise c₁ * noise c₂ < threshold →
    decrypt (mul c₁ c₂) = (decrypt c₁ && decrypt c₂)
  /-- `Mult` increases noise at most multiplicatively below `threshold`. -/
  noise_mul_le : ∀ c₁ c₂, noise c₁ * noise c₂ < threshold →
    noise (mul c₁ c₂) ≤ noise c₁ * noise c₂
  /-- `Recrypt` refresh algorithm (`main.tex:L291`). -/
  recrypt : CT → CT
  /-- `Recrypt` preserves the plaintext of every valid ciphertext (`noise c < threshold`). -/
  decrypt_recrypt : ∀ c, noise c < threshold → decrypt (recrypt c) = decrypt c
  /-- `Recrypt` lowers valid ciphertext noise strictly below `√threshold`. -/
  noise_recrypt_lt_sqrt : ∀ c, noise c < threshold → noise (recrypt c) < Real.sqrt threshold

namespace RecryptableNoiseScheme

variable {CT : Type*} (S : RecryptableNoiseScheme CT)

/-- Refreshed homomorphic addition: `recrypt` both inputs, then apply `add`. -/
def bootstrappedAdd (c₁ c₂ : CT) : CT :=
  S.add (S.recrypt c₁) (S.recrypt c₂)

/-- Refreshed homomorphic multiplication: `recrypt` both inputs, then apply `mul`. -/
def bootstrappedMul (c₁ c₂ : CT) : CT :=
  S.mul (S.recrypt c₁) (S.recrypt c₂)

/-- Bootstrapped addition preserves noise `< threshold` and computes XOR. -/
theorem bootstrappedAdd_spec {c₁ c₂ : CT} (h₁ : S.noise c₁ < S.threshold)
    (h₂ : S.noise c₂ < S.threshold) :
    S.noise (S.bootstrappedAdd c₁ c₂) < S.threshold ∧
    S.decrypt (S.bootstrappedAdd c₁ c₂) = Bool.xor (S.decrypt c₁) (S.decrypt c₂) := by
  have hr₁ : S.noise (S.recrypt c₁) < Real.sqrt S.threshold := S.noise_recrypt_lt_sqrt c₁ h₁
  have hr₂ : S.noise (S.recrypt c₂) < Real.sqrt S.threshold := S.noise_recrypt_lt_sqrt c₂ h₂
  have hsum : S.noise (S.recrypt c₁) + S.noise (S.recrypt c₂) < S.threshold :=
    add_lt_of_lt_sqrt S.four_le_threshold hr₁ hr₂
  refine ⟨(S.noise_add_le _ _ hsum).trans_lt hsum, ?_⟩
  rw [bootstrappedAdd, S.decrypt_add _ _ hsum, S.decrypt_recrypt c₁ h₁, S.decrypt_recrypt c₂ h₂]

/-- Bootstrapped multiplication preserves noise `< threshold` and computes AND. -/
theorem bootstrappedMul_spec {c₁ c₂ : CT} (h₁ : S.noise c₁ < S.threshold)
    (h₂ : S.noise c₂ < S.threshold) :
    S.noise (S.bootstrappedMul c₁ c₂) < S.threshold ∧
    S.decrypt (S.bootstrappedMul c₁ c₂) = (S.decrypt c₁ && S.decrypt c₂) := by
  have hr₁ : S.noise (S.recrypt c₁) < Real.sqrt S.threshold := S.noise_recrypt_lt_sqrt c₁ h₁
  have hr₂ : S.noise (S.recrypt c₂) < Real.sqrt S.threshold := S.noise_recrypt_lt_sqrt c₂ h₂
  have hprod : S.noise (S.recrypt c₁) * S.noise (S.recrypt c₂) < S.threshold :=
    mul_lt_of_lt_sqrt (S.noise_nonneg _) (S.noise_nonneg _) hr₁ hr₂
  refine ⟨(S.noise_mul_le _ _ hprod).trans_lt hprod, ?_⟩
  rw [bootstrappedMul, S.decrypt_mul _ _ hprod, S.decrypt_recrypt c₁ h₁, S.decrypt_recrypt c₂ h₂]

/-- Bootstrapped evaluation of any finite `BoolArithExpr` of arbitrary depth. -/
def evalBootstrapped {m : ℕ} : BoolArithExpr m → (Fin m → CT) → CT
  | .var i, cs => cs i
  | .const b, _ => S.constCipher b
  | .xor e₁ e₂, cs => S.bootstrappedAdd (evalBootstrapped e₁ cs) (evalBootstrapped e₂ cs)
  | .and e₁ e₂, cs => S.bootstrappedMul (evalBootstrapped e₁ cs) (evalBootstrapped e₂ cs)

@[simp] theorem evalBootstrapped_var {m : ℕ} (i : Fin m) (cs : Fin m → CT) :
    S.evalBootstrapped (.var i) cs = cs i := by rfl

@[simp] theorem evalBootstrapped_const {m : ℕ} (b : Bool) (cs : Fin m → CT) :
    S.evalBootstrapped (.const b) cs = S.constCipher b := by rfl

@[simp] theorem evalBootstrapped_xor {m : ℕ} (e₁ e₂ : BoolArithExpr m) (cs : Fin m → CT) :
    S.evalBootstrapped (.xor e₁ e₂) cs =
      S.bootstrappedAdd (S.evalBootstrapped e₁ cs) (S.evalBootstrapped e₂ cs) := by rfl

@[simp] theorem evalBootstrapped_and {m : ℕ} (e₁ e₂ : BoolArithExpr m) (cs : Fin m → CT) :
    S.evalBootstrapped (.and e₁ e₂) cs =
      S.bootstrappedMul (S.evalBootstrapped e₁ cs) (S.evalBootstrapped e₂ cs) := by rfl

/-- **Bootstrapping yields arbitrary-depth homomorphic evaluation (`main.tex:L291`)**:
every `BoolArithExpr m` of arbitrary depth evaluates correctly on valid ciphertexts with
output noise strictly below `threshold`. -/
theorem evalBootstrapped_spec {m : ℕ} (e : BoolArithExpr m) {cs : Fin m → CT}
    (hcs : ∀ i, S.noise (cs i) < S.threshold) :
    S.noise (S.evalBootstrapped e cs) < S.threshold ∧
    S.decrypt (S.evalBootstrapped e cs) = e.evalPlain (fun i => S.decrypt (cs i)) := by
  induction e with
  | var i => exact ⟨hcs i, by simp only [evalBootstrapped_var, BoolArithExpr.evalPlain_var]⟩
  | const b =>
    exact ⟨S.noise_constCipher_lt b,
      by simp only [evalBootstrapped_const, BoolArithExpr.evalPlain_const, S.decrypt_constCipher]⟩
  | xor e₁ e₂ ih₁ ih₂ =>
    obtain ⟨hn₁, hd₁⟩ := ih₁
    obtain ⟨hn₂, hd₂⟩ := ih₂
    obtain ⟨hn, hd⟩ := S.bootstrappedAdd_spec hn₁ hn₂
    exact ⟨hn, by simp only [evalBootstrapped_xor, BoolArithExpr.evalPlain_xor, hd, hd₁, hd₂]⟩
  | and e₁ e₂ ih₁ ih₂ =>
    obtain ⟨hn₁, hd₁⟩ := ih₁
    obtain ⟨hn₂, hd₂⟩ := ih₂
    obtain ⟨hn, hd⟩ := S.bootstrappedMul_spec hn₁ hn₂
    exact ⟨hn, by simp only [evalBootstrapped_and, BoolArithExpr.evalPlain_and, hd, hd₁, hd₂]⟩

end RecryptableNoiseScheme

/-! ### Concrete instantiation of `RecryptableNoiseScheme` on `IntegerSHE` -/

private theorem abs_intNoise_lt_sqrt {N x : ℤ} (hN : 4 ≤ N) (b : Bool)
    (hx : (2 * |(x : ℝ)| + 1 : ℝ) < Real.sqrt (N : ℝ)) :
    |(intNoise b x : ℝ)| < Real.sqrt (N : ℝ) ∧ |intNoise b x| < N := by
  have h1 : |intNoise b x| ≤ 2 * |x| + 1 := by
    rw [intNoise_eq]
    have htri : |bitToInt b + 2 * x| ≤ |bitToInt b| + |2 * x| := abs_add_le _ _
    have hb : |bitToInt b| ≤ 1 := abs_bitToInt_le_one b
    have h2x : |2 * x| = 2 * |x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    linarith
  have h1_real : |(intNoise b x : ℝ)| ≤ 2 * |(x : ℝ)| + 1 := by
    have hc : ((|intNoise b x| : ℤ) : ℝ) ≤ ((2 * |x| + 1 : ℤ) : ℝ) := by exact_mod_cast h1
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_ofNat, Int.cast_one] using hc
  have hlt_sqrt : |(intNoise b x : ℝ)| < Real.sqrt (N : ℝ) := h1_real.trans_lt hx
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ N)
    have hsq : Real.sqrt (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hN0]; nlinarith
    have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hlt_N_real : |(intNoise b x : ℝ)| < (N : ℝ) := hlt_sqrt.trans_le hsqrt_le
  have hlt_N : |intNoise b x| < N := by
    have hc : ((|intNoise b x| : ℤ) : ℝ) < (N : ℝ) := by simpa only [Int.cast_abs] using hlt_N_real
    exact_mod_cast hc
  exact ⟨hlt_sqrt, hlt_N⟩

/-- Concrete `RecryptableNoiseScheme ℤ` built from the symmetric-key integer scheme
(`IntegerSHE`), with odd key `p > 2 * N`, `threshold = N ≥ 4`, `noise c = |centeredMod c p|`,
and `recrypt` re-encrypting `intDecrypt p c` with randomness `(x, k)` satisfying
`2 * |x| + 1 < √N`. -/
def intRecryptableScheme (p N : ℤ) (hN : 4 ≤ N) (hp : 2 * N < p) (hodd : Odd p) (x k : ℤ)
    (hx : (2 * |(x : ℝ)| + 1 : ℝ) < Real.sqrt (N : ℝ)) : RecryptableNoiseScheme ℤ where
  threshold := (N : ℝ)
  four_le_threshold := by exact_mod_cast hN
  decrypt := intDecrypt p
  noise c := |(centeredMod c p : ℝ)|
  noise_nonneg _ := abs_nonneg _
  constCipher := bitToInt
  decrypt_constCipher b :=
    intDecrypt_of_isValidIntCiphertext (by omega : 2 * (1 : ℤ) < p) (isValidIntCiphertext_const p b)
  noise_constCipher_lt b := by
    have hcm : centeredMod (bitToInt b) p = bitToInt b :=
      centeredMod_eq_self_of_two_mul_abs_lt (by
        have h1 := abs_bitToInt_le_one b
        omega)
    rw [hcm]
    have h1 : |bitToInt b| < N := by
      have := abs_bitToInt_le_one b
      omega
    have h1' : ((|bitToInt b| : ℤ) : ℝ) < (N : ℝ) := by exact_mod_cast h1
    simpa only [Int.cast_abs] using h1'
  add c₁ c₂ := c₁ + c₂
  mul c₁ c₂ := c₁ * c₂
  decrypt_add c₁ c₂ hsum := by
    have hsum_int : |centeredMod c₁ p| + |centeredMod c₂ p| < N := by
      have hcast : ((|centeredMod c₁ p| + |centeredMod c₂ p| : ℤ) : ℝ) < (N : ℝ) := by
        simpa only [Int.cast_add, Int.cast_abs] using hsum
      exact_mod_cast hcast
    have h1 : IsValidIntCiphertext p |centeredMod c₁ p| (intDecrypt p c₁) c₁ :=
      (isValidIntCiphertext_iff_centeredMod (two_mul_abs_centeredMod_lt (by omega) hodd c₁)
        _ _).mpr ⟨le_rfl, rfl⟩
    have h2 : IsValidIntCiphertext p |centeredMod c₂ p| (intDecrypt p c₂) c₂ :=
      (isValidIntCiphertext_iff_centeredMod (two_mul_abs_centeredMod_lt (by omega) hodd c₂)
        _ _).mpr ⟨le_rfl, rfl⟩
    exact intDecrypt_add (by omega) h1 h2
  noise_add_le c₁ c₂ hsum := by
    have hsum_int : |centeredMod c₁ p| + |centeredMod c₂ p| < N := by
      have hcast : ((|centeredMod c₁ p| + |centeredMod c₂ p| : ℤ) : ℝ) < (N : ℝ) := by
        simpa only [Int.cast_add, Int.cast_abs] using hsum
      exact_mod_cast hcast
    have h1 : IsValidIntCiphertext p |centeredMod c₁ p| (intDecrypt p c₁) c₁ :=
      (isValidIntCiphertext_iff_centeredMod (two_mul_abs_centeredMod_lt (by omega) hodd c₁)
        _ _).mpr ⟨le_rfl, rfl⟩
    have h2 : IsValidIntCiphertext p |centeredMod c₂ p| (intDecrypt p c₂) c₂ :=
      (isValidIntCiphertext_iff_centeredMod (two_mul_abs_centeredMod_lt (by omega) hodd c₂)
        _ _).mpr ⟨le_rfl, rfl⟩
    have hvalid := isValidIntCiphertext_add h1 h2
    have hle := ((isValidIntCiphertext_iff_centeredMod (by omega) _ _).mp hvalid).1
    have hle_real : ((|centeredMod (c₁ + c₂) p| : ℤ) : ℝ) ≤
        ((|centeredMod c₁ p| + |centeredMod c₂ p| : ℤ) : ℝ) := by exact_mod_cast hle
    simpa only [Int.cast_add, Int.cast_abs] using hle_real
  decrypt_mul c₁ c₂ hprod := by
    have hprod_int : |centeredMod c₁ p| * |centeredMod c₂ p| < N := by
      have hcast : ((|centeredMod c₁ p| * |centeredMod c₂ p| : ℤ) : ℝ) < (N : ℝ) := by
        simpa only [Int.cast_mul, Int.cast_abs] using hprod
      exact_mod_cast hcast
    have h1 : IsValidIntCiphertext p |centeredMod c₁ p| (intDecrypt p c₁) c₁ :=
      (isValidIntCiphertext_iff_centeredMod (two_mul_abs_centeredMod_lt (by omega) hodd c₁)
        _ _).mpr ⟨le_rfl, rfl⟩
    have h2 : IsValidIntCiphertext p |centeredMod c₂ p| (intDecrypt p c₂) c₂ :=
      (isValidIntCiphertext_iff_centeredMod (two_mul_abs_centeredMod_lt (by omega) hodd c₂)
        _ _).mpr ⟨le_rfl, rfl⟩
    exact intDecrypt_mul (by omega) h1 h2
  noise_mul_le c₁ c₂ hprod := by
    have hprod_int : |centeredMod c₁ p| * |centeredMod c₂ p| < N := by
      have hcast : ((|centeredMod c₁ p| * |centeredMod c₂ p| : ℤ) : ℝ) < (N : ℝ) := by
        simpa only [Int.cast_mul, Int.cast_abs] using hprod
      exact_mod_cast hcast
    have h1 : IsValidIntCiphertext p |centeredMod c₁ p| (intDecrypt p c₁) c₁ :=
      (isValidIntCiphertext_iff_centeredMod (two_mul_abs_centeredMod_lt (by omega) hodd c₁)
        _ _).mpr ⟨le_rfl, rfl⟩
    have h2 : IsValidIntCiphertext p |centeredMod c₂ p| (intDecrypt p c₂) c₂ :=
      (isValidIntCiphertext_iff_centeredMod (two_mul_abs_centeredMod_lt (by omega) hodd c₂)
        _ _).mpr ⟨le_rfl, rfl⟩
    have hvalid := isValidIntCiphertext_mul h1 h2
    have hle := ((isValidIntCiphertext_iff_centeredMod (by omega) _ _).mp hvalid).1
    have hle_real : ((|centeredMod (c₁ * c₂) p| : ℤ) : ℝ) ≤
        ((|centeredMod c₁ p| * |centeredMod c₂ p| : ℤ) : ℝ) := by exact_mod_cast hle
    simpa only [Int.cast_mul, Int.cast_abs] using hle_real
  recrypt c := intEncrypt p (intDecrypt p c) x k
  decrypt_recrypt c _ := by
    have hN_lt := (abs_intNoise_lt_sqrt hN (intDecrypt p c) hx).2
    exact intDecrypt_intEncrypt hp _ x k (abs_le.mp hN_lt.le)
  noise_recrypt_lt_sqrt c _ := by
    obtain ⟨hlt_sqrt, hlt_N⟩ := abs_intNoise_lt_sqrt hN (intDecrypt p c) hx
    have hvalid : IsValidIntCiphertext p |intNoise (intDecrypt p c) x| (intDecrypt p c)
        (intEncrypt p (intDecrypt p c) x k) :=
      isValidIntCiphertext_intEncrypt _ x k le_rfl
    have hle := ((isValidIntCiphertext_iff_centeredMod (by omega) _ _).mp hvalid).1
    have hle_real : |(centeredMod (intEncrypt p (intDecrypt p c) x k) p : ℝ)| ≤
        |(intNoise (intDecrypt p c) x : ℝ)| := by
      have hc : ((|centeredMod (intEncrypt p (intDecrypt p c) x k) p| : ℤ) : ℝ) ≤
          ((|intNoise (intDecrypt p c) x| : ℤ) : ℝ) := by exact_mod_cast hle
      simpa only [Int.cast_abs] using hc
    exact hle_real.trans_lt hlt_sqrt

section IntRecryptableSchemeAPI

variable {p N : ℤ} {hN : 4 ≤ N} {hp : 2 * N < p} {hodd : Odd p} {x k : ℤ}
  {hx : (2 * |(x : ℝ)| + 1 : ℝ) < Real.sqrt (N : ℝ)}

@[simp] theorem intRecryptableScheme_threshold :
    (intRecryptableScheme p N hN hp hodd x k hx).threshold = (N : ℝ) := by rfl

@[simp] theorem intRecryptableScheme_decrypt (c : ℤ) :
    (intRecryptableScheme p N hN hp hodd x k hx).decrypt c = intDecrypt p c := by rfl

@[simp] theorem intRecryptableScheme_noise (c : ℤ) :
    (intRecryptableScheme p N hN hp hodd x k hx).noise c = |(centeredMod c p : ℝ)| := by rfl

@[simp] theorem intRecryptableScheme_constCipher (b : Bool) :
    (intRecryptableScheme p N hN hp hodd x k hx).constCipher b = bitToInt b := by rfl

@[simp] theorem intRecryptableScheme_add (c₁ c₂ : ℤ) :
    (intRecryptableScheme p N hN hp hodd x k hx).add c₁ c₂ = c₁ + c₂ := by rfl

@[simp] theorem intRecryptableScheme_mul (c₁ c₂ : ℤ) :
    (intRecryptableScheme p N hN hp hodd x k hx).mul c₁ c₂ = c₁ * c₂ := by rfl

@[simp] theorem intRecryptableScheme_recrypt (c : ℤ) :
    (intRecryptableScheme p N hN hp hodd x k hx).recrypt c =
      intEncrypt p (intDecrypt p c) x k := by rfl

end IntRecryptableSchemeAPI

/-- Unconditional non-degenerate joint-hypothesis witness for `RecryptableNoiseScheme` and
`evalBootstrapped_spec`: instantiates `intRecryptableScheme` with odd key `p = 101`,
threshold `N = 25`, fresh randomness `x = 1` (`|b + 2 * 1| ≤ 3 < 5 = √25`), and `k = 3`,
showing every `BoolArithExpr m` evaluates accurately at arbitrary depth. -/
theorem intRecryptableScheme_nonvacuity :
    ∃ S : RecryptableNoiseScheme ℤ,
      S.threshold = 25 ∧
      (∀ (m : ℕ) (e : BoolArithExpr m) (cs : Fin m → ℤ),
        (∀ i, S.noise (cs i) < S.threshold) →
        S.noise (S.evalBootstrapped e cs) < S.threshold ∧
        S.decrypt (S.evalBootstrapped e cs) = e.evalPlain (fun i => S.decrypt (cs i))) := by
  have hsqrt : (2 * |((1 : ℤ) : ℝ)| + 1 : ℝ) < Real.sqrt ((25 : ℤ) : ℝ) := by
    have h25 : Real.sqrt ((25 : ℤ) : ℝ) = 5 := by
      rw [show ((25 : ℤ) : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h25]
    norm_num
  refine ⟨intRecryptableScheme 101 25 (by omega) (by omega) ⟨50, by norm_num⟩ 1 3 hsqrt,
    rfl, fun _ e _ hcs => RecryptableNoiseScheme.evalBootstrapped_spec _ e hcs⟩

end Papers.arxiv_2009_04587
