# A brief history on Homomorphic learning: A privacy-focused approach to machine learning (`arXiv:2009.04587`)

## Source & Attribution

- **Title**: *A brief history on Homomorphic learning: A privacy-focused approach to machine learning*
- **Author(s)**: Aadesh Neupane
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2009.04587 (`arXiv:2009.04587`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source manuscript (`arXiv:2009.04587`) is an expository historical survey of homomorphic encryption and privacy-preserving machine learning containing no formal `\begin{theorem}` or `\begin{lemma}` environments. This Lean 4 formalization covers every mathematical encryption scheme, algebraic homomorphism property, noise-growth and circuit-depth bound, abstract `Recrypt` bootstrapping principle, worked integer example, and surveyed foundational cryptographic theorem appearing in the compiled manuscript `main.tex` (`L1–L379`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2009_04587`.

Prose-only biographical narratives, historical motivation, and open-source library descriptions (`A Brief History of Cryptography`, `The Opensource Factory`, `Conclusion`, `Acknowledgment`) carry no additional formal theorem statements beyond the differential privacy definition noted below.

## Modules & Main Results

All public declarations are exported by `Papers/arxiv_2009_04587.lean` inside `namespace Papers.arxiv_2009_04587`.

### 1. Symmetric-Key Integer Somewhat Homomorphic Encryption (`Papers/arxiv_2009_04587/IntegerSHE.lean`)

Formalizes the integer somewhat homomorphic encryption scheme described in Section *The Promised Prince* (`main.tex:L293–L303`, `L323`), following Gentry (2009) and van Dijk–Gentry–Halevi–Vaikuntanathan (2010):

- `centeredMod`, `intNoise`, `intEncrypt`, `intDecrypt`, `IsValidIntCiphertext`: centered modular reduction `c mod± p`, encryption `c = b + 2 * x + k * p`, centered parity decryption `b ← (c mod± p) mod 2`, and noise-bounded validity.
- `intDecrypt_intEncrypt`, `intDecrypt_intEncrypt_of_range`: exact decryption correctness whenever `b + 2 * x ∈ [-N, N]` (or `2 * |x| < n ≤ N`) and `2 * N < p` (`main.tex:L293–L295`).
- `isValidIntCiphertext_add`, `isValidIntCiphertext_mul`, `isValidIntCiphertext_not`, `isValidIntCiphertext_nand`, `intDecrypt_add`, `intDecrypt_mul`: homomorphic XOR (`+`), AND (`*`), NOT, and NAND correctness under additive and multiplicative noise growth (`main.tex:L293–L295`, `L323`).
- `BoolArithExpr`, `isValidIntCiphertext_evalCipher`, `intDecrypt_evalCipher`, `BoolArithExpr.noiseBound_le_pow_two_pow_depth`, `intDecrypt_evalCipher_of_depth`: arbitrary `{+, *}` Boolean arithmetic circuit evaluation and the doubly-exponential `n ^ (2 ^ d)` depth noise bound (`main.tex:L289`, `L323`).
- `rippleCarryAddCipher`, `natOfBits_intDecrypt_rippleCarryAddCipher`, `toyExample_rippleCarryAdd_balances`: homomorphic `w`-bit ripple-carry binary adder recovering `(a + b) % 2 ^ w`, instantiated on the balances `b₁ = 3`, `b₂ = 4`, `b₃ = 5` (`main.tex:L300–L303`).

### 2. Multiplicative Depth Bounds & `Recrypt` Bootstrapping (`Papers/arxiv_2009_04587/BootstrappingNoise.lean`)

Formalizes the noise-threshold depth relation and `Recrypt` bootstrapping principle (`main.tex:L289–L291`):

- `pow_two_pow_lt_iff_lt_logb_log`: exact equivalence `n ^ (2 ^ d) < N ↔ d < log₂(log N) - log₂(log n)` for `n > 1`, `N > 1` (`main.tex:L289`).
- `pow_two_pow_lt_sqrt_iff`: exact equivalence `n ^ (2 ^ d) < √N ↔ d < log₂(log N) - log₂(log n) - 1`, tying the decryption depth margin to the `√N` refresh bound (`main.tex:L291`).
- `intDecrypt_evalCipher_of_log_log_depth`: direct circuit correctness for `IntegerSHE` under the `log₂(log N) - log₂(log n)` depth hypothesis (`main.tex:L289`, `L293–L295`).
- `RecryptableNoiseScheme`, `RecryptableNoiseScheme.bootstrappedAdd_spec`, `RecryptableNoiseScheme.bootstrappedMul_spec`, `RecryptableNoiseScheme.evalBootstrapped_spec`: any noise-bounded homomorphic scheme with `Recrypt` reducing valid noise below `√N` (for `N ≥ 4`) evaluates arbitrary-depth `{+, *}` circuits with noise staying strictly below `N` (`main.tex:L291`).
- `intRecryptableScheme`, `intRecryptableScheme_nonvacuity`: unconditional non-degenerate instantiation on `IntegerSHE` (`p = 101`, `N = 25`, `x = 1`, `k = 3`).

### 3. Surveyed Cryptographic Milestones (`Papers/arxiv_2009_04587/SurveyedMilestones.lean`)

Proves RSA's multiplicative homomorphism on canonical `CslibFrontier` RSA carriers and provides 1:1 references to upstream `CslibFrontier` formalizations of the historical milestones surveyed in the paper:

- **RSA multiplicative homomorphism (`main.tex:L285`)**: `rsaEval_mul_eq`, `rsaEval_mul_modEq`, `rsaEval_list_prod_modEq`, `rsaInvert_mul_rsaEval`, `rsaInvert_prod_rsaEval`, and `rsa_multiplicative_homomorphism_witness` on `Cslib.Crypto.RSADesc` / `Cslib.Crypto.rsaEval` (`CslibFrontier.Crypto.Computational.RSATrapdoor`).
- **Goldwasser–Micali probabilistic encryption & multi-bit IND-CPA (`main.tex:L171`)**: `goldwasserMicali_decrypt_encrypt`, `goldwasserMicali_decrypt_mulCiphertexts`, and `goldwasserMicali_multibit_indcpa` (`CslibFrontier.Crypto.Computational.GoldwasserMicali`).
- **Goldreich–Goldwasser–Micali PRG-to-PRF construction (`main.tex:L176`)**: `ggm_prg_to_prf` and `ggm_exists_prf` (`CslibFrontier.Crypto.Computational.GGM.Security`).
- **Gentry's bootstrapping theorem & LWE-based FHE (`main.tex:L289–L291`, `L325`)**: `gentry_decrypt_refresh`, `gentry_decrypt_refreshNand`, `gentry_bootstrapping_fhe`, and `gsw_fhe_from_decisionLWE` (`CslibFrontier.Crypto.Computational.Homomorphic.{Refresh,FixedKey.Bootstrapping,GSW.FullyHomomorphic}`).
- **Differential privacy (`main.tex:L341`)**: `DifferentiallyPrivate` and `differentiallyPrivate_postprocessing` (`CslibFrontier.Privacy.DifferentialPrivacy.Basic`).

## Formalization Notes

1. **Centered vs. Euclidean modular reduction in decryption (`main.tex:L293–L295`, `arXiv:2009.04587`)**:
   The text writes decryption as $b \leftarrow (c \bmod p) \bmod 2$ with odd key $p > 2N$ and states that decryption succeeds whenever $(b + 2x) \in [-N, N]$. Because $p$ is odd, recovering negative noise $b + 2x \in [-N, 0)$ requires **centered** modular reduction `centeredMod c p` into $(-p/2, p/2)$ (`intDecrypt`); standard non-negative Euclidean reduction `c % p ∈ [0, p)` shifts negative remainders by $+p$, inverting parity. This is formalized generally in `Papers.arxiv_2009_04587.intDecryptEuclid_eq_not_of_neg_noise` and witnessed concretely at `p = 5`, `N = 2`, `b = false`, `x = -1`, `k = 2` in `Papers.arxiv_2009_04587.euclidDecrypt_fails_negative_noise`.

2. **Parameter boundary and carry propagation in the concrete `p = 5` example (`main.tex:L300–L303`, `arXiv:2009.04587`)**:
   In the worked bank-balance illustration (`b₁ = 3`, `b₂ = 4`, `b₃ = 5` in 5-bit binary), the text chooses `p = 5` with `[-N, N] ⊂ (-p/2, p/2)` and `x ∈ [-1, 1]`. Any integer `N` satisfying `2 * N < 5` obeys `N ≤ 2`, so choosing `x = 1` on bit `b = 1` produces noise `b + 2 * x = 3 > 2`, which overflows `(-5/2, 5/2)` and decrypts to `false` (`Papers.arxiv_2009_04587.toyExample_p5_boundary_failure`). Moreover, bit-by-bit ciphertext addition implements bitwise XOR modulo `2` rather than carry-propagating integer addition: with `p = 5`, `x = 0`, `k = 2`, adding the bit ciphertexts of `3` (`00011`) and `4` (`00100`) decrypts to `7` (`00111`) because no carries arise, whereas adding `3` (`00011`) and `5` (`00101`) decrypts to `3 ^^^ 5 = 6 ≠ 8` (`Papers.arxiv_2009_04587.toyExample_p5_bitwise_xor_vs_add`). Exact binary addition of encrypted integers is obtained via the homomorphic ripple-carry adder circuit (`Papers.arxiv_2009_04587.natOfBits_intDecrypt_rippleCarryAddCipher`) using both `+` and `*`, verified on `3 + 5 = 8`, `3 + 4 = 7`, and `(3 + 4) + 5 = 12` with nontrivial fresh noise `x = 1` and odd key `p = 20001` (`Papers.arxiv_2009_04587.toyExample_rippleCarryAdd_balances`).
