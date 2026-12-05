# Cryptography Using Generalized Fibonacci Matrices with Affine-Hill Cipher (`arXiv:2003.11936v1`)

Lean 4 formalization of the mathematical definitions, matrix identities, explicit recurrence
formulas, public-key cryptosystem correctness theorems, worked numerical examples, and key-space and
asymptotic complexity results of `arXiv:2003.11936v1`. All declarations reside in
`namespace Papers.arxiv_2003_11936` and are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor mathematical and typographical discrepancies observed in the compiled
source `KalikaFibonacciAffine.tex` of Kalika Prasad and Hrishikesh Mahato, *Cryptography using
generalized Fibonacci matrices with Affine-Hill cipher* (`arXiv:2003.11936v1`), together with the
corresponding Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2003_11936`.

1. **Hill cipher decryption multiplication order (`KalikaFibonacciAffine.tex`, Section 2, line 89)**
   - *Source text*: For $1 \times n$ row blocks $P_i, C_i$ encrypted on the right via
     $C_i \equiv P_i K \pmod p$ (line 84), decryption is written $P_i \equiv K^{-1} C_i \pmod p$ on
     line 89 (whereas line 111 for the Affine-Hill cipher writes right multiplication
     $P_i \equiv (C_i - B) K^{-1} \pmod p$).
   - *Counterexample & repair*: Even when $1 \times n$ row blocks and $n \times 1$ column vectors
     are identified in $(\mathbb{Z}/p\mathbb{Z})^n$, left multiplication `K⁻¹ *ᵥ (P ᵥ* K)` does not
     invert right multiplication `P ᵥ* K` when $K$ is non-symmetric: for $K = Q_3$ over
     $\mathbb{Z}/5\mathbb{Z}$ and $P = [1, 0, 0]$, `hill_left_mulVec_ne_id` in `Cryptosystem.lean`
     proves `IsUnit K.det` and `K⁻¹ *ᵥ hillEncrypt K P ≠ P`. Defining `hillDecrypt K C = C ᵥ* K⁻¹`
     yields the exact roundtrip `hillDecrypt_hillEncrypt`.

2. **Third column of $Q_3^{-n}$ (`KalikaFibonacciAffine.tex`, Section 3, eq. (3.6), lines 202–207)**
   - *Source text*: Substituting $-n$ into eq. (3.5) (lines 187–192, whose third column is
     $[f_{n+1}, f_n, f_{n-1}]^T$), eq. (3.6) prints the third column of $Q_3^{-n}$ as
     $[f_{-n}, f_{-n-1}, f_{-n-2}]^T$ rather than $[f_{-n+1}, f_{-n}, f_{-n-1}]^T$.
   - *Counterexample & repair*: At $n = 1$, under the tribonacci recurrence
     $f_{k+3} = f_k + f_{k+1} + f_{k+2}$ with $f_0 = f_1 = 0, f_2 = 1$, one has
     $[f_{-1}, f_{-2}, f_{-3}]^T = [1, -1, 0]^T$, whereas the third column of $Q_3^{-1}$ displayed
     on lines 208–213 is $[0, 1, -1]^T$ (`printed_tribonacci_neg_col_two_ne_invQ` in
     `MultinacciMatrices.lean`; note that Example 2 on lines 607–611 uses the intended third column
     $[f_{-3}, f_{-4}, f_{-5}]^T$ at $n = 4$). The amended identity is proved for all
     $n \in \mathbb{Z}$ in `multinacciEntryMatrix_three_neg`.

3. **Intermediate column-sum lower indices in $Q_\lambda^k$ (`KalikaFibonacciAffine.tex`,
   Section 3.1, eq. (3.8) , lines 235–266; also lines 281–309, 362–372, 411–432)**
   - *Source text*: In eq. (3.8), the $(0, 1)$-entry (row 1, column 2) of $Q_\lambda^k$ is printed
     as the $\lambda$-term sum $f_{k+\lambda-2} + \dots + f_{k-1}$ (while column 3 is printed as
     $f_{k+\lambda-2} + \dots + f_k$), and the last row of column 2 is printed as
     $f_{k-1} + \dots + f_{k-\lambda-2}$.
   - *Counterexample & repair*: At $\lambda = 3, k = 4$ (matching Example 2 on lines 531–541),
     $(Q_3^4)_{0, 1} = 6 = f_5 + f_4$ whereas $\sum_{m=3}^5 f_m = 7 \ne 6$
     (`printed_genFeb_row0_col1_ne`), and $(Q_3^4)_{2, 1} = 2 = f_3 + f_2$ whereas
     $\sum_{m=-1}^3 f_m = 3 \ne 2$ (`printed_genFeb_lastRow_col1_ne` in `MultinacciMatrices.lean`).
     Defining the $(i, j)$-entry ($0 \le i, j < \lambda$) uniformly by
     $\sum_{m=j}^{\lambda-1} f_{k - 1 - i + m}$ (`multinacciEntryMatrix`) gives
     $Q_\lambda^k = \mathrm{multinacciEntryMatrix}\;\lambda\;k$ (`multinacciQ_int_zpow`,
     `multinacciQ_zpow`) and $(Q_\lambda^k)^{-1} = Q_\lambda^{-k}$ (`inv_multinacciQ_zpow`,
     `inv_multinacciEntryMatrix`) for all $\lambda \ge 1$ and $k \in \mathbb{Z}$.

4. **Cardano radical expressions for Tribonacci roots $\alpha_1$ and $\alpha_3$
   (`KalikaFibonacciAffine.tex`, Section 4, lines 469–471)**
   - *Source text*: Writing $t = (19 + 3\sqrt{33})^{1/3}$, line 469 prints
     $\alpha_1 = (t^2 + t + 4) / t$ (omitting the factor $3$ in the denominator), while line 471
     prints $\alpha_3 = (t^2(1 - i\sqrt{3}) - 2t + 4(1 - i\sqrt{3})) / (6t)$ (flipping the signs of
     the real part relative to $\overline{\alpha_2}$). Line 470 ($\alpha_2$) and the radical
     expressions for $C_1, C_2, C_3$ on lines 478–488 are exact as printed.
   - *Counterexample & repair*: In `ExplicitFormulas.lean`, `printedTribonacciRoot1_not_charEq` and
     `printedTribonacciRoot3_not_charEq` prove that neither printed expression satisfies the
     characteristic equation $\alpha^3 - \alpha^2 - \alpha - 1 = 0$. With the repaired roots
     $\alpha_1 = (t^2 + t + 4) / (3t)$ (`tribonacciRoot1`) and
     $\alpha_3 = \overline{\alpha_2} = (t^2(-1 - i\sqrt{3}) + 2t - 4(1 - i\sqrt{3})) / (6t)$
     (`tribonacciRoot3`) alongside the paper's exact coefficients `tribonacciC1`, `tribonacciC2`,
     `tribonacciC3`, `multinacci_three_explicit` proves
     $f_n = C_1 \alpha_1^n + C_2 \alpha_2^n + C_3 \alpha_3^n$ for all $n \in \mathbb{Z}$.

5. **Numerical transcription notes in Example 2 and the Section 5.1 table
   (`KalikaFibonacciAffine.tex`, line 641 and lines 698–701)**
   - *Source text*: In Example 2, encryption on line 585 computes the second ciphertext block
     $C_2 = [35, 29, 08]$, whereas the decryption display on line 641 substitutes $[31, 25, 06]$
     before writing the target plaintext $[11, 14, 28]$. In the Section 5.1 table (lines 698–701),
     the $\lambda = 1$ rows label the group order $36$ as $|GL_2(F_{37})| = 36$ instead of
     $|GL_1(F_{37})| = 36$.
   - *Counterexample & repair*: `example2_printed_block2_decrypt_ne` in `Cryptosystem.lean` shows
     that $[31, 25, 06]$ decrypts modulo $37$ to $[11, 14, 26] \ne [11, 14, 28]$, whereas
     `example2_decrypt_blocks` verifies that $C_2 = [35, 29, 08]$ decrypts to $P_2 = [11, 14, 28]$.
     In `SecurityComplexity.lean`, `table_card_GL1_zmod37`, `table_card_GL2_zmod37`, and
     `table_card_GL2_zmod37_ne_36` prove $|GL_1(\mathbb{F}_{37})| = 36$ and
     $|GL_2(\mathbb{F}_{37})| = 1{,}822{,}176 \ne 36$.

## Source & Attribution

- **Title**: *Cryptography using generalized Fibonacci matrices with Affine-Hill cipher*
- **Author(s)**: Kalika Prasad, Hrishikesh Mahato
- **Copyright**: Copyright © 2020 Kalika Prasad, Hrishikesh Mahato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.11936 (`arXiv:2003.11936v1`); DOI: https://doi.org/10.1080/09720529.2020.1838744; arXiv cs.CR (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2003_11936/Defs.lean` | Bilateral integer generalized Fibonacci (`multinacci`) sequence extending `Nat.kBonacci` and `Int.fib`, companion and inverse matrices `multinacciQ` and `multinacciInvQ`, entry matrix `multinacciEntryMatrix` / `multinacciKeyMod`, Hill / Affine / Affine-Hill block cipher maps, and ElGamal / multinacci key-exchange operations |
| `Papers/arxiv_2003_11936/MultinacciMatrices.lean` | Section 3 results: Fibonacci $Q_2^n$ and Cassini's identity on $\mathbb{Z}$, Tribonacci $Q_3^n$ and $Q_3^{-n}$, $\det(Q_\lambda^k) = (-1)^{(\lambda-1)k}$ (Remark 1), power formula $Q_\lambda^k = \mathrm{multinacciKeyMod}\;R\;\lambda\;k$, modular determinant lemma (Lemma 3.1), and inverse theorem $(Q_\lambda^k)^{-1} = Q_\lambda^{-k}$ over any commutative ring (Theorem 3.2) |
| `Papers/arxiv_2003_11936/ExplicitFormulas.lean` | Section 4 explicit recurrence formulas: bilateral Fibonacci Binet formula, Cardano radical roots and exact radical coefficients $C_1, C_2, C_3$ for the bilateral Tribonacci explicit formula, and higher-order characteristic polynomial characterization (Remark 2) |
| `Papers/arxiv_2003_11936/Cryptosystem.lean` | Section 2 Hill, Affine, Affine-Hill, and ElGamal key-recovery theorems; Section 4.1 end-to-end ElGamal + Multinacci-Affine-Hill protocol correctness (and Section 5.3 ring generalization over $\mathbb{Z}/n\mathbb{Z}$); Section 4.2 worked numerical examples over $\mathbb{F}_{37}$ |
| `Papers/arxiv_2003_11936/SecurityComplexity.lean` | Section 5.1 matrix key-space cardinality $p^{\lambda^2}$, General Linear Group order $|GL_\lambda(\mathbb{F}_p)| = \prod_{i=0}^{\lambda-1} (p^\lambda - p^i)$, exact evaluations over $\mathbb{F}_{37}$, divergence $|GL_\lambda(\mathbb{F}_p)| \to \infty$ as $\lambda \to \infty$, and Section 5.2 Big-$\mathcal{O}$ asymptotic complexity bounds |
| `Papers/arxiv_2003_11936.lean` | Top-level umbrella module re-exporting all five modules |

## Scope & Formalization Notes

- Every definition, lemma, theorem, remark, algorithm correctness claim, and numerical example in
  `KalikaFibonacciAffine.tex` (`arXiv:2003.11936v1`) is formalized under standard Lean axioms, with
  no external axioms or unproved hypotheses.
- Minor index and sign discrepancies in displayed equations of `KalikaFibonacciAffine.tex` (such as
  the column-sum lower indices in eq. (3.8) and the radical expressions for $\alpha_1, \alpha_3$ in
  Section 4) are documented in `## Formalization Notes` alongside machine-checked
  counterexamples to the literal printed expressions and proofs of the amended statements.
