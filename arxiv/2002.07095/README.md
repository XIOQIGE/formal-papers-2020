# Product Subset Problem: Applications to Number Theory and Cryptography

## Formalization Notes

The following seven statement adjustments and local guards were identified while formalizing K. A. Draziotis, V. Martidis, and S. Tiganourias, *Product Subset Problem: Applications to number theory and cryptography* (`arXiv:2002.07095v3`, `product_subset_5.tex`). Each item cites the exact compiled source location, states the amended formulation, and references compiling Lean theorems and counterexamples on canonical number-theoretic carriers.

### 1. Cardinality of Fixed-Weight Half-Sets (`product_subset_5.tex`, Section 3, line 183; Section 3.1, line 237)

- **Compiled source statement**: For subsets $I_1, I_2 \subseteq \{0, 1, \dots, n\}$ and weights $h_1, h_2$, the paper states
  $$|U_{h_1}(I_1)| = \binom{|I_1|}{h_1}, \qquad |U_{h_2}(I_2, c)| = \binom{|I_2|}{h_2}$$
  without assuming that distinct $h_k$-subsets of $I_k$ have distinct products in $(\mathbb{Z}/\Lambda\mathbb{Z})^\times$.
- **Note**: In general, $U_{h_1}(I_1)$ and $U_{h_2}(I_2, c)$ are images of $\binom{I_1}{h_1}$ and $\binom{I_2}{h_2}$ under the subset-product map (and left multiplication by $c$), so only the upper bounds $|U_{h_1}(I_1)| \le \binom{|I_1|}{h_1}$ and $|U_{h_2}(I_2, c)| \le \binom{|I_2|}{h_2}$ hold unconditionally, with equality if and only if the subset-product map is injective on $\binom{I_k}{h_k}$.
- **Counterexample and formalization**:
  - Counterexample (`erratum1_weightSet_card_lt` in [`ErrataCounterexamples.lean`](Papers/arxiv_2002_07095/ErrataCounterexamples.lean)): In $(\mathbb{Z}/7\mathbb{Z})^\times$ with pairwise distinct elements $\mathcal{P} = (1, 2, 3, 6)$, $I_1 = \{0, 1, 2, 3\}$, and $h_1 = h_2 = 2$, the collision $1 \cdot 6 \equiv 2 \cdot 3 \equiv 6 \pmod 7$ yields $|U_2(I_1)| = |U_2(I_1, 1)| = 5 < \binom{4}{2} = 6$.
  - Amended statements: `card_weightLeftSet_le`, `card_weightRightSet_le`, `card_weightLeftSet_eq_of_injOn`, `card_weightRightSet_eq_of_injOn` in [`SubsetProduct.lean`](Papers/arxiv_2002_07095/SubsetProduct.lean), and necessary-and-sufficient characterizations `card_weightLeftSet_eq_iff_injOn`, `card_weightRightSet_eq_iff_injOn` in [`ErrataCounterexamples.lean`](Papers/arxiv_2002_07095/ErrataCounterexamples.lean).

### 2. Lower Bound of the $U_1$ Union in Remark 3.1 (`product_subset_5.tex`, Section 3, lines 185–191, Remark 3.1)

- **Compiled source statement**: Remark 3.1 expresses the Algorithm 1 left half-set as
  $$U_1 = \bigcup_{h_1=1}^{\lceil n/2 \rceil + 1} U_{h_1}(\{0, 1, \dots, \lceil n/2 \rceil\}; \mathcal{P}, \Lambda),$$
  starting at $h_1 = 1$, whereas the matching union for $U_2$ on line 190 starts at $h_2 = 0$.
- **Note**: Because $U_1$ ranges over all binary vectors $\varepsilon_i \in \{0, 1\}$ (Algorithm 1, line 124), the all-zero vector contributes the empty product $1 \in U_0(I_1)$. Starting the union at $h_1 = 1$ omits $1$ whenever no nonempty subset of $I_1$ has product $1$ (for instance, in $(\mathbb{Z}/11\mathbb{Z})^\times$ with $u = (2, 3, 5)$ and $I_1 = \{0, 1\}$, $1 \in U_1$ while $1 \notin \bigcup_{h_1=1}^2 U_{h_1}(I_1)$).
- **Formalization**: `leftHalfSet_eq_biUnion_weightLeftSet` and `rightHalfSet_eq_biUnion_weightRightSet` in [`SubsetProduct.lean`](Papers/arxiv_2002_07095/SubsetProduct.lean) index both unions over $h \in \{0, \dots, |I_k|\}$.

### 3. Storage-Bit Complexity Inequality in Eq. (3.1) (`product_subset_5.tex`, Section 3.1, lines 244–246, Eq. (3.1))

- **Compiled source statement**: Equation (3.1) states the strict inequality $\mathbb{M} < (4Q + b)S_b + (n + 1)B$ (bits) for $S_b = \binom{b}{h_1}$.
- **Note**: In the collision-free regime $|U_{h_1}^*(I_1)| = \binom{b}{h_1}$ assumed on line 237, storing $|U_{h_1}^*(I_1)|$ records of $(4Q + b)$ bits plus $(n + 1)$ entries of $B$ bits attains the right-hand side with equality.
- **Formalization**: `baMsppStorageBits_le` in [`SubsetProduct.lean`](Papers/arxiv_2002_07095/SubsetProduct.lean) proves the sharp non-strict upper bound $(4Q + b)|U_{h_1}^*(I_1)| + (n + 1)B \le (4Q + b)\binom{b}{h_1} + (n + 1)B$.

### 4. Lemma 3.5: Sample-Space Bound and Multi-Solution Success Probability (`product_subset_5.tex`, Section 3.3, lines 288–294, Lemma 3.5)

- **Compiled source statement**: Lemma 3.5 states that for positive integers $h_1, h_2$ with $\ell = h_1 + h_2$ and uniformly random disjoint $b$-subsets $(I_1, I_2)$ of $\{0, \dots, n\}$, the probability that $U_{h_1}(I_1) \cap U_{h_2}(I_2, c) \neq \emptyset$ equals $\mathbb{P} = \binom{b}{h_1}\binom{b}{h_2} / \binom{n+1}{\ell}$.
- **Note**:
  1. Disjoint $b$-element subsets $(I_1, I_2)$ of $\{0, \dots, n\}$ exist if and only if $2b \le n + 1$ (`disjointPairFinset_nonempty_iff`).
  2. For any single weight-$\ell$ solution $I$, the split event $|I \cap I_1| = h_1 \land |I \cap I_2| = h_2$ has exact probability $\mathbb{P}$ (`uniformOn_disjointPairFinset_inter_card_real`). Consequently, the $\mathrm{BA\_MSPP}$ success event satisfies $\Pr[U_{h_1}(I_1) \cap U_{h_2}(I_2, c) \neq \emptyset] \ge \mathbb{P}$ whenever at least one weight-$\ell$ solution exists, with exact equality $= \mathbb{P}$ when there is a *unique* weight-$\ell$ solution. When multiple weight-$\ell$ solutions exist, the success probability can strictly exceed $\mathbb{P}$ (for example, in $(\mathbb{Z}/7\mathbb{Z})^\times$ with $u = (2, 3, 1, 6, 5)$, $c = 6$, $n = 4$, $b = 2$, and $h_1 = h_2 = 1$, two weight-$2$ solutions give success probability $2/3 > 2/5 = \mathbb{P}$).
- **Formalization**: `disjointPairFinset_nonempty_iff`, `uniformOn_disjointPairFinset_inter_card_real`, `le_uniformOn_baMsppSuccess_real`, and `uniformOn_baMsppSuccess_real_of_unique` in [`BirthdayProbability.lean`](Papers/arxiv_2002_07095/BirthdayProbability.lean).

### 5. Cardinality of the Hashed Half-Set Union (`product_subset_5.tex`, Section 3.4, line 362)

- **Compiled source statement**: To bound $r$-multicollisions in $U_{h_1}^*(I_1) \cup U_{h_2}^*(I_2, c)$, the paper writes
  $$S_b = |U_{h_1}^*(I_1) \cup U_{h_2}^*(I_2, c)| = \binom{|I_1|}{h_1} + \binom{|I_1|}{h_2}.$$
- **Note**: Besides the index typo $|I_1|$ instead of $|I_2|$ in the second binomial coefficient, the cardinality of a union equals the sum of the binomial coefficients only when (a) $U_{h_1}^*(I_1)$ and $U_{h_2}^*(I_2, c)$ are disjoint (whereas a successful birthday collision means precisely $U_{h_1}^*(I_1) \cap U_{h_2}^*(I_2, c) \ne \emptyset$) and (b) neither half-set experiences internal product or hash collisions.
- **Counterexample and formalization**:
  - Counterexamples (`erratum2_union_card_lt` and `erratum2_union_card_lt_injective_pool` in [`ErrataCounterexamples.lean`](Papers/arxiv_2002_07095/ErrataCounterexamples.lean)): Over $(\mathbb{Z}/7\mathbb{Z})^\times$ with disjoint index sets $I_1 = \{0, 1\}$, $I_2 = \{2, 3\}$, weights $h_1 = h_2 = 1$, and the collision-free identity hash, taking $u = (2, 3, 4, 5)$ and $c = 1$ gives $U_1^*(I_1) = \{2, 3\} = U_1^*(I_2, 1)$, so $|U_1^*(I_1) \cup U_1^*(I_2, 1)| = 2 < \binom{2}{1} + \binom{2}{1} = 4$.
  - Amended statements: `card_union_hashedWeightSet_le` and `card_union_hashedWeightSet_lt_of_inter_nonempty` in [`ErrataCounterexamples.lean`](Papers/arxiv_2002_07095/ErrataCounterexamples.lean).

### 6. Lemma 4.1 & Section 4.2.1: Naccache–Stern Large-Hamming-Weight Reduction (`product_subset_5.tex`, Section 4.2.1, lines 422–432, Lemma 4.1)

- **Compiled source statement**: For an $(n + 1)$-bit message $m \in \{0, 1\}^{n+1}$ of Hamming weight $H_m = n + 1 - \varepsilon$ with ciphertext $c = \mathrm{Enc}(m)$, the paper defines
  $$c' = c^{-1} u_n^2 \prod_{i=0}^{n-1} u_i$$
  and states in Lemma 4.1 (lines 425–427) that $c'$ decrypts to $m' = 2^{n+1} + 2^n - m - 1$ with Hamming weight $H_{m'} = \varepsilon + 1$, concluding at line 432 that $H_m \ge b$ reduces to $H_{m'} < b$.
- **Note**:
  1. Expanding $c' = \prod_{i=0}^{n-1} u_i^{1 - m_i} \cdot u_n^{2 - m_n}$, the decryption formula $m' = 2^{n+1} + 2^n - m - 1$ holds if and only if the most significant bit is $m_n = 1$ (i.e. $2^n \le m < 2^{n+1}$). When $m_n = 0$, $m' \ge 2^{n+1}$ lies outside the $(n + 1)$-bit message space $\{0, \dots, 2^{n+1} - 1\}$ (whereas NSK decryption always returns a value $< 2^{n+1}$), and $c'$ contains the factor $u_n^2$ whose $s$-th power is $p_n^2 \bmod p$ (either wrapping modulo $p$ as in $p = 7$, or remaining unreduced as in $p = 11$ where $\gcd(p_n, (c')^s \bmod p) = p_n$ decodes bit $n$ as $1$ rather than $2$).
  2. Even when $m_n = 1$, $H_{m'} = \varepsilon + 1 = n + 2 - H_m$, so $H_{m'} < b$ requires $H_m > n + 2 - b$ rather than $H_m \ge b$ (where $b \le n / 2$). Replacing $c'$ by the symmetric $(n + 1)$-bit complement $c'' = c^{-1} \prod_{i=0}^n u_i$ decrypts to $m'' = 2^{n+1} - 1 - m$ of Hamming weight $\varepsilon = n + 1 - H_m$ for *every* $m < 2^{n+1}$, giving $H_{m''} < b$ whenever $H_m > n + 1 - b$.
- **Counterexamples and formalization**:
  - Counterexamples:
    - `section4_topBit_formula_counterexample` in [`NaccacheStern.lean`](Papers/arxiv_2002_07095/NaccacheStern.lean) and `erratum3_safe_prime_7_msb_zero` in [`ErrataCounterexamples.lean`](Papers/arxiv_2002_07095/ErrataCounterexamples.lean): On the safe-prime NSK key $p = 7 = 2 \cdot 3 + 1$, $n = 1$, $s = 5$, $u = (4, 5) \in (\mathbb{Z}/7\mathbb{Z})^\times$, the valid message $m = 1$ ($01_2$, $H_m = 1$, $\varepsilon = 1$) has $m' = 4 \ge 2^2$, while $c'$ decrypts to $1 \ne 4$ with Hamming weight $1 \ne 2 = \varepsilon + 1$.
    - `erratum3_safe_prime_11_msb_zero` in [`ErrataCounterexamples.lean`](Papers/arxiv_2002_07095/ErrataCounterexamples.lean): On $p = 11 = 2 \cdot 5 + 1$, $n = 1$, $s = 3$, $u = (7, 9) \in (\mathbb{Z}/11\mathbb{Z})^\times$ (where $p_1^2 = 9 < 11$ avoids wraparound modulo $p$), $m = 1$ gives $c'$ decrypting to $2 \ne 4$ with Hamming weight $1 \ne 2$.
    - `erratum3_safe_prime_47_threshold` and `erratum3_threshold_boundary` in [`ErrataCounterexamples.lean`](Papers/arxiv_2002_07095/ErrataCounterexamples.lean): On $p = 47 = 2 \cdot 23 + 1$, $n = 2$, $s = 3$, $u = (21, 28, 39) \in (\mathbb{Z}/47\mathbb{Z})^\times$ with $b = 1 \le n / 2$, $m = 5$ ($101_2$, $H_m = 2 \ge b$) decrypts via $c'$ to $m' = 6$ ($110_2$) with $H_{m'} = 2 \not< 1 = b$; similarly for $m = 1$ ($001_2$, $H_m = 1 \ge b$), the bitwise complement $2^3 - 1 - 1 = 6$ has weight $2 \not< 1 = b$.
  - Amended statements: `nskDecrypt_nskTopBitComplementCiphertext_of_topBit` (conditional on $2^n \le m < 2^{n+1}$) and `nskDecrypt_nskComplementCiphertext`, `msgHammingWeight_complementMsg`, `msgHammingWeight_complementMsg_lt` (for all $m < 2^{n+1}$) in [`NaccacheStern.lean`](Papers/arxiv_2002_07095/NaccacheStern.lean).

### 7. Algorithm 4, Step 8: Complement-Size Guard for Carmichael Generation (`product_subset_5.tex`, Section 4.4, lines 516–533, Algorithm 4, Step 8)

- **Compiled source statement**: In Step 8 of Algorithm 4 (line 528), after finding $T \subseteq \mathcal{P}$ with $\prod_{p \in T} p \equiv B = \prod_{p \in \mathcal{P}} p \pmod{\Lambda}$, the algorithm checks $|T| \ge 2$ and returns $B / \prod_{p \in T} p = \prod_{p \in \mathcal{P} \setminus T} p$.
- **Note**: For the complement product $\prod_{p \in \mathcal{P} \setminus T} p$ to be composite (and hence a Carmichael number by Korselt's criterion), the remaining set $\mathcal{P} \setminus T$ must contain at least two primes; checking only $|T| \ge 2$ permits $|\mathcal{P} \setminus T| \le 1$, which yields $1$ or a single prime. For instance, when $\Lambda = 12$ and $\mathcal{P} = \{5, 7, 13\}$ ($B = 455$), the subset $T = \{5, 7\}$ satisfies $|T| = 2 \ge 2$ and $35 \equiv 455 \pmod{12}$, yet $B / 35 = 13$ is prime rather than a Carmichael number.
- **Formalization**: `erdos_step8_isCarmichael` in [`CarmichaelNumbers.lean`](Papers/arxiv_2002_07095/CarmichaelNumbers.lean) requires $2 \le |\mathcal{P} \setminus T|$ directly, while `erdos_step8_isCarmichael_of_half_bound`, `erdos_step8_of_groupMsppSol`, and `erdos_step8_of_baMspp` enforce Algorithm 2's half-size bound $|T| \le (|\mathcal{P}| - 1) / 2$ with $3 \le |\mathcal{P}|$, which implies $2 \le |\mathcal{P} \setminus T|$.

## Source & Attribution

- **Title**: *Product Subset Problem : Applications to number theory and cryptography*
- **Author(s)**: K. A. Draziotis, V. Martidis, S. Tiganourias
- **Copyright**: Copyright © 2020 K. A. Draziotis, V. Martidis, S. Tiganourias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.07095v3 (`arXiv:2002.07095v3`); arXiv math.NT (submitted 2020, v3 updated 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, algorithms, lemmas, propositions, and concrete numerical witnesses of `arXiv:2002.07095v3` (`product_subset_5.tex`, Sections 1–4) inside `namespace Papers.arxiv_2002_07095`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

- **Coverage**: Every mathematical statement in Sections 1–4 (Definitions 1.1–1.3 and Eqs. (1.1)–(1.2) for $\mathrm{SPP}$, $\mathrm{MSPP}_\Lambda$, and $\mathrm{MSPP}_G$; Section 2 density, Algorithm 1, and Eq. (2.1); Section 3 Definitions 3.1–3.3, Example 3.4, Remark 3.1, fixed-weight half-sets, Algorithm 2 $\mathrm{BA\_MSPP}_\Lambda$, Remark 3.2, and Eq. (3.1) storage complexity; Section 3.3 Lemma 3.5 success probability, hypergeometric specialization, Figure 1 parameter sensitivity, Proposition 3.6 optimal split $(\lfloor \ell/2 \rfloor, \lceil \ell/2 \rceil)$, Lemma 3.7, and Eq. (3.3); Section 3.4 Lemma 3.8 and Eq. (3.4) $r$-multicollision expectation; Sections 4.1–4.2 Naccache–Stern knapsack key generation, Eq. (4.1), encryption, decryption, Algorithm 3 birthday attack, Lemma 4.1 complement reduction, and known-bits reduction; Section 4.4 Propositions 4.2–4.3 Korselt's and Carmichael's criteria, the first 16 Carmichael numbers, and Erdős's Algorithm 4) is formalized and proved. Section 4.3 (Tables 2–3, Figure 2) reports empirical C++/GMP/OpenMP CPU benchmarks and Mathematica curve-fitting data, and Section 5 contains concluding remarks.
- **Formalization adjustments**: Seven local repairs and clarifications (fixed-weight half-set cardinalities in Section 3 / 3.1, Remark 3.1's $h_1 = 0$ lower bound, Eq. (3.1)'s non-strict inequality, Lemma 3.5's $2b \le n + 1$ and existence/uniqueness conditions, hashed union cardinality in Section 3.4, Lemma 4.1's $m_n = 1$ condition and threshold inequality in Section 4.2.1, and Algorithm 4 Step 8's complement-size guard in Section 4.4) are documented with concrete counterexamples and sharp amended theorems in `## Formalization Notes` and [`ErrataCounterexamples.lean`](Papers/arxiv_2002_07095/ErrataCounterexamples.lean).

## Module Map

| Source Section (`product_subset_5.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Defs. 1.1–1.3, Eqs. (1.1)–(1.2)), Section 2 (Alg. 1, Eq. (2.1)), Section 3 & 3.1 (Defs. 3.1–3.3, Example 3.4, Remarks 3.1–3.2, Alg. 2, Eq. (3.1)) | [`SubsetProduct.lean`](Papers/arxiv_2002_07095/SubsetProduct.lean) | `HasSubsetProduct`, `IsGroupMsppVec`, `IsGroupMsppSubset`, `IsMsppModEq`, `msppDensity`, `groupMsppSol`, `minHammingWeight`, `leftHalfSet`, `rightHalfSet`, `birthday_equation_iff`, `mem_inter_leftHalfSet_rightHalfSet_iff`, `weightLeftSet`, `weightRightSet`, `baMspp_iff_exists_split`, `baMsppStorageBits_le`, `example3_4_mspp_witness` |
| Sections 3.3–3.4 (Lemma 3.5, Figure 1, Prop. 3.6, Lemma 3.7, Eq. (3.3), Lemma 3.8, Eq. (3.4)) | [`BirthdayProbability.lean`](Papers/arxiv_2002_07095/BirthdayProbability.lean) | `disjointPairFinset`, `uniformOn_disjointPairFinset_inter_card_real`, `le_uniformOn_baMsppSuccess_real`, `uniformOn_baMsppSuccess_real_of_unique`, `map_card_inter_uniformOn_disjointPairFinset`, `integral_id_map_cast_hypergeometricMeasure_half`, `binomial_rearrangement_identity`, `isGreatest_splitSuccessProb_half_pair`, `prob_inc_b_gt_inc_h`, `integral_multiCollisionCount_uniformOn`, `tendsto_multiCollision_ratio_one` |
| Sections 4.1–4.2 (NSK cryptosystem, Eq. (4.1), Alg. 3, Lemma 4.1, Sections 4.2.1–4.2.2) | [`NaccacheStern.lean`](Papers/arxiv_2002_07095/NaccacheStern.lean) | `IsSafePrime`, `IsValidNskModulus`, `exists_greatest_validNskModulus`, `nskPubKeyUnit`, `nskEncrypt`, `nskDecrypt`, `nskDecrypt_nskEncrypt`, `nskEncrypt_injective`, `alg3_nsk_attack_sound`, `alg3_nsk_attack_complete`, `nskDecrypt_nskTopBitComplementCiphertext_of_topBit`, `nskDecrypt_nskComplementCiphertext`, `known_bits_reduction_iff`, `alg3_known_bits_attack_sound`, `nsk_concrete_witness_7` |
| Section 4.4 (Props. 4.2–4.3 Korselt/Carmichael criteria, Alg. 4) | [`CarmichaelNumbers.lean`](Papers/arxiv_2002_07095/CarmichaelNumbers.lean) | `isCarmichael_iff_paper_def`, `korselt_criterion`, `carmichaelLambda`, `carmichaelLambda_eq_carmichael`, `carmichael_1912_criterion`, `carmichael_odd_and_three_primeFactors`, `first_sixteen_carmichael_numbers`, `erdosPrimePool`, `erdos_step5_isCarmichael`, `erdos_step8_isCarmichael`, `erdos_step8_isCarmichael_of_half_bound`, `alg4_concrete_witness_36`, `alg4_baMspp_witness_36` |
| Sections 3, 3.1, 3.4, 4.2.1 (Formalization notes counterexamples & adjusted formulations) | [`ErrataCounterexamples.lean`](Papers/arxiv_2002_07095/ErrataCounterexamples.lean) | `card_weightLeftSet_eq_iff_injOn`, `erratum1_weightSet_card_lt`, `card_union_hashedWeightSet_le`, `erratum2_union_card_lt`, `erratum2_union_card_lt_injective_pool`, `erratum3_safe_prime_7_msb_zero`, `erratum3_safe_prime_11_msb_zero`, `erratum3_safe_prime_47_threshold`, `erratum3_threshold_boundary` |
