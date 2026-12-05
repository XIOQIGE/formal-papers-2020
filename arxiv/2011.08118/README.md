# On Cross Hyperoperatorial Migration of Properties, Related to Natural Number Division Operator

Lean 4 formalization of V. Sh. Tlyusten and V. B. Tlyachev, *On Cross Hyperoperatorial Migration of Properties, Related to Natural Number Division Operator* (`arXiv:2011.08118v1`).

## Formalization Notes

- **Positive integers $\mathbb{N}$ vs nonnegative integers $\mathbb{N}_0$**: Section 1 defines $\mathbb{N} = \{1, 2, \dots\}$ as the positive integers and $\mathbb{N}_0 = \mathbb{N} \cup \{0\}$. Because Lean's `ℕ` represents $\mathbb{N}_0$, statements quantified over $\mathbb{N}$ in the paper carry explicit positivity hypotheses (`0 < x`, `0 < a`, etc.) on `ℕ`, complemented by zero-boundary sharpness witnesses (such as $H_1(a, 0) = 1 \neq a \cdot 0$, $H_2(0, 2) = 1 \neq 0^2$, and $2^0 = 3^0 = 1$) and unconditional `↔` characterizations.
- **Intermediate exponent notation in Lemma 1**: In equation `(8)` of the proof of Lemma 1, substituting $d_1 = d_2^{c_2}$ into $D = d_1^{D_1}$ is printed at the intermediate display as $d_2^{c_2^{D_1}}$ before writing the product exponent $c_2 c_3 \cdots c_s D_1$ at the conclusion of the proof; `exists_isBiprime_pow_of_isBiDecomposable` uses $(d_2^{c_2})^{D_1} = d_2^{c_2 D_1}$ directly, and the statement of Lemma 1 holds unchanged.

## Source & Attribution

- **Title**: *On Cross Hyperoperatorial Migration of Properties, Related to Natural Number Division Operator*
- **Author(s)**: V. Sh. Tlyusten, V. B. Tlyachev
- **Copyright**: Copyright © 2020 V. Sh. Tlyusten, V. B. Tlyachev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.08118 (`arXiv:2011.08118v1`); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, worked numerical example, and open problem in Sections 1–4 of `arXiv:2011.08118v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture hypotheses.

In addition to proving all results of Sections 1–3, this formalization resolves the open *Hypothesis on $r$-decomposability* posed in Section 4 across all hyperoperator ranks $r \in \mathbb{N}_0$:

- **$r = 0$ (addition)**: holds (`rDecomposabilityHypothesis_zero`), as $1$ is the unique $0$-prime and every $M > 1$ has the unique representation `List.replicate M 1`.
- **$r = 1$ (multiplication)**: fails (`not_rDecomposabilityHypothesis_one`) because ordered prime factorizations are non-unique on composite numbers with distinct prime divisors (`rmul 1 [2, 3] = 6 = rmul 1 [3, 2]`).
- **$r = 2$ (exponentiation)**: holds (`rDecomposabilityHypothesis_two`), which is the main Theorem on exponential bi-decomposability (Theorem 1).
- **$r \ge 3$ (tetration and all higher ranks)**: fails (`not_rDecomposabilityHypothesis_of_three_le`), witnessed by $M = H_r(4, 2)$ (in particular $M = 256$ for tetration $r = 3$, `not_exists_rmul_three_isRPrime_256`), which is $r$-decomposable via $(4, 2)$ yet admits no representation as an $r$-product of $r$-primes because $4 = H_r(2, 2)$ is not $r$-prime and $(4, 2)$ is the unique nontrivial rank-$r$ decomposition of $H_r(4, 2)$.

Consequently, `RDecomposabilityHypothesis r ↔ r = 0 ∨ r = 2` (`rDecomposabilityHypothesis_iff`), and over positive ranks $r \in \mathbb{N} = \{1, 2, \dots\}$ it holds exclusively at $r = 2$ (`rDecomposabilityHypothesis_iff_of_pos`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1 (Introduction, Eqs. `(1)`–`(3)`, Definition 1) | `Papers/arxiv_2011_08118/Hyperoperator.lean` | Rank signum seed `sgn`, Goodstein-style hyperoperator `hyperop`, low-rank closed forms and zero-boundary witnesses, strict monotonicity, associativity characterization (`r = 0, 1` only), left-inverse `hyperopInv` (`y - a`, `y / a`, `Nat.log a y`), and right-to-left rank-`r` multiplicator `rmul` with worked examples. |
| Section 2 (The rank's cross over divisibility, Eqs. `(4)`–`(5)`, Definitions 2–3) | `Papers/arxiv_2011_08118/Divisibility.lean` | `IsRDecomposable`, `IsRPrime`, `IsBiDecomposable`, `IsBiprime`, low-rank characterizations (`M = 1` at `r = 0`, `Nat.Prime` and `Nat.Coprime` at `r = 1`, perfect-power indecomposability at `r = 2`), common `r`-divisors `IsCommonRDivisor`, `r`-coprimes `AreRCoprime`, `r`-divisors `IsRDivisor`, `r`-quotients `rQuotient`, and worked examples (`6`, `9`, and `3` dividing `5, 6, 9` at ranks `0, 1, 2`). |
| Section 3 (The exponential decomposability, Eqs. `(6)`–`(17)`, Lemmas 1–2, Theorem 1) | `Papers/arxiv_2011_08118/ExponentialDecomposition.lean` | Biprime base peeling (Lemma 1) and prime-valuation `gcd` characterization of biprimes, unsolvability of $a^x = b^y$ over positive integers for distinct biprimes (Lemma 2), top-down exponential towers `powTower` and reversal equivalence with `rmul 2`, Theorem 1 (unique biprime tower decomposition in both `powTower` and `rmul 2` forms), and canonical witnesses `biprimeTower` / `biprimeFactors` with benchmarks (`6, 9, 16, 36, 81, 256`). |
| Section 4 (Conclusion, Open Problems) | `Papers/arxiv_2011_08118/HigherRank.lean` | Formalization of `RDecomposabilityHypothesis r`, equivalence with the split `r`-prime / multi-factor disjunction, and complete classification across all ranks (`r = 0`, `r = 1`, `r = 2`, and disproof for every `r ≥ 3`). |
| Umbrella | `Papers/arxiv_2011_08118.lean` | Re-exports all modules of the formalization under `namespace Papers.arxiv_2011_08118`. |
