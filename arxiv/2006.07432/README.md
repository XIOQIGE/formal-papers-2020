# On the Skolem Problem and Prime Powers

## Formalization Notes

The following notes record minor boundary-case statement discrepancies identified while
formalizing `Skolem-arXiv2020.tex` (`arXiv:2006.07432v1`).
All main decidability and $\mathrm{NP}$-hardness results remain valid with the minor index
clarifications noted below. Each item has a compiling Lean 4 counterexample in
`Papers/arxiv_2006_07432/Errata.lean`.

### 1. Missing $k \ge 1$ condition in Lemma 3.4 (lines 778–779)

- **Source statement (`arXiv:2006.07432v1`)**: States that for any prime $p$ and any
  $k, \ell \in \mathbb{N}$ (where $0 \in \mathbb{N}$ throughout the paper, e.g., lines 639,
  708, 818), $v_\ell^{p^k} - u_{\ell p^k} \in p\mathfrak{O}$.
- **Note**: At $k = 0$, $p^0 = 1$ and $v_\ell - u_\ell = \sum_i (A_i(0) - A_i(\ell))\lambda_i^\ell$,
  which need not lie in $p\mathfrak{O}$ when the polynomials $A_i$ are non-constant. Note that
  the proof of Theorem 3.3 (line 818) already handles $k = 0$ separately by
  checking $u_\ell = 0$.
- **Counterexample (`modp2_counterexample_k_zero`)**: Take $K = \mathbb{Q}$, $m = 1$,
  $A_1(x) = x$, $\lambda_1 = 1$, $\ell = 1$, $p = 2$, and $k = 0$. Then $v_1 = 0$ and $u_1 = 1$,
  so $v_1^{2^0} - u_{1 \cdot 2^0} = -1 \notin 2\mathfrak{O}_{\mathbb{Q}}$.
- **Formalization**: `modp2_congruence` includes the hypothesis `1 ≤ k`, while Theorem 3.3
  (`secondCase_exists_zero_iff_bounded`) and Theorem 1.2 (`introthm_exists_zero_iff_bounded`)
  cover all $k \in \{0, \ldots, c\}$ by handling $k = 0$ directly.

### 2. Missing $k \ge 1$ condition in Lemma 4.4 (lines 940–944 and 957)

- **Source statement (`arXiv:2006.07432v1`)**: States that for any unramified prime $p$ and any
  $k, \ell \in \mathbb{N}$, $v_\ell - u_{\ell p^{k f(p)}} \in p\mathfrak{O}$, and remarks in
  the proof (line 957) that the congruences hold trivially when $k = 0$.
- **Note**: At $k = 0$, $p^{0 \cdot f(p)} = 1$, so the congruence
  $v_\ell \equiv v_{\ell p^{0 \cdot f(p)}} \pmod{p\mathfrak{O}}$ holds trivially, but the second
  congruence $v_\ell \equiv u_\ell \pmod{p\mathfrak{O}}$ fails when $A_i(\ell) \not\equiv A_i(0) \pmod{p\mathfrak{O}}$.
- **Counterexample (`modp3_counterexample_k_zero`)**: Take the Galois number field
  $K = \mathbb{Q}$, $m = 1$, $A_1(x) = x$, $\lambda_1 = 1$, $\ell = 1$, unramified prime
  $p = 2$ (with $f(2) = 1$), and $k = 0$. Then $v_1 - u_1 = -1 \notin 2\mathfrak{O}_{\mathbb{Q}}$.
- **Formalization**: `modp3_congruence` includes `1 ≤ k`, while Theorems 4.2, 4.1, and 1.3
  (`unramifiedResult_exists_zero_iff_bounded`, `generalResult_exists_zero_iff_bounded`,
  `introthm3_exists_zero_iff_bounded`) cover all $k \in \{0, \ldots, c\}$ by handling $k = 0$
  directly.

### 3. Zero exponents $k_j = 0$ in Lemma 4.7 (lines 1035–1048) and Theorems 4.5–4.6 (lines 1000–1061)

- **Source statement (`arXiv:2006.07432v1`)**: Defines
  $S_p(l_j; k_j) = \sum_{j=1}^t l_j p^{k_j f(p)}$ for $l_j, k_j \in \mathbb{N}$ (line 1000),
  states in Lemma 4.7 that $u_{S_p} - v_{S_1} \in p\mathfrak{O}$ for unramified $p$ (using the
  claim $S_p \in p\mathfrak{O}$ on line 1044), and deduces $p \mid N(v_{S_1}\mathfrak{O})$ in
  the proof of Theorem 4.6 (lines 1058–1059).
- **Note**: When some exponent $k_j = 0$ occurs with $l_j > 0$, we have
  $S_p \equiv L_0 := \sum_{k_j = 0} l_j \pmod{p}$, so
  $u_{S_p} \equiv \sum_i A_i(L_0) \lambda_i^{S_1} \pmod{p\mathfrak{O}}$ rather than
  $v_{S_1} = \sum_i A_i(0)\lambda_i^{S_1}$. In particular, $u_{S_p} - v_{S_1}$ need not lie in
  $p\mathfrak{O}$, and $u_{S_p} = 0$ does not imply $p \mid N(v_{S_1}\mathfrak{O})$.
- **Counterexample (`sump_counterexample_k_zero`)**: Take $K = \mathbb{Q}$, $m = 1$,
  $A_1(x) = x - 6$, $\lambda_1 = 1$ (so $u_n = n - 6$, $v_n = -6$), $c = 2$, $t = 2$,
  $l = (1, 1)$, $k = (1, 0)$, and unramified prime $p = 5$. Then $S_1 = 2 \in \mathcal{L}_2$
  ($v_2 = -6 \neq 0$), $S_5 = 5 + 1 = 6 \in \mathcal{Q}'_2(\mathbb{Q})$, and $u_{S_5} = 0$, yet
  $u_{S_5} - v_{S_1} = 6 \notin 5\mathfrak{O}_{\mathbb{Q}}$ and
  $5 \nmid N(v_{S_1}\mathfrak{O}_{\mathbb{Q}}) = 6$.
- **Formalization**: We prove the exact general congruence `sump_general_congruence` for
  arbitrary $k_j \in \mathbb{N}$, the amended Lemma 4.7 (`sump_congruence`) under
  `∀ j, l j ≠ 0 → 1 ≤ k j`, Theorems 4.6 and 4.5 on the positive-exponent sets
  `qSetSumPosGalois` / `nSetSumPosGalois` (`1 ≤ k j ≤ c`), and the unrestricted
  `sumtheorem_simple_exists_zero_iff_bounded` on full `nSetSumGalois` when $(u_n)$ is simple
  (constant coefficients, where $A_i(L_0) = A_i(0)$ holds unconditionally).

### 4. Intermediate bounds and standing hypothesis $u_1 \neq 0$ in Section 3.2 (lines 835–843)

- **Source text (`arXiv:2006.07432v1`)**: The concluding double-exponential bound
  $N(u_1\mathfrak{O}) \le (S \cdot 2^{3S})^{S^S}$ and $p \le (S \cdot 2^{3S})^{S^S}$ is valid
  for $S \ge 1$ and $u_1 \neq 0$, but three details in the prose derivation require adjustment:
  1. Line 835 writes $|\lambda_i| \le H(\lambda_i)$ in place of Cauchy's root bound
     $|\lambda_i| \le 1 + H(\lambda_i)$ (which still satisfies $1 + 2^S \le 2^{2S}$ for $S \ge 1$,
     preserving the final $2^{3S}$ factor). Witnessed by the golden ratio
     $\varphi = (1 + \sqrt{5})/2 > 1 = H(x^2 - x - 1)$ (`golden_ratio_exceeds_minpoly_height`).
  2. Line 835 writes $[K : \mathbb{Q}] \le m^S \le S^S$ instead of
     $[K : \mathbb{Q}] \le S^m \le S^S$. Witnessed by $m = 1$, $S = 3$, and
     $\mathbb{Q}(\sqrt[3]{2})$ of degree $3 > 1^3$ (`degree_bound_exceeds_m_pow_S`).
  3. Line 843 omits restating the standing $u_1 \neq 0$ assumption from the proof of Theorem 1.1
     (line 709). Without $u_1 \neq 0$, the simple sequence $u_n = 1^n + (-1)^n$ has distinct
     algebraic integer roots $1, -1$, satisfies $u_1 = 0$, and vanishes at every odd prime $p$
     (`complexity_bound_needs_u1_ne_zero`).
- **Formalization**: `absNorm_u1_le_double_exp` and `prime_le_double_exp_of_zero` establish the
  paper's exact bound $(S \cdot 2^{3S})^{S^S}$ via Cauchy's root bound and the corrected degree
  bound $[K : \mathbb{Q}] \le S^m \le S^S$, with explicit hypothesis `u 1 ≠ 0` for the prime
  bound. (Line 835 also contains a typographical slip bounding $\log_2 |A_i| + 1$ by $2^S$
  instead of $S$, and line 708 in the proof of Theorem 1.1 writes $u_1 = A_1 + \cdots + A_m$
  for $A_1\lambda_1 + \cdots + A_m\lambda_m$; neither affects the theorem statements.)

## Source & Attribution

- **Title**: *On the Skolem Problem and Prime Powers*
- **Author(s)**: George Kenison, Richard Lipton, Joël Ouaknine, James Worrell
- **Copyright**: Copyright © 2020 George Kenison, Richard Lipton, Joël Ouaknine, James Worrell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.07432 (`arXiv:2006.07432v1`); DOI: https://doi.org/10.1145/3373207.3404036; arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled theorems, lemmas, corollaries, the worked order-5
example, the quantitative double-exponential prime bound, and the $\mathrm{NP}$-hardness
reductions of `arXiv:2006.07432v1` (`Skolem-arXiv2020.tex`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s.

- **Decidability results (Sections 1, 3, 4)**: For every decidability theorem, we prove both the
  effective ideal-norm / discriminant prime bound reducing zero-existence over the infinite
  index set to an explicit finite search range, and a computable Boolean decision procedure
  verified equivalent to zero-existence (parameterized by finite computable algebraic number
  theory data: ideal norms, discriminant, inertial degrees, and term zero-testing).
- **Complexity upper bound (Section 3.2)**: We prove Cauchy's root bound, the splitting-field
  degree bound $[K : \mathbb{Q}] \le S^S$, the ideal-norm bound
  $N(u_1\mathfrak{O}) \le (S \cdot 2^{3S})^{S^S}$, and the resulting double-exponential prime
  bound $p \le (S \cdot 2^{3S})^{S^S}$ under the standing hypothesis $u_1 \neq 0$.
- **$\mathrm{NP}$-hardness results (Section 5)**: We formalize binary Subset Sum and cyclotomic
  integer linear recurrence sequences directly on `LinearRecurrence ℤ` with binary encodings,
  and prove unconditional $\mathrm{NP}$-hardness (`Computability.IsNPHard`) of both the
  cyclotomic Skolem Problem (Theorem 5.4) and the prime cyclotomic Skolem Problem
  (Theorem 5.6) via polynomial-time many-one reductions from 3-SAT through Partition
  and Subset Sum.
- **Boundary-case notes**: Four minor boundary-case statement discrepancies (involving $k = 0$
  in Lemma 3.4, Lemma 4.4, Lemma 4.7 / Theorems 4.5–4.6, and intermediate bounds in
  Section 3.2) are documented with compiling counterexamples in `## Formalization Notes` and
  `Errata.lean`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2006_07432` under `Papers/arxiv_2006_07432/`.

| Module | Contents | Paper correspondence |
|:--- |:--- |:--- |
| `Defs.lean` | Exponential polynomials, `IsCFinite` bridge, index sets, `pow_absNorm_sub_mem`, `dvd_absNorm_of_span_dvd`, `le_absNorm_of_span_dvd`, `finite_primes_span_dvd` | Section 2 (Theorem 2.1), Section 3 (Lemma 3.2), index sets |
| `IntCoeffDecidability.lean` | `freshmans_dream_pow_prime_pow`, `firstCase_*` / `decideFirstCase`, `modp2_congruence`, `secondCase_*` / `decideSecondCase`, `introthm_*` / `decideIntroThm`, `exampleSeq_*`, Cauchy root bound, `absNorm_u1_le_double_exp`, `prime_le_double_exp_of_zero` | Section 1 (Theorem 1.1, Theorem 1.2, Example 1.4), Section 3 (Corollary 3.1, Theorem 3.3, Lemma 3.4, Section 3.2) |
| `GaloisCoeffDecidability.lean` | `flt_general_unramified`, `modp3_congruence`, `unramifiedResult_*` / `decideUnramifiedResult`, `finite_rSetGalois`, `generalResult_*` / `decideGeneralResult`, `introthm3_*` / `decideIntroThm3`, `sump_general_congruence`, `sump_congruence`, `sump_congruence_simple`, `finite_rSetSumGalois`, `sumtheoremQ_*` / `decideSumTheoremQ`, `sumtheorem_*` / `decideSumTheorem` | Section 1 (Theorem 1.3), Section 4 (Theorem 4.1, Theorem 4.2, Lemma 4.3, Lemma 4.4, Theorem 4.5, Theorem 4.6, Lemma 4.7) |
| `HardnessAlgebra.lean` | `chinese_remainder_fin`, `dirichlet_primes_in_ap`, `crt_dirichlet_distinct_primes`, `nth_prime_le_poly`, `CyclotomicLRS`, `cyclotomicSelectorPoly`, `exists_subsetSumSeq_eq_zero_iff`, `exists_odd_prime_tau_eq_zero_iff`, `exists_prime_tau_eq_zero_iff` | Section 5 (Theorem 5.1, Theorem 5.2, Corollary 5.3, Lemma 5.5, Lemma 5.7) |
| `BinaryPolyTime.lean` | Binary encodings (`encodeSignedInt`, `encodeSubsetSum`, `encodeCyclotomicLRS`), poly-time unary primality & `nth`-prime, poly-time binary multi-addition & signed subtraction, `subsetSumLanguage_isNPHard` | Section 5 (binary Subset Sum hardness) |
| `HardnessComplexity.lean` | `computableInPolyTime_subsetSumCyclotomicLRS`, `cyclotomicSkolemLanguage_isNPHard`, `computableInPolyTime_primeSubsetSumCyclotomicLRS`, `primeCyclotomicSkolemLanguage_isNPHard`, `oddPrimeCyclotomicSkolemLanguage_isNPHard`, `skolem_hardness_witness_separation` | Section 5 (Theorem 5.4, Theorem 5.6) |
| `Errata.lean` | Compiling counterexamples on `K = ℚ` and `AdjoinRoot (X^3 - 2)` for each note in `## Formalization Notes` | Boundary-case formalization notes |

## Building

```bash
lake build
```
