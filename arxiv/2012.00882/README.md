# Formalization of *The Generalized Superfactorial, Hyperfactorial and Primorial Functions* (`arXiv:2012.00882v1`)

## Formalization Notes

The notes below record the compiled-source statement discrepancies and proof/display notes found in Vignesh Raman's *The Generalized Superfactorial, Hyperfactorial and Primorial Functions* (`AIOS.tex`, `arXiv:2012.00882v1`, compiled body lines `1–728`). Each item is paired with compiling Lean 4 counterexamples on `ℕ` or `ℚ` (satisfying the paper's standing assumptions) and repaired Lean 4 declarations in [Errata.lean](Papers/arxiv_2012_00882/Errata.lean) and the section modules.

---

### 1. Statement Notes

#### 1.1 Section 6, Lemma 6.5 — missing lower bound $n \ge 1$ (`AIOS.tex`, lines 345–347)

- **Compiled statement**:
  $$\alpha_{\mathfrak{p}}^{(n+1)}(x) = \alpha_{\mathfrak{p}}^{(n)}(P_x)$$
  with no explicit restriction on $n$ (nor on $x$ for the $1$-indexed prime $P_x$ of Definition 6.1).
- **Note**: Definition 6.2 explicitly includes degree $n = 0$ via $\mathfrak{p}^{(0)}(P_k) = P_k$ (and, unlike Theorems 6.6 and 6.7 which state $n \ge 2$, Lemma 6.5 states no lower bound on $n$). At $n = 0$ and $x = 2$ (where $P_2 = 3$ is well-defined),
  $$\alpha_{\mathfrak{p}}^{(1)}(2) = \omega(\mathfrak{p}^{(1)}(2)) = \omega(2 \cdot 3) = 2 \neq 1 = \omega(3) = \alpha_{\mathfrak{p}}^{(0)}(P_2).$$
  The proof on lines 359–366 expands $\mathfrak{p}^{(n)}(P_x) = \prod_{i=1}^{P_x} \mathfrak{p}^{(n-1)}(P_i)$, which implicitly requires $n \ge 1$.
- **Lean counterexamples**:
  - `genPrimorialDistinctFactors_one_two_ne_zero` in [Primorial.lean](Papers/arxiv_2012_00882/Primorial.lean)
  - `genPrimorialDistinctFactors_one_two_eq_two`, `genPrimorialDistinctFactors_zero_nth_prime_one_eq_one`, and `not_forall_genPrimorialDistinctFactors_succ` in [Errata.lean](Papers/arxiv_2012_00882/Errata.lean)
- **Formalized statement**: `genPrimorialDistinctFactors_succ` in [Primorial.lean](Papers/arxiv_2012_00882/Primorial.lean), which adds `hn : 1 ≤ n` and `hx : 1 ≤ x` (and Theorem 6.7 is generalized correspondingly from $n \ge 2$ to `1 ≤ n` in `genPrimorialTotalFactors_eq_sum`).

#### 1.2 Section 8, Corollary 8.1.1 — omitted `${}^{sf}$` and fixed argument $x$ (`AIOS.tex`, lines 682–686)

- **Compiled statement**:
  $${}^{sf}\nu_p^{(n)}(x) = \sum_{i=1}^x \left[ P_{n-j}(x+1-i)\,\nu_p^{(j-1)}(x) \right]; \qquad \{n,j\} \in \mathbb{Z}^+,\; n \ge j.$$
- **Note**: The summand writes $\nu_p^{(j-1)}(x)$ in place of ${}^{sf}\nu_p^{(j-1)}(i)$: the `${}^{sf}$` prefix introduced on line 638 is omitted, and the valuation is evaluated at the fixed outer parameter $x$ instead of the summation index $i$. Even reading $\nu_p^{(j-1)}$ as ${}^{sf}\nu_p^{(j-1)}$, the equality fails on valid prime and positive-integer inputs:
  - At $p = 2$, $n = 1$, $j = 1$, $x = 2$: the left-hand side is ${}^{sf}\nu_2^{(1)}(2) = \nu_2(1! \cdot 2!) = 1$, whereas the printed right-hand side is $\sum_{i=1}^2 P_0(3-i) \, {}^{sf}\nu_2^{(0)}(2) = 1 + 1 = 2$.
  - At $p = 2$, $n = 2$, $j = 2$, $x = 3$ (a case with $j > 1$): the left-hand side is ${}^{sf}\nu_2^{(2)}(3) = \nu_2(1 \cdot 2 \cdot 12) = 3$, whereas the printed right-hand side is $\sum_{i=1}^3 P_0(4-i) \, {}^{sf}\nu_2^{(1)}(3) = 3 \cdot 2 = 6$.
- **Lean counterexamples**: `corollary811_counterexample_one_one_two`, `corollary811_counterexample_two_two_three`, and `not_corollary811_literal` in [Errata.lean](Papers/arxiv_2012_00882/Errata.lean).
- **Formalized statement**: `genSuperFactorialVal_eq_sum_polytopicNumber_mul_genSuperFactorialVal` in [SuperfactorialFactors.lean](Papers/arxiv_2012_00882/SuperfactorialFactors.lean), replacing $\nu_p^{(j-1)}(x)$ with `genSuperFactorialVal p (j - 1) i`.

---

### 2. Proof and Display Notes

The theorem statements below hold as intended under standard positivity/indexing conventions, but the compiled proofs or explanatory displays contain minor slips:

1. **Section 6, Theorem 6.6 proof product split (`AIOS.tex`, line 396)**:
   The base case $n = 2$ writes
   $$\prod_{k=1}^{P_x} P_k = \left(\prod_{k=1}^{P_{x-1}} P_k\right)\left(\prod_{k=P_{x-1}}^{P_x} P_k\right),$$
   starting the second product at $k = P_{x-1}$ instead of $k = P_{x-1} + 1$, which duplicates the factor $P_{P_{x-1}}$ (for example, at $x = 2$, $30 \neq 90$). The surrounding deduction with $\omega(\cdot)$ is unaffected because duplicate prime factors do not change $\omega$. Formalized at $x = 2$ in `nthPrimorial_prod_split_ne_at_two` alongside the corrected split `nthPrimorial_eq_mul_prod_Icc` in [Errata.lean](Papers/arxiv_2012_00882/Errata.lean).
2. **Section 7, Lemma 7.2 proof (`AIOS.tex`, lines 504 and 509)**:
   - On line 509, when $a$ and $n$ are not coprime with $d = \gcd(a, n)$ and $a = md$, the proof writes "Because $m \nmid n$, $m$ must divide $k$." The claim $m \nmid n$ fails whenever $\gcd(a / \gcd(a,n), n) > 1$ — for example, at $a = 4$, $n = 6$ ($d = 2$, $m = 2 \mid 6$). The actual property implying $m \mid k$ is $\gcd(m, n/d) = 1$. Formalized in `lemma72_proof_not_dvd_counterexample` and `coprime_div_gcd_of_pos` in [Errata.lean](Papers/arxiv_2012_00882/Errata.lean).
   - On line 504, in the coprime case, the proof states $k/a \in \mathbb{Z}^+$, whereas $k = 0$ (hence $k/a = 0 \notin \mathbb{Z}^+$) whenever $ax < n$. The theorem statement of Lemma 7.2 itself (`mod_div_gcd_eq_of_mul_mod_eq` in [ModularSuperfactorial.lean](Papers/arxiv_2012_00882/ModularSuperfactorial.lean)) holds for all `a > 0`.
3. **Section 8, base-$p$ digit-sum display (`AIOS.tex`, line 691)**:
   The display after Theorem 8.1 writes
   $$s_p(x) = \sum_{n=0}^{\lfloor \log_p(x) \rfloor} \frac{1}{b^n}\left(x \bmod b^{n+1} - x \bmod b^n\right),$$
   using $b$ instead of $p$ on the right-hand side (and requiring $x \ge 1$ for $\lfloor \log_p(x) \rfloor$). Formalized at $p = 2, x = 2, b = 3$ in `digit_sum_display_base_mismatch` in [Errata.lean](Papers/arxiv_2012_00882/Errata.lean), with the corrected formula in `sum_digits_rat_eq_sum_Icc` in [SuperfactorialFactors.lean](Papers/arxiv_2012_00882/SuperfactorialFactors.lean).

## Source & Attribution

- **Title**: *The Generalized Superfactorial, Hyperfactorial and Primorial Functions*
- **Author(s)**: Vignesh Raman
- **Copyright**: Copyright © 2020 Vignesh Raman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.00882 (`arXiv:2012.00882`, formalized version `arXiv:2012.00882v1`); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes Vignesh Raman's *The Generalized Superfactorial, Hyperfactorial and Primorial Functions* (`AIOS.tex`, `arXiv:2012.00882v1`, compiled lines `1–728`) inside `namespace Papers.arxiv_2012_00882`, verified in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

- **Covered**: All formalizable mathematical definitions, theorems, lemmas, corollaries, explicit formulas, and numerical pattern evaluations across Sections 2–8, together with compiled-source discrepancy counterexamples and amended statements in `## Formalization Notes` and [Errata.lean](Papers/arxiv_2012_00882/Errata.lean).
- **Out of formalization scope**:
  - Figure 1 (`PolyNum.png` cited in Section 2.3) is not included as an asset in the arXiv source archive.
  - Informal supplementary prose remarks in Section 2 (approximate growth asymptotics and Hermite-discriminant background notes without formal theorem statements) are not formalized.
- **Discrepancy repairs**: Lemma 6.5 adds its missing `1 ≤ n` (and `1 ≤ x`) bounds in `genPrimorialDistinctFactors_succ`, and Corollary 8.1.1 repairs its right-hand valuation term to `genSuperFactorialVal p (j - 1) i` in `genSuperFactorialVal_eq_sum_polytopicNumber_mul_genSuperFactorialVal` (see `## Formalization Notes`).

---

## Module & Section Mapping

Umbrella module: [Papers/arxiv-2012.00882.lean](Papers/arxiv_2012_00882/) (`Papers.arxiv_2012_00882`).

| Paper Section | Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections 2–5 | Superfactorial & hyperfactorial identities (Defs. 2.1–2.2), figurate numbers $P_r(n)$ (Eqs. 2.3–2.4), GSF (Def. 3.1, Thm. 3.2), GHF (Def. 4.1, Thm. 4.2), visual patterns $M(x), N(x)$ | [Defs.lean](Papers/arxiv_2012_00882/Defs.lean) | `polytopicNumber`, `polytopicNumber_succ_eq_sum`, `superFactorial_eq_prod_Icc_pow`, `hyperfactorial_eq_prod_Icc_descFactorial`, `genSuperFactorial`, `genSuperFactorial_eq_prod_pow_polytopicNumber`, `genHyperfactorial`, `genHyperfactorial_eq_prod_pow_mul_polytopicNumber`, `outerFactorialPattern`, `innerFactorialPattern` |
| Section 6 | Primorial $\mathfrak{p}(x)$ (Def. 6.1, Eq. 6.1), generalized primorial $\mathfrak{p}^{(n)}(x)$ (Def. 6.2), $\alpha_{\mathfrak{p}}^{(n)}$ & $\beta_{\mathfrak{p}}^{(n)}$ (Defs. 6.3–6.4), Lemma 6.5 (repaired), Thms. 6.6–6.7, Lemma 6.8 | [Primorial.lean](Papers/arxiv_2012_00882/Primorial.lean) | `nthPrimorial`, `cardDistinctFactors_nthPrimorial`, `cardFactors_nthPrimorial`, `genPrimorial`, `genPrimorialDistinctFactors`, `genPrimorialTotalFactors`, `genPrimorialDistinctFactors_succ`, `genPrimorialDistinctFactors_eq_iterate_nth_prime`, `genPrimorialTotalFactors_eq_sum`, `cardFactors_prod_Icc` |
| Section 7 | Lemmas 7.1–7.3, least prime $> x$, Theorems 7.4–7.5 on `sf^{(n)}(x) mod P_{n+2}(x)` | [ModularSuperfactorial.lean](Papers/arxiv_2012_00882/ModularSuperfactorial.lean) | `mod_mul_eq_mod_add_mul_div_mod`, `mod_div_gcd_eq_of_mul_mod_eq`, `factorial_sub_two_mod_prime`, `lt_nth_prime_primeCounting`, `genSuperFactorial_zero_mod_polytopicNumber_two`, `genSuperFactorial_zero_mod_polytopicNumber_two_ratFloor`, `genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff`, `genSuperFactorial_mod_polytopicNumber_add_two_eq_zero_iff_ratFloor` |
| Section 8 | Legendre formula (Eq. 8.1), ${}^{sf}\nu_p^{(n)}(x)$, Thm. 8.1, Cor. 8.1.1 (repaired), Miheţ digit-sum formula, nested digit sums, Cor. 8.1.2 | [SuperfactorialFactors.lean](Papers/arxiv_2012_00882/SuperfactorialFactors.lean) | `genSuperFactorialVal`, `genSuperFactorialVal_zero_eq_tsum`, `genSuperFactorialVal_eq_sum_polytopicNumber_mul_tsum`, `genSuperFactorialVal_eq_sum_polytopicNumber_mul_genSuperFactorialVal`, `sum_digits_rat_eq_sum_Icc`, `sub_one_mul_genSuperFactorialVal_zero`, `nestedDigitSum`, `nestedDigitSum_eq_sum_monotone`, `genSuperFactorialVal_rat_eq` |
| Formalization notes | Counterexamples and amended statements for Lemma 6.5, Thm. 6.6 proof, Lemma 7.2 proof, Cor. 8.1.1, and Eq. $s_p(x)$ | [Errata.lean](Papers/arxiv_2012_00882/Errata.lean) | `not_forall_genPrimorialDistinctFactors_succ`, `nthPrimorial_prod_split_ne_at_two`, `lemma72_proof_not_dvd_counterexample`, `corollary811_counterexample_one_one_two`, `not_corollary811_literal`, `digit_sum_display_base_mismatch` |

---

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2012_00882'
lake exe axioms --module 'Papers.arxiv_2012_00882'
```
