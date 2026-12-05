# Two-Dimensional Weyl Sums Failing Square-Root Cancellation Along Lines

A complete, unconditional Lean 4 formalization of Julia Brandes and Igor E. Shparlinski's paper *Two-dimensional Weyl sums failing square-root cancellation along lines* ([`arXiv:2012.08877v1`](https://arxiv.org/abs/2012.08877v1); *Arkiv för Matematik* 61 (2023), no. 2, Art. 1).

## Source & Attribution

- **Title**: Two-dimensional Weyl sums failing square-root cancellation along lines
- **Authors / Creators**: Julia Brandes and Igor E. Shparlinski
- **Copyright**: Copyright © 2020, 2023 Julia Brandes and Igor E. Shparlinski (retained under the Creative Commons license below; no explicit copyright macro appears in `main.tex`).
- **Source**: [https://arxiv.org/abs/2012.08877v1](https://arxiv.org/abs/2012.08877v1) (`arXiv:2012.08877v1`, submitted 2020-12-16); *Arkiv för Matematik* 61 (2023), no. 2, Art. 1, DOI: [https://doi.org/10.4310/arkiv.2023.v61.n2.a1](https://doi.org/10.4310/arkiv.2023.v61.n2.a1)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided "as is" and without warranties of any kind (see Section 5 of the CC BY 4.0 legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2012.08877.lean`, `Papers/arxiv_2012_08877/*.lean`, and `Papers/arxiv-2012.08877/README.md`) is an AI-generated mathematical translation and formalization adapted from the source preprint.
- **Non-Endorsement Notice**: Neither the original authors nor any copyright holder or publisher endorses, sponsors, or is affiliated with this formalization.

## Scope

- **Source text**: `main.tex` (`arXiv:2012.08877v1`, 2020-12-16).
- **Completeness**: All definitions, auxiliary bounds, Lemmas 1–3, and Theorem 1 from the compiled LaTeX source are formalized faithfully with zero `sorry`s under standard Lean axioms.

## Formalization Notes

The notes below record discrepancies between the compiled text of `main.tex` (`arXiv:2012.08877v1`, *Arkiv för Matematik* 61 (2023), no. 2, Art. 1) and the formal Lean 4 statements and proofs. Each entry cites the exact compiled source location, describes the discrepancy, points to a compiling counterexample satisfying all standing assumptions of the paper, and identifies the sharp amended statement.

### 1. Eq. (2.3) (Univariate Weil Bound, Section 2.1, lines 481–484)

- **Compiled source statement**: In Section 2.1, Eq. (2.3) states that *"when $p$ is prime and $c \nmid p$ one has $S(p; a, c) \le (k - 1) p^{1/2}$"*.
- **Discrepancies**:
  1. **Inverted divisibility condition**: `$c \nmid p$` reverses the intended `$p \nmid c$`, which permits $c$ to be a nontrivial multiple of $p$ (and literally excludes $c = 1$).
  2. **Omitted polynomial non-degeneracy hypotheses**: When $p \mid \mathrm{lc}(\varphi)$ or $(p, \deg \varphi) = (2, 2)$ (e.g. $\varphi(X) = X^2 + X$ modulo $2$, where $x^2 + x \equiv 0 \pmod 2$), the polynomial $ax + c\varphi(x)$ can vanish identically modulo $p$, making $|S(p; a, c)| = p > (k - 1)\sqrt{p}$.
  3. **Omitted absolute-value bars**: $S(p; a, c)$ is in general complex-valued rather than real, so ordering requires $|S(p; a, c)|$.
- **Compiling Lean counterexamples** ([`RationalApprox.lean`](Papers/arxiv_2012_08877/RationalApprox.lean)):
  - `Papers.«arxiv_2012_08877».erratum_S_bd_inverted_dvd`: $\varphi = X^2$, $p = 3$, $a = 0$, $c = 6$ ($6 \nmid 3$, $\|S(3; 0, 6)\| = 3 > \sqrt{3}$).
  - `Papers.«arxiv_2012_08877».erratum_S_bd_p_dvd_leadingCoeff`: $\varphi = 5 X^2$, $p = 5$, $a = 0$, $c = 1$ ($\|S(5; 0, 1)\| = 5 > \sqrt{5}$).
  - `Papers.«arxiv_2012_08877».erratum_S_bd_p_two_deg_two`: $\varphi = X^2 + X$, $p = 2$, $a = 0$, $c = 1$ ($\|S(2; 0, 1)\| = 2 > \sqrt{2}$).
  - `Papers.«arxiv_2012_08877».erratum_S_bd_nonreal`: $\varphi = X^2$, $p = 3$, $a = 0$, $c = 1$ ($\mathrm{Im}(S(3; 0, 1)) \ne 0$).
- **Sharp repaired formalization**: `Papers.«arxiv_2012_08877».norm_completeLinearPolySum_le_of_not_dvd` (curve bound for $p \nmid \deg\varphi$) and the sharp bound `Papers.«arxiv_2012_08877».norm_completeLinearPolySum_le_of_prime` proving $\|S(p; a, c)\| \le (\deg\varphi - 1)\sqrt{p}$ whenever $p$ is prime, $2 \le \deg\varphi$, $p \nmid \mathrm{lc}(\varphi)$, $p \nmid c$, and $(p, \deg\varphi) \ne (2, 2)$.

### 2. Proof of Lemma 1 (Section 2.1, lines 497–505)

- **Compiled source steps**: Lines 497 and 499 write $f(\beta - b/p, 0)$ in the residue-class expansion and apply Vaughan's Lemma 4.2 to $b \in \{1, \dots, p\}$:
  $$g(\alpha, \gamma) = \frac{1}{p} \sum_{b=1}^p S(p; a + b, c) f(\beta - b/p, 0), \qquad f(\beta - b/p, 0) = I(\beta - b/p) + O(1).$$
- **Discrepancies**:
  1. The linear exponential sum appearing in the residue-class expansion is $g(\beta - b/p, 0) = \sum_{1 \le x \le P} e((\beta - b/p)x)$ rather than $f(\beta - b/p, 0) = \sum_{1 \le x \le P} e((\beta - b/p)(\varphi(x) + x))$.
  2. Even with $g(\beta - b/p, 0)$, Vaughan's Lemma 4.2 requires $|\eta| \le 1/2$, whereas summing $1 \le b \le p$ includes $b = p$ (where $\beta = 0$ gives $\eta = -1$, $g(-1, 0) = \lfloor P \rfloor$, $|I(-1)| \le 1$, so $|g(-1, 0) - I(-1)| \ge \lfloor P \rfloor - 1$ grows linearly in $P$) as well as $p/2 < b < p$.
- **Compiling Lean counterexamples** ([`RationalApprox.lean`](Papers/arxiv_2012_08877/RationalApprox.lean)):
  - `Papers.«arxiv_2012_08877».erratum_L1_proof_f_ne_g`: $\varphi = X^2$, $P = 2$, $\alpha = 1/3$ ($f(1/3, 0) \ne g(1/3, 0)$).
  - `Papers.«arxiv_2012_08877».erratum_L1_proof_vaughan_at_b_eq_p`: for all $P \ge 1$, $\lfloor P \rfloor - 1 \le \|g(-1, 0) - I(-1)\|$.
- **Status of Lemma 1**: The statement of Lemma 1 itself holds unconditionally (`Papers.«arxiv_2012_08877».exists_const_norm_linearPolyWeylSum_sub_le`), proved by summing $0 \le b \le p - 1$, applying Vaughan's Lemma 4.2 (`Papers.«arxiv_2012_08877».norm_linearSum_sub_linearOscIntegral_le`) solely at $b = 0$, bounding $1 \le b \le p - 1$ directly via geometric summation, and absorbing the finitely many primes $p \mid \mathrm{lc}(\varphi)$ or $(p, \deg\varphi) = (2, 2)$ into the implied $\varphi$-dependent constant $C$.

### 3. Lemma 2 Statement and Proof (Section 2.2, lines 520–569)

- **Compiled source statement (line 522)**: Concludes $S(p; a, a + c) \ge \tfrac{1}{3} p^{1/2}$ without absolute-value bars.
  - **Note**: $S(p; a, a + c)$ is in general non-real. For $\varphi(X) = X^2$ ($k = 2$), $p = 263 > (2 \cdot 2)^4$, and $c = 1$, every $a \in \mathbb{Z}$ with $263 \nmid (a + 1)$ satisfies $\mathrm{Im}(S(263; a, a + 1)) \ne 0$.
  - **Compiling Lean counterexample** ([`SecondMoment.lean`](Papers/arxiv_2012_08877/SecondMoment.lean)): `Papers.«arxiv_2012_08877».erratum_L2_nonreal`.
  - **Sharp repaired formalization**: `Papers.«arxiv_2012_08877».exists_norm_completeLinearPolySum_ge`, proving $\exists a \in \mathbb{Z},\; p \nmid (a + c) \land \|S(p; a, a + c)\| \ge \tfrac{1}{3}\sqrt{p}$.
- **Compiled source proof (lines 540–568)**:
  - **Discrepancies**:
    1. Eq. (2.5) (line 542), lines 550–552, and Eq. (2.6) (line 561) write $e(ch)$ instead of $e(ch/p)$ (and line 540 pairs the substitution $n = m - h$ with $\Delta(m, h) = (\varphi(m + h) - \varphi(m) + h)/h$, which corresponds to $n = m + h$). With literal $e(ch) = 1$ at $\varphi = X^2$, $p = 263$, $c = 1$, the right-hand side of Eq. (2.5) evaluates to $263^2 + 263 \cdot 262$ whereas the left-hand side is $262 \cdot 263$, and the left-hand side of Eq. (2.6) evaluates to $263 > 1$.
    2. Lines 552 and 561–568 drop $-\sum_{\Delta(m,0)\equiv 0} 1$ with $\le$ and bound the signed sum from above ($< \tfrac{2}{3}p$); deriving the lower bound Eq. (2.4) from Eq. (2.5) requires bounding its absolute value from above ($|\sum_{h \ne 0} e(ch/p)| \le |\sum_{\text{all}} e(ch/p)| + (k - 1) < \tfrac{2}{3}p$). In addition, Eq. (2.6) records the irreducible-curve bound $((k-1)^2 + 2(k-1) - 3)\sqrt{p} + (k-1)^2$ rather than a general reducible-curve bound such as $2(k-1)^2 \sqrt{p}$ (both are $< \tfrac{2}{3}p$ for $p > (2k)^4$).
  - **Compiling Lean counterexamples** ([`SecondMoment.lean`](Papers/arxiv_2012_08877/SecondMoment.lean)): `Papers.«arxiv_2012_08877».erratum_L2_proof_pre_Bom_e_ch` and `Papers.«arxiv_2012_08877».erratum_L2_proof_Bom_bd_e_ch`.
  - **Amended derivation**: `Papers.«arxiv_2012_08877».sum_norm_sq_completeLinearPolySum_eq` and `Papers.«arxiv_2012_08877».sum_norm_sq_completeLinearPolySum_ge`.

## Mathematical Summary

For an integer polynomial $\varphi \in \mathbb{Z}[X]$ of degree $k \ge 2$, the two-dimensional Weyl sum
$$
f(\alpha_1, \alpha_2) = \sum_{1 \le x \le P} e(\alpha_1(\varphi(x) + x) + \alpha_2 \varphi(x))
$$
is viewed as a function on `UnitAddCircle × UnitAddCircle` ($\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$). Reparametrizing $f(\alpha_1, \alpha_2) = g(\alpha_1, \alpha_1 + \alpha_2)$ reduces the analysis to three components:

1. **Major-arc approximation (Lemma 1)**: Writing $\gamma = c/p$ ($p$ prime, $p \nmid c$) and $|\alpha - a/p| \le (2p)^{-1}$, residue-class sorting and Vaughan's Lemma 4.2 approximate $g(\alpha, c/p)$ by $p^{-1} S(p; a, c)\, I(\alpha - a/p)$ up to $O_\varphi(\sqrt{p}\log p)$, using the Artin–Schreier Weil bound for univariate polynomials over $\mathbb{F}_p$ away from finitely many primes dividing $\mathrm{lc}(\varphi)$ (and $p = 2, k = 2$).
2. **Complete exponential sum lower bound (Lemma 2)**: For $p > (2k)^4$ with $p \nmid \mathrm{lc}(\varphi)$ and $p \nmid c$, Bombieri's linear-phase exponential sum bound along the difference-quotient plane curve $\Delta(m, h) = (\varphi(m+h) - \varphi(m) + h)/h = 0$ over $\mathbb{F}_p$ gives $\sum_{a=1}^{p-1} |S(p; a-c, a)|^2 \ge \frac{1}{3} p^2$, yielding some $a \in \mathbb{Z}$ with $p \nmid (a + c)$ and $|S(p; a, a + c)| \ge \frac{1}{3}\sqrt{p}$.
3. **Metric prime-denominator approximation & Theorem 1 (Lemma 3 & Theorem 1)**: By the prime-denominator Duffin–Schaeffer theorem, almost every $\alpha_2 \in \mathbb{T}$ admits infinitely many approximations $|\alpha_2 - a_2/p|_{\mathbb{T}} < p^{-2}$ with $\gcd(a_2, p) = 1$. Selecting $P = p^{2/(1 + \min(\tau, 1/2))}$, choosing $a_1$ via Lemma 2, and setting $\alpha_1 = a_1/p - (\alpha_2 - a_2/p)$ produces $|f(\alpha_1, \alpha_2)| \ge c P^{3/4 - \tau}$ for arbitrarily large $P$.

## Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella module | `Papers/arxiv-2012.08877.lean` | Re-exports all four paper modules |
| §1 Eq. (1.3), §2.1 Eq. (2.1), `S(q; a, c)`, `I(\beta)`, Eq. (2.2) | [`Defs.lean`](Papers/arxiv_2012_08877/Defs.lean) | `Papers.«arxiv_2012_08877».twoDimWeylSum`, `Papers.«arxiv_2012_08877».twoDimWeylSumTorus`, `Papers.«arxiv_2012_08877».linearPolyWeylSum`, `Papers.«arxiv_2012_08877».linearPolyWeylSumTorus`, `Papers.«arxiv_2012_08877».completeLinearPolySum`, `Papers.«arxiv_2012_08877».linearOscIntegral`, `Papers.«arxiv_2012_08877».bddAbove_range_norm_twoDimWeylSumTorus` |
| §2.1 Eq. (2.3), Vaughan Lemma 4.2, Lemma 1, Formalization notes 1–2 | [`RationalApprox.lean`](Papers/arxiv_2012_08877/RationalApprox.lean) | `Papers.«arxiv_2012_08877».norm_sum_stdAddChar_poly_eval_le`, `Papers.«arxiv_2012_08877».norm_completeLinearPolySum_le_of_prime`, `Papers.«arxiv_2012_08877».norm_linearSum_sub_linearOscIntegral_le`, `Papers.«arxiv_2012_08877».exists_const_norm_linearPolyWeylSum_sub_le` |
| §2.2 Eq. (2.5), Eq. (2.4), Lemma 2, Note 3 | [`SecondMoment.lean`](Papers/arxiv_2012_08877/SecondMoment.lean) | `Papers.«arxiv_2012_08877».diffQuotPoly`, `Papers.«arxiv_2012_08877».sum_norm_sq_completeLinearPolySum_eq`, `Papers.«arxiv_2012_08877».sum_norm_sq_completeLinearPolySum_ge`, `Papers.«arxiv_2012_08877».exists_norm_completeLinearPolySum_ge` |
| §3 Lemma 3, §1/§3 Theorem 1 | [`MainTheorem.lean`](Papers/arxiv_2012_08877/MainTheorem.lean) | `Papers.«arxiv_2012_08877».primeApproxTorusSet`, `Papers.«arxiv_2012_08877».exists_fullMeasure_prime_approx_torus`, `Papers.«arxiv_2012_08877».exists_fullMeasure_twoDimWeylSumTorus_large` |
| Formalization notes & witnesses | [`## Formalization Notes`](#formalization-notes) | Formalized statement/proof discrepancies & amended results |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.«arxiv-2012.08877»'
```
