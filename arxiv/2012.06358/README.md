# Degrees in Random Uniform Minimal Factorizations (`arXiv:2012.06358`)

Lean 4 formalization, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of
Etienne Bellin's paper *"Degrees in random uniform minimal factorizations"* (`arXiv:2012.06358`).

## Formalization Notes

Source inspected: `main.tex` from Etienne Bellin, *"Degrees in random
uniform minimal factorizations"*, `arXiv:2012.06358` (https://arxiv.org/abs/2012.06358; DOI:
https://doi.org/10.1016/j.disc.2021.112715; staged source identified as `arXiv:2012.06358` in
`NOTICE` without an explicit `vN` revision suffix).

The paper's combinatorial bijections, tree-cutting decompositions, generating-function architecture,
and asymptotic limit are mathematically sound. Formalizing the generating-function recurrences and
coefficient extractions in Lean 4 surfaced two statement-level discrepancies in the compiled
preprint (`main.tex`), both of which admit direct repairs and compiling counterexamples on the
paper's genuine combinatorial carriers.

---

### 1. Exponential Prefactor $e^{-W(-t)}$ vs. $e^t$ in Proposition 14 (Equation (6))

- **Source location**: `main.tex` (`arXiv:2012.06358`),
  Section 4.2, Proposition 14 (, lines 521–530; Equation (6),
  , lines 525–528) and its proof (lines 537–545, together with
  intermediate boundary terms in lines 560–567).
- **Note**: Proposition 14 states the formal power series identity
  $$e^t (y - x) \sum_{n \ge 1} \frac{G_{n+1}(x, y, z)}{n!} t^n
    = \frac{xyz(x - 1)}{x + z - 1} e^{-y W(-t)}
      - \frac{xyz(y - 1)}{y + z - 1} e^{-x W(-t)}
      + \frac{xyz^2(y - x)}{(x + z - 1)(y + z - 1)} e^{-(x + y + z - 1) W(-t)}.$$
  In the proof's max-label tree-cutting sum over $(A, B) \in \mathcal{P}_{n+1}$ with $|A| = a > 1$
  and $(t_1, t_2) \in \mathfrak{C}_A \times \mathfrak{C}_B$ (lines 537–541), the first two summands
  $(|A| - 2) x^{\deg_1(t_1)} y^{\deg'_2(t_1)} z^{|L_1(t_1)|}$ and
  $x^{\deg_1(t_1) + 1} y^{\deg'_2(t_1)} z^{|L_1(t_1)|}$ do not depend on $t_2 \in \mathfrak{C}_B$.
  Summing over all $t_2 \in \mathfrak{C}_B$ (`|B| = n + 1 - a`) multiplies those two terms by the
  Cayley-tree count $|\mathfrak{C}_{n+1-a}| = (n + 1 - a)^{n - 1 - a}$, which is omitted in line
  544. Retaining $(n + 1 - a)^{n - 1 - a}$ replaces the exponential series
  $\sum_{m \ge 0} \frac{t^m}{m!} = e^t$ on the left-hand side of Equation (6) by
  $\sum_{m \ge 0} \frac{(m + 1)^{m - 1}}{m!} t^m = e^{-W(-t)}$ (Equation (5),  at
  $r = 1$). (In addition, the intermediate Abel-sum displays in lines 560–561 and 566–567 transpose
  $x$ and $y$ in their subtracted boundary terms, whereas $u_{n-1}(x, y, z)$ in lines 575–577 uses
  the untransposed boundary terms; see `sum_choose_evalGenF_y_one_mul_evalGenFUnivar`.)
- **Compiling Lean counterexamples** ([`SecondGenFunc.lean`](Papers/arxiv_2012_06358/SecondGenFunc.lean)):
  - `Papers.arxiv_2012_06358.unrepaired_prop14_false_at_two_three_one` and
    `Papers.arxiv_2012_06358.exists_unrepaired_prop14_counterexample`: at the non-degenerate point
    $(x, y, z) = (2, 3, 1) \in \mathbb{Q}^3$ (satisfying $x + z - 1 = 2 \neq 0$,
    $y + z - 1 = 3 \neq 0$, and $y - x = 1 \neq 0$), direct evaluation of $G_n$ on
    $\mathfrak{M}_n$ gives $G_2(2, 3, 1) = 6$, $G_3(2, 3, 1) = 36$, and $G_4(2, 3, 1) = 282$, so the
    $[t^3]$-coefficient of the $e^t$-prefactored left-hand side is $68$
    (`coeff_three_unrepaired_lhs_at_two_three_one`), whereas the $[t^3]$-coefficient of the
    right-hand side is $74$ (`coeff_three_prop14_rhs_at_two_three_one`).
  - `Papers.arxiv_2012_06358.unrepaired_prop14_ratFunc_false`: refutation of the $e^t$-prefactored
    series identity directly in `TrivarRatFunc⟦X⟧ = ℚ(x, y, z)⟦X⟧`.
- **Amended statements proved in Lean** ([`SecondGenFunc.lean`](Papers/arxiv_2012_06358/SecondGenFunc.lean)):
  - `Papers.arxiv_2012_06358.evalGenG_succ_eq`: max-label tree-cutting recurrence retaining
    `cayleyTreeCount (n + 1 - a)`.
  - `Papers.arxiv_2012_06358.expNegMulLambertWNeg_one_mul_genGEgf_ratFunc`: unconditional formal
    power series identity in `TrivarRatFunc⟦X⟧` with `expNegMulLambertWNeg 1` ($e^{-W(-t)}$) on the
    left-hand side.
  - `Papers.arxiv_2012_06358.expNegMulLambertWNeg_one_mul_genGEgf` and
    `Papers.arxiv_2012_06358.mul_expNegMulLambertWNeg_one_mul_genGEgf`: characteristic-zero field
    and cleared-denominator $\mathbb{Q}$-algebra specializations.
  - `Papers.arxiv_2012_06358.sub_mul_genGEgf` and
    `Papers.arxiv_2012_06358.sub_mul_evalGenG_eq`: $e^{-W(-t)}$-free exponential generating series
    and closed-form polynomial/rational identity for $(y - x) G_n(x, y, z)$ ($n \ge 2$).

---

### 2. Index Shift ($n + 1$ vs. $n$) and Boundary Case ($n = i + j$) in Theorem 1 (Equation (1))

- **Source location**: `main.tex` (`arXiv:2012.06358`),
  Section 1, Theorem 1 (, lines 78–85; Equation (1), ,
  lines 80–83) and Section 4.3 (, lines 619–652).
- **Note**: Theorem 1 states that for $i, j \ge 1$ and $n \ge i + j$,
  $$\mathbb{P}\!\left(\mathbb{T}_1^{(n)} = i, \mathbb{T}_2^{(n)} = j\right)
    = \frac{n!\, (n - 1)^{n - i - j - 1}}{(n - i - j)!\, (n + 1)^{n - 1}}
      \left[\frac{(i + j - 2)(n - 1)}{(i + j - 1)!\, (n - i - j + 1)}
        + \frac{i + j - 1}{i!\, j!} - \frac{i + j - 1}{(i + j)!}\right].$$
  In Section 4.3 (lines 620–622 and 629), extracting $[x^i y^j]$ from the exponential generating
  series of $G_{n+1}(x, y, 1)$ gives $\sum_{n \ge 1} p_{i,j}^{n+1} \frac{(n + 1)^{n - 1}}{n!} t^n$,
  where $(n + 1)^{n - 1} = |\mathfrak{M}_{n+1}|$. Extracting $[t^n]$ for $n \ge i + j$ and dividing
  by $\frac{(n + 1)^{n - 1}}{n!}$ (line 651) therefore yields the right-hand side of Equation (1)
  for $p_{i,j}^{n+1} = \mathbb{P}(\mathbb{T}_1^{(n+1)} = i, \mathbb{T}_2^{(n+1)} = j)$ on
  $\mathfrak{M}_{n+1}$ rather than for $p_{i,j}^n$ on $\mathfrak{M}_n$. Re-indexing $n + 1 \mapsto n$
  gives Equation (1) evaluated at $n - 1$ for every $n > i + j$, whereas at the boundary $n = i + j$
  (corresponding to $[t^{i+j-1}]$, where $n - i - j = 0$) there is a unique minimal factorization in
  $\mathfrak{M}_n$ with $(\mathbb{T}_1, \mathbb{T}_2) = (i, j)$ and hence
  $\mathbb{P}(\mathbb{T}_1^{(n)} = i, \mathbb{T}_2^{(n)} = j) = 1 / n^{n - 2}$. (In Section 4.3, the
  intermediate displays in lines 625 and 629 also write $+\frac{(-W(-t))^{i+j}}{(i+j)!}$ in place of
  $-\frac{(-W(-t))^{i+j}}{(i+j)!}$, and lines 629 and 633 carry $e^{-t}$ in place of $e^{W(-t)}$
  from Proposition 14 before line 649 evaluates
  $[t^n] e^{W(-t)} (-W(-t))^\ell = (n - 1)^{n - \ell - 1} \frac{\ell - 1}{(n - \ell)!}$ and restores
  the minus sign in Equation (1); see `expNegMulLambertWNeg_one_mul_jointDegreeEgf` and
  `coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow`.)
- **Compiling Lean counterexamples** ([`MainTheorem.lean`](Papers/arxiv_2012_06358/MainTheorem.lean)):
  - `Papers.arxiv_2012_06358.unrepaired_main_formula_false_three_one_one`: in the interior regime
    $(n, i, j) = (3, 1, 1)$ (where $i, j \ge 1$, $n > i + j$, and all exponents in Equation (1) are
    nonnegative), $\mathfrak{M}_3$ has $3^{3 - 2} = 3$ minimal factorizations of $(1\ 2\ 3)$ and
    exactly one satisfies $(\mathbb{T}_1, \mathbb{T}_2) = (1, 1)$, so $p_{1,1}^3 = 1 / 3$
    (`jointDegreeProb_three_one_one`), whereas the unshifted right-hand side of Equation (1)
    evaluates to $3 / 16 = p_{1,1}^4$ (`paperUnshiftedFormula_three_one_one`,
    `paperUnshiftedFormula_eq_jointDegreeProb_succ`).
  - `Papers.arxiv_2012_06358.unrepaired_main_formula_false_two_one_one`: at the boundary
    $(n, i, j) = (2, 1, 1)$ ($n = i + j$), $\mathfrak{M}_2$ consists of the single transposition
    $(1\ 2)$ with $(\mathbb{T}_1, \mathbb{T}_2) = (1, 1)$, so $p_{1,1}^2 = 1$
    (`jointDegreeProb_two_one_one`), whereas the unshifted right-hand side of Equation (1) evaluates
    to $1 / 3 = p_{1,1}^3$ (`paperUnshiftedFormula_two_one_one`).
- **Amended statements proved in Lean** ([`MainTheorem.lean`](Papers/arxiv_2012_06358/MainTheorem.lean)):
  - `Papers.arxiv_2012_06358.prob_statT_succ_eq` and
    `Papers.arxiv_2012_06358.jointDegreeProb_succ_eq`: verbatim right-hand side of Equation (1)
    for $\mathbb{P}(\mathbb{T}_1^{(n+1)} = i, \mathbb{T}_2^{(n+1)} = j)$ on $\mathfrak{M}_{n+1}$ for
    all $i, j \ge 1$ and $n \ge i + j$.
  - `Papers.arxiv_2012_06358.prob_statT_eq_of_lt`: fixed-$n$ formula on $\mathfrak{M}_n$ (Equation
    (1) evaluated at $n - 1$) for all $i, j \ge 1$ and $n > i + j$.
  - `Papers.arxiv_2012_06358.jointDegreeCount_add_self` and
    `Papers.arxiv_2012_06358.prob_statT_eq_of_add_eq`: boundary count $= 1$ and probability
    $= 1 / n^{n - 2}$ at $n = i + j$.
  - `Papers.arxiv_2012_06358.prob_statT_eq` and
    `Papers.arxiv_2012_06358.prob_random_minimalFactorization_statT_eq`: unified fixed-$n$ joint
    distribution across all $i, j \ge 1$ and $n \ge i + j$, both on
    `ProbabilityTheory.uniformOn Set.univ` and for any random variable
    $X : \Omega \to \mathrm{MinimalFactorization}\ n$ with uniform pushforward law.

## Source & Attribution

- **Title**: *Degrees in random uniform minimal factorizations*
- **Author(s)**: Etienne Bellin
- **Copyright**: Copyright © 2022 Etienne Bellin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.06358 (`arXiv:2012.06358`; staged source recorded in `NOTICE` without an explicit `vN` revision suffix); DOI: https://doi.org/10.1016/j.disc.2021.112715; *Discrete Mathematics* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $\mathfrak{M}_n$ (`MinimalFactorization n`) be the finite set of minimal factorizations
$(\tau_1, \dots, \tau_{n-1})$ of the long cycle $(1\ 2\ \dots\ n)$ (`longCycle n`) on
$\{1, \dots, n\}$ (`vertexSet n`) into $n - 1$ transpositions satisfying
$\tau_{n-1} \circ \dots \circ \tau_1 = (1\ 2\ \dots\ n)$, equipped with the uniform probability
measure (`ProbabilityTheory.uniformOn Set.univ`). For each $k \in \{1, \dots, n\}$, let
$\mathbb{T}_k^{(n)}$ (`statT`) count the transpositions moving $k$ and let $\mathbb{M}_k^{(n)}$
(`statM`) count the steps along the trajectory of $k$ that move the current position.

All definitions, bijections, multivariate generating-function evaluations, finite-$n$ joint degree
distributions, concrete figure benchmarks, and asymptotic limits across Sections 1–4 of the paper
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external `megatheorem` axioms and zero unproven conjecture hypotheses,
inside `namespace Papers.arxiv_2012_06358`.

Two statement discrepancies identified during formalization of `main.tex`
(`arXiv:2012.06358`) are documented with compiling Lean counterexamples and proved repaired
statements in `## Formalization Notes`:

1. **Proposition 14 (Equation (6))**: retaining the Cayley-tree count
   $|\mathfrak{C}_{n+1-a}| = (n + 1 - a)^{n - 1 - a}$ when summing over $t_2 \in \mathfrak{C}_B$ in
   the proof of Proposition 14 replaces the prefactor $e^t$ on the left-hand side of Equation (6) by
   $e^{-W(-t)}$ (`expNegMulLambertWNeg_one_mul_genGEgf_ratFunc`,
   `unrepaired_prop14_false_at_two_three_one`).
2. **Theorem 1 (Equation (1))**: extracting $[t^n]$ from
   $\sum_{n \ge 1} p_{i,j}^{n+1} \frac{(n + 1)^{n - 1}}{n!} t^n$ in Section 4.3 yields the formula
   on the right-hand side of Equation (1) for $p_{i,j}^{n+1}$ on $\mathfrak{M}_{n+1}$ (`n \ge i + j`,
   `prob_statT_succ_eq`), which shifts to $n - 1$ on $\mathfrak{M}_n$ in the interior regime
   $n > i + j$ (`prob_statT_eq_of_lt`) and equals $1 / n^{n - 2}$ at the boundary $n = i + j$
   (`prob_statT_eq_of_add_eq`, `prob_statT_eq`, `unrepaired_main_formula_false_three_one_one`,
   `unrepaired_main_formula_false_two_one_one`).

## Headline Results

- **Dénes' Enumeration & Cayley-Tree Bijection** (`CayleyBijection.lean`):
  - `factorizationToCayleyEquiv`: explicit bijection $\mathfrak{M}_n \simeq \mathfrak{C}_n$ for
    $n \ge 2$ carrying $(\mathbb{T}_1, \mathbb{T}_2, \mathbb{M}_1)$ to
    $(\deg_1, \deg'_2, |L_1|)$ (`statT_one_eq_treeDeg`, `statT_two_eq_degPrimeTwo`,
    `statM_one_eq_card_greedyPath`).
  - `card_minimalFactorization`: $|\mathfrak{M}_n| = n^{n - 2}$ for $n \ge 2$.
- **First Generating Function $F_n(x, y, z)$ & Caraceni's Symmetry** (`FirstGenFunc.lean`):
  - `evalGenF_eq` & `mul_evalGenF_eq`: closed-form formula for
    $F_n(x, y, z) = \sum_{t \in \mathfrak{C}_n} x^{\deg_1(t)} y^{\deg_2(t)} z^{|L_1(t)|}$
    (Proposition 9, Equation (3)).
  - `identDistrib_cayleyTree_deg_greedyPath` & `map_uniform_cayleyTree_deg_greedyPath_eq`:
    $(\deg_1(T_n), |L_1(T_n)|, \deg_2(T_n))$ and $(\deg_1(T_n), \deg_2(T_n), |L_1(T_n)|)$ have the
    same law for a uniform Cayley tree $T_n \in \mathfrak{C}_n$ (Corollary 10).
- **Exchange Symmetry & Exponential Generating Series of $G_n(x, y, z)$** (`Symmetry.lean`,
  `SecondGenFunc.lean`):
  - `evalGenG_swap` & `genG_swap`: $G_n(x, y, z) = G_n(y, x, z)$ via the reversal-conjugation
    bijection `symmetryEquiv` (Proposition 13).
  - `expNegMulLambertWNeg_one_mul_genGEgf_ratFunc`, `expNegMulLambertWNeg_one_mul_genGEgf`, &
    `sub_mul_evalGenG_eq`: repaired formal power series identity for
    $e^{-W(-t)} (y - x) \sum_{n \ge 1} \frac{G_{n+1}(x, y, z)}{n!} t^n$ and explicit closed form for
    $(y - x) G_n(x, y, z)$ (Proposition 14).
- **Exact Finite-$n$ Joint Distribution & Asymptotic Law** (`MainTheorem.lean`):
  - `prob_statT_succ_eq`, `prob_statT_eq_of_lt`, `prob_statT_eq_of_add_eq`, `prob_statT_eq`, &
    `prob_random_minimalFactorization_statT_eq`: exact closed-form joint law of
    $(\mathbb{T}_1^{(n)}, \mathbb{T}_2^{(n)})$ under the uniform measure on $\mathfrak{M}_n$ for all
    $i, j \ge 1$ and $n \ge i + j$, plus vanishing `prob_statT_eq_zero_of_lt` for $2 \le n < i + j$.
  - `tendsto_prob_statT`: convergence of $\mathbb{P}(\mathbb{T}_1^{(n)} = i, \mathbb{T}_2^{(n)} = j)$
    as $n \to \infty$ to
    $e^{-2}\!\left(\frac{i + j - 2}{(i + j - 1)!} + \frac{i + j - 1}{i!\, j!} - \frac{i + j - 1}{(i + j)!}\right)$.

## Module Layout

| Module | Paper Sections | Mathematical Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2012_06358/Defs.lean) | Sections 1, 2.2, 3 | `vertexSet`, `longCycle`, `MinimalFactorization`, `statT`, `statM`, `CayleyTreeOn`, `CayleyTree`, `greedyPath`, `degPrimeTwo`, Figure 3 benchmark `exampleTree`, `genG` / `evalGenG`, `genF` / `evalGenF` |
| [`AbelLambert.lean`](Papers/arxiv_2012_06358/AbelLambert.lean) | Sections 3, 4.2 | Abel's binomial theorem (`abel_binomial_zpow`) and Variants 1–3, formal Lambert $W$ series (`lambertWSeries`, `expNegMulLambertWNeg`), forest coefficients, polynomials `bellinPolyP` ($P_n$) |
| [`TreeBijection.lean`](Papers/arxiv_2012_06358/TreeBijection.lean) | Section 2.1 | Vertex/edge-labeled trees $\mathcal{F}$ (`labeledTreeOfFactorization`), quotient $\mathfrak{C}'_n$ (`RootedEdgeLabeledTree`), erasure $\mathcal{E}$, reconstruction `Next` / `Find_k` (`findFull_eraseVertexLabels`), bijection `eraseVertexLabelsEquiv` |
| [`CayleyBijection.lean`](Papers/arxiv_2012_06358/CayleyBijection.lean) | Sections 2.1–2.2 | Bijection $\alpha : \mathfrak{C}_n \simeq \mathfrak{C}'_n$ (`cayleyToEdgeLabeledEquiv`), Figure 2 benchmark `alphaBenchmarkTree`, Dénes' formula `card_minimalFactorization`, statistic transfer (`evalGenG_eq_evalTreeGenG`) |
| [`TreeCutting.lean`](Papers/arxiv_2012_06358/TreeCutting.lean) | Sections 3, 4.2 | Two-block cut partitions `CutPartition`, bridge-gluing bijection `cutTreeEquiv`, order-isomorphism normalization, max-label and vertex-$2$ cut-tracking lemmas |
| [`FirstGenFunc.lean`](Papers/arxiv_2012_06358/FirstGenFunc.lean) | Section 3 | Closed forms for $F_n(x)$, $F_n(x, 1, z)$, and $F_n(x, y, z)$ (`evalGenFUnivar_eq`, `evalGenF_y_one`, `evalGenF_eq`) and Caraceni's distributional symmetry (`identDistrib_cayleyTree_deg_greedyPath`) |
| [`Symmetry.lean`](Papers/arxiv_2012_06358/Symmetry.lean) | Section 4.1 | Modular reflection $\gamma$ (`gammaPerm`), reversal-conjugation involution $\phi$ (`symmetryEquiv`), and symmetry $G_n(x, y, z) = G_n(y, x, z)$ (`evalGenG_swap`, `prob_statT_swap`) |
| [`SecondGenFunc.lean`](Papers/arxiv_2012_06358/SecondGenFunc.lean) | Section 4.2 | Max-label recurrence `evalGenG_succ_eq`, antisymmetrized convolution `convolution_evalGenG_eq`, repaired EGF `expNegMulLambertWNeg_one_mul_genGEgf_ratFunc`, closed-form `(y - x) G_n`, Proposition 14 counterexamples |
| [`MainTheorem.lean`](Papers/arxiv_2012_06358/MainTheorem.lean) | Sections 1, 4.3 | Bivariate extraction `expNegMulLambertWNeg_one_mul_jointDegreeEgf`, finite-$n$ joint laws (`prob_statT_succ_eq`, `prob_statT_eq_of_lt`, `prob_statT_eq_of_add_eq`, `prob_statT_eq`), asymptotic limit `tendsto_prob_statT`, Theorem 1 counterexamples and $n = 4, 5$ benchmarks |
