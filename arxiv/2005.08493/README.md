# Formalization of *$X^*$ with weak* uniform Kadec-Klee property has Property($K^*$)*

- **Title**: *$X^*$ with weak* uniform Kadec-Klee property has Property($K^*$)*
- **Author**: Tim Dalby
- **E-print**: `arXiv:2005.08493` (<https://arxiv.org/abs/2005.08493>, submitted 2020-05-18, updated 2020-06-08)
- **Namespace**: `Papers.arxiv_2005_08493`
- **Library target**: `Papers_arxiv_2005_08493`
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, and examples in Section 2 and
Section 3 of `main.tex` over `RCLike` scalar fields (`ℝ` and `ℂ`),
including:

1. **Definitions (`Defs.lean`)**: Sims's Property($K$) and Property($K^*$) (`HasPropertyK`,
   `HasPropertyKStar`), `EReal`-valued Opial modulus and weak-star Opial modulus (`opialModulus`,
   `weakStarOpialModulus`), the uniform Opial condition (`HasUniformOpialCondition`), the weak-star
   uniform Kadec–Klee property (`HasWeakStarUniformKadecKlee`, together with the literal source
   formula `HasWeakStarUniformKadecKleeLiteral`), Dalby and Sims's Property($D$) (`HasPropertyD`),
   and reflexivity transfer results.
2. **Main Theorem (`MainResult.lean`)**: uniform-margin characterization of `0 < opialModulus 𝕜 E 1`
   and `0 < weakStarOpialModulus 𝕜 E 1` (`zero_lt_opialModulus_one_iff`,
   `zero_lt_weakStarOpialModulus_one_iff`), derivation of Property($K$) and Property($K^*$) from
   positivity of Opial's modulus at `1` (`hasPropertyK_of_zero_lt_opialModulus_one`,
   `hasPropertyKStar_of_zero_lt_weakStarOpialModulus_one`), Proposition 3.1
   (`zero_lt_weakStarOpialModulus_one_of_hasWeakStarUniformKadecKlee`), and the main theorem that a
   dual space with the weak-star uniform Kadec–Klee property has Property($K^*$)
   (`hasPropertyKStar_of_hasWeakStarUniformKadecKlee`), instantiated on `ℓ²(ℕ; ℝ)`
   (`hasWeakStarUniformKadecKlee_lp_two_real`, `hasPropertyKStar_lp_two_real`).
3. **Property($D$) Equivalence (`PropertyD.lean`)**: Dalby and Sims's theorem that a normed space
   has Property($D$) if and only if it satisfies the uniform Opial condition
   (`hasPropertyD_iff_hasUniformOpialLiminf`, `hasPropertyD_iff_hasUniformOpialCondition`).
4. **Separating Example (`Example.lean`)**: the $\ell_2$-direct sum
   `DalbySpace` $= X = (\ell_2 \oplus \ell_3 \oplus \cdots \oplus \ell_{n+2} \oplus \cdots)_2$ and
   its explicit predual `DalbyPredual` $= Y = (\ell_2 \oplus \ell_{3/2} \oplus \ell_{4/3} \oplus \cdots)_2$
   (with `dalbyPredualDualEquiv : DalbySpace ≃ₗᵢ[ℝ] StrongDual ℝ DalbyPredual` and
   `dalbySpaceDualEquiv : DalbyPredual ≃ₗᵢ[ℝ] StrongDual ℝ DalbySpace`) are separable
   (`dalbySpace_separableSpace`, `dalbyPredual_separableSpace`) and reflexive
   (`dalbySpace_reflexive`, `dalbyPredual_reflexive`), satisfy Opial's condition
   (`dalbySpace_hasOpial`, `dalbyPredual_hasOpial`, `dalbySpace_strongDual_hasOpial`) and
   Property($K$) (`dalbySpace_hasPropertyK`, `dalbyPredual_hasPropertyK`), and $X^*$ satisfies
   Property($K^*$) (`dalbySpace_hasPropertyKStar`). Viewing $X$ itself as a dual space—either as
   the bidual $X^{**} = (X^*)^*$ or as $Y^* = \mathrm{StrongDual}\ \mathbb{R}\ \mathrm{DalbyPredual}$—yields
   a dual space that satisfies Property($K^*$) (`dalbySpace_strongDual_hasPropertyKStar`,
   `dalbyPredual_hasPropertyKStar`), while `DalbySpace` fails the uniform Kadec–Klee property
   (`dalbySpace_not_hasUniformKadecKlee`) and hence $X^{**} \simeq_{\mathrm{li}} Y^* \simeq_{\mathrm{li}} X$
   fails the weak-star uniform Kadec–Klee property
   (`dalbySpace_strongDual_not_hasWeakStarUniformKadecKlee`,
   `dalbyPredual_not_hasWeakStarUniformKadecKlee`, bundled in `dalbyPredual_counterexample`).
5. **Source Discrepancies (`Errata.lean`, `## Formalization Notes`)**: genuine-carrier
   counterexamples for the source discrepancies in `main.tex:101`, `main.tex:107`, and
   `main.tex:134–165`.

## Module Map

### Paper Modules (`Papers/arxiv_2005_08493/`)

| File | Description |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2005_08493/Defs.lean) | Property($K$), Property($K^*$), Opial moduli, uniform Opial condition, weak* UKK, Property($D$), reflexivity transfer |
| [`MainResult.lean`](Papers/arxiv_2005_08493/MainResult.lean) | Proposition 3.1 (`r_{X^*}(1) > 0` from weak* UKK), main theorem (`HasPropertyKStar`), and `ℓ²` witnesses |
| [`PropertyD.lean`](Papers/arxiv_2005_08493/PropertyD.lean) | Equivalence between `HasPropertyD` and `HasUniformOpialLiminf` / `HasUniformOpialCondition` |
| [`Example.lean`](Papers/arxiv_2005_08493/Example.lean) | `DalbySpace` and `DalbyPredual` constructions, reflexivity, Opial property, Property($K^*$), and failure of weak* UKK |
| [`Errata.lean`](Papers/arxiv_2005_08493/Errata.lean) | Counterexamples on `ℓ²`, `ℓ³`, `DalbySpace`, and `DalbyPredual` for source discrepancies in `main.tex` |

### Supporting Library Modules (`PaperLib/`)

| File | Description |
|:--- |:--- |
| `PaperLib/Analysis/Normed/Lp/DirectSumDual.lean` | Isometric dual identification `(⨁_p E_i)^* ≃ₗᵢ ⨁_q E_i^*` and reflexivity characterization for `ℓᵖ` direct sums |
| `PaperLib/Analysis/Normed/Lp/Opial.lean` | Liminf uniform Opial property for scalar `ℓᵖ` (`1 < p < ∞`) and Opial's property for `ℓᵖ` direct sums of Opial spaces |

## Formalization Notes

Reference source: Tim Dalby, *"$X^*$ with weak* uniform Kadec-Klee property has Property($K^*$)"*,
`arXiv:2005.08493` (<https://arxiv.org/abs/2005.08493>), `main.tex`.

### 1. Definition of the weak* uniform Kadec–Klee property (`main.tex:95–103`, line 101)

- **Compiled statement**: In Section 2 (`main.tex:101`), the conclusion of the weak* uniform
  Kadec–Klee property for a weak* convergent sequence $(x_n^*)$ in $B_{X^*}$ with weak* limit
  $x^*$ and $\operatorname{sep}(x_n^*) > \varepsilon$ is printed as $\|x_n^*\| < 1 - \delta$ rather
  than $\|x^*\| < 1 - \delta$.
- **Counterexample**: On the real Hilbert space $X = \ell_2(\mathbb{N}; \mathbb{R})$, the standard
  unit basis functionals $u_n = e_n^*$ satisfy $\|u_n\| = 1$, $u_n \rightharpoonup^* 0$, and
  $\operatorname{sep}(u_n) = \sqrt{2} > 1$, so $\|u_n\| < 1 - \delta$ fails for every $\delta > 0$.
  Formalized in [`Errata.lean`](Papers/arxiv_2005_08493/Errata.lean) as `erratum_weakStarUKK_literal_false_on_ellTwo`.
- **Resolution**: In the proof of Proposition 3.1 (`main.tex:126`), the paper applies the bound to
  the weak* limit (`‖x^* / (1 + ε)‖ < 1 - δ`). We formalize the standard limit-norm definition in
  `HasWeakStarUniformKadecKlee` (`Defs.lean`) and preserve the literal formula in
  `HasWeakStarUniformKadecKleeLiteral` (`Defs.lean`).

### 2. Quantifier order in Proposition 3.1 (`main.tex:120–128`)

- **Compiled argument**: Given $0 < \varepsilon < 1$, `main.tex:120–126` extracts a subsequence with
  $\operatorname{sep}(x_n^*) > \varepsilon$, obtains $\delta = \delta(\varepsilon / 2) > 0$ from
  the weak* uniform Kadec–Klee property at separation $\varepsilon / 2$, and then specializes to
  $\varepsilon < \delta$ (`main.tex:128`), where $\delta$ itself depends on $\varepsilon$.
- **Resolution**: Passing to a subsequence of $(x_n^*)$ with $x_n^* \rightharpoonup^* 0$ and
  $\liminf_{n \to \infty} \|x_n^*\| \ge 1$ yields a fixed separation bound
  $\operatorname{sep}(x_n^*) \ge 5/8$ independent of $\varepsilon$, so
  $\operatorname{sep}((x_n^* + x^*)/(1 + \varepsilon)) > 1/4$ for all $0 < \varepsilon < 1$.
  Choosing $\delta > 0$ once for separation $1/4$ and then taking $\varepsilon = \min(1/2, \delta/2)$
  completes the contradiction cleanly without assuming completeness or weak* sequential compactness
  of $B_{X^*}$ (`zero_lt_weakStarOpialModulus_one_of_hasWeakStarUniformKadecKlee` in
  [`MainResult.lean`](Papers/arxiv_2005_08493/MainResult.lean)).

### 3. Duality-map `liminf` inequality on $\ell_p$ for $p > 2$ (`main.tex:152–154`)

- **Compiled statement**: In the Example of Section 3 (`main.tex:152–154`), it is stated that for
  $y_n \rightharpoonup y_\infty \ne 0$ in $\ell_p$ and $y_n^* \in J(y_n)$, the weak* convergence
  $\|y_n\|_p^{p-2} y_n^* \rightharpoonup^* \|y_\infty\|_p^{p-2} y_\infty^*$ implies
  $\liminf_{n \to \infty} y_n^*(y_\infty) \ge \|y_\infty\|_p^2$.
- **Counterexample**: On $\ell_3(\mathbb{N}; \mathbb{R})$, let $y_\infty = \frac{1}{2} e_0$ and
  $y_n = y_\infty + e_{n+1}$. Then $y_n \rightharpoonup y_\infty \ne 0$, $\|y_n - y_\infty\|_3 = 1$,
  and $\|y_n\|_3^3 = 9/8$ for all $n$. For the unique normalized duality functional
  $y_n^* \in J(y_n)$,
  $$y_n^*(y_\infty) = \frac{\|y_\infty\|_3^3}{\|y_n\|_3} = \frac{1/8}{(9/8)^{1/3}} < \frac{1}{4} = \|y_\infty\|_3^2.$$
  More generally, whenever $\lim_{n \to \infty} \|y_n - y_\infty\|_p = c > 0$ and $p > 2$,
  $$\lim_{n \to \infty} y_n^*(y_\infty) = (\|y_\infty\|_p^p + c^p)^{-(p-2)/p} \|y_\infty\|_p^p = \left(\frac{\|y_\infty\|_p^p}{\|y_\infty\|_p^p + c^p}\right)^{(p-2)/p} \|y_\infty\|_p^2 < \|y_\infty\|_p^2.$$
  Formalized in [`Errata.lean`](Papers/arxiv_2005_08493/Errata.lean) as
  `exists_ellThree_duality_liminf_lt_norm_sq` and `erratum_example_duality_liminf_inequality_false`.

### 4. Property($D$), uniform Opial's condition, and $r_X(1) > 0$ on $X = (\ell_2 \oplus \ell_3 \oplus \cdots)_2$ (`main.tex:107, 134–135, 156–165`)

- **Compiled statement**: Section 3 (`main.tex:134–135, 156–165`) asserts that
  $X = (\ell_2 \oplus \ell_3 \oplus \cdots \oplus \ell_n \oplus \cdots)_2$ has Property($D$) with
  $\alpha(t) = t^2$, satisfies the uniform Opial condition, and hence satisfies $r_X(1) > 0$. In
  `main.tex:159–162`, the coordinatewise `liminf` over $p \in N$ is evaluated using the lower bound
  $\|x_\infty^p\|_p^2$ (omitting the scaling factor
  $(\|x_\infty^p\|_p^p + c_p^p)^{-(p-2)/p} \|x_\infty^p\|_p^{p-2} = (\|x_\infty^p\|_p^p / (\|x_\infty^p\|_p^p + c_p^p))^{(p-2)/p}$,
  where $c_p = \lim_{n \to \infty} \|x_n^p - x_\infty^p\|_p$).
- **Counterexample**: Choosing $x_\infty$ supported in the summand $\ell_p$ with
  $x_\infty^p = \frac{1}{2} e_0$ and $x_n = x_\infty + e_{n+1}^{(p)}$ gives
  $\|x_n - x_\infty\|_X = 1$, $\|x_\infty\|_X = 1/2$, and
  $$\lim_{n \to \infty} x_n^*(x_\infty) = (1 + 2^{-p})^{-(p-2)/p} \cdot 2^{-p} \le 2^{-p} \longrightarrow 0 \quad (p \to \infty),$$
  so no strictly positive function $\alpha : (0, \infty) \to (0, \infty)$ can satisfy Property($D$)
  on $X$. Moreover, taking $x_n = e_{n+1}^{(p)}$ and $y = e_0^{(p)}$ in the $\ell_p$ summand gives
  $\|x_n\|_X = 1$, $\|y\|_X = 1$, and $\|x_n + y\|_X = 2^{1/p} \to 1$ as $p \to \infty$, so
  $r_X(1) = 0$ and $X$ does not satisfy the uniform Opial condition. Formalized in
  [`Errata.lean`](Papers/arxiv_2005_08493/Errata.lean) as `erratum_dalbySpace_not_hasPropertyD`,
  `erratum_dalbySpace_opialModulus_one_eq_zero`, and
  `erratum_dalbySpace_not_hasUniformOpialCondition`.
- **Resolution & consequence for `main.tex:107`**: Each summand $\ell_p$ ($1 < p < \infty$) satisfies
  Opial's condition (`lp.hasOpial` in `PaperLib/Analysis/Normed/Lp/Opial.lean`), and an
  $\ell_2$-direct sum of Banach spaces satisfying Opial's condition again satisfies Opial's
  condition (`lp.hasOpial_of_forall`). Hence $X$ satisfies Opial's condition (`dalbySpace_hasOpial`)
  and Property($K$) (`dalbySpace_hasPropertyK`). Viewed as a dual space—either as the bidual
  $X^{**} = (X^*)^* \simeq_{\mathrm{li}} X$ or as the strong dual $Y^* \simeq_{\mathrm{li}} X$ of
  its explicit separable reflexive predual $Y = \mathrm{DalbyPredual}$—this dual space has
  Property($K^*$) (`dalbySpace_strongDual_hasPropertyKStar`, `dalbyPredual_hasPropertyKStar`) while
  lacking the weak* uniform Kadec–Klee property
  (`dalbySpace_strongDual_not_hasWeakStarUniformKadecKlee`,
  `dalbyPredual_not_hasWeakStarUniformKadecKlee`), so the paper's main separating example in
  [`Example.lean`](Papers/arxiv_2005_08493/Example.lean) (`dalbyPredual_counterexample`) holds
  unconditionally. Furthermore, because $X$ is separable and satisfies Property($K$) with
  $r_X(1) = 0$ (and $Y = \mathrm{DalbyPredual}$ is separable with $Y^* \simeq_{\mathrm{li}} X$
  satisfying Property($K^*$) and $r_{Y^*}(1) = 0$), `DalbySpace` and `DalbyPredual` also refute the
  forward direction of the equivalence cited at `main.tex:107` (`Property(K) → r_X(1) > 0` and
  `Property(K^*) → r_{X^*}(1) > 0`; formalized as
  `erratum_hasPropertyK_not_implies_opialModulus_one_pos` and
  `erratum_hasPropertyKStar_not_implies_weakStarOpialModulus_one_pos` in
  [`Errata.lean`](Papers/arxiv_2005_08493/Errata.lean)), while the reverse implication used in the
  main theorem holds unconditionally (`hasPropertyK_of_zero_lt_opialModulus_one` and
  `hasPropertyKStar_of_zero_lt_weakStarOpialModulus_one` in
  [`MainResult.lean`](Papers/arxiv_2005_08493/MainResult.lean)).

## Source & Attribution

- **Title**: *$X^*$ with weak* uniform Kadec-Klee property has Property($K^*$)*
- **Authors / Creators**: Tim Dalby
- **Original Source**: <https://arxiv.org/abs/2005.08493> (`arXiv:2005.08493`, submitted 2020-05-18, updated 2020-06-08)
- **Dedication & License**: Public Domain Dedication — **CC0 1.0 Universal**
  (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code at
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Warranty Disclaimer**: The work is associated with CC0 1.0 and is provided as-is without
  warranties of any kind (see CC0 1.0 §4 at
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an
  AI-generated adaptation of the original LaTeX preprint (`main.tex`).
- **Non-Endorsement**: This adaptation does not imply endorsement by the original author.
