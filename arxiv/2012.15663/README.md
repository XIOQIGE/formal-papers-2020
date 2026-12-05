# Staircase Palindromic Polynomials (`arXiv:2012.15663v1`)

Lean 4 formalization of the preprint *Staircase palindromic polynomials* by Rabi K. C. and
Abdalnaser Algoud (`arXiv:2012.15663v1`).

## Formalization Notes

The main cyclotomic factorization results of Rabi K. C. and Abdalnaser Algoud, *Staircase
palindromic polynomials* (`arXiv:2012.15663v1`, submitted December 31, 2020) — in particular
Theorem 2.3, Theorem 3.3, and Lemma 4.2 — hold as stated. During formalization of the compiled
preprint (`main.tex` Sections 2–4), four minor indexing and parity discrepancies were noted in
auxiliary statements and remarks; each is recorded below with its compiled source location, a
compiling counterexample on genuine `ℝ[X]` carriers satisfying all standing assumptions of the
preprint, and the corresponding amended Lean theorem inside `namespace Papers.arxiv_2012_15663`.

---

### 1. Summation Bounds and Upper-Ramp Exponent in Lemma 3.2

- **Source location**: `main.tex`, Section 3, Lemma 3.2 (lines 286–296), `arXiv:2012.15663v1`.
- **Note**:
  1. Line 289 writes the three-part sum for $S(x, n, h)$ with third term
     $\sum_{i=1}^{h} (h - i) x^{i + n}$, whereas line 327 of the proof derives
     $\sum_{i=1}^{h-1} (h - i) x^{(n + 1 - h) + i}$ (having degree $n$ rather than $n + h - 1$).
  2. Line 293 writes the all-one factorization as
     $S(x, n, h) = \sum_{i=1}^{l} x^i \cdot \sum_{j=1}^{m} x^j$ starting at $i = 1$ and $j = 1$,
     whereas line 302 of the proof expands $(1 + x + \dots + x^{\ell})(1 + x + \dots + x^{m})$
     starting at $0$. Any product of two sums $\sum_{i=1}^{\ell} x^i$ and $\sum_{j=1}^{m} x^j$
     vanishes at $x = 0$, whereas $S(0, n, h) = 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2012_15663.counterexample_lem_all1_third_sum_exponent` (`Basic.lean`): at
    $n = 2, h = 2$ over `ℝ[X]` ($S(x, 2, 2) = x^2 + 2x + 1$), the literal sum on line 289 has
    cubic coefficient $1 \neq 0$.
  - `Papers.arxiv_2012_15663.counterexample_lem_all1_lower_index` (`Basic.lean`): at
    $n = 2, h = 2$ over `ℝ[X]`, no $\ell, m \in \mathbb{N}$ satisfy
    $S(x, 2, 2) = (\sum_{i=1}^{\ell} x^i)(\sum_{j=1}^{m} x^j)$.
- **Amended statements**: `Papers.arxiv_2012_15663.staircasePoly_eq_three_sums`,
  `Papers.arxiv_2012_15663.staircasePoly_eq_mul_allOnePoly`, and
  `Papers.arxiv_2012_15663.IsStaircasePalindromic.exists_eq_mul_allOnePoly` (`Basic.lean`).

---

### 2. Parity Condition for $-1$ as a Root in the Closing Remark of Section 3

- **Source location**: `main.tex`, Section 3, Remark 3.4 (lines 397–399),
  `arXiv:2012.15663v1`.
- **Note**: After noting that complex roots occur in conjugate pairs and that $-1$ is the
  only possible real root of $S(x, n, h)$, lines 397–398 state that if $\zeta = -1$ is a root of
  $S(x, n, h)$, then either $n$ is odd or $n$ is even and $h = 2$. When $n$ is even, both $h$ and
  $n + 2 - h$ have the same parity, so $\Psi_2(x) = x + 1$ divides $S(x, n, h)$ whenever $h$ is
  even; for $n \ge 6$, even heights $h \ge 4$ satisfy $1 \le h \le \lceil (n + 1) / 2 \rceil$ as
  well. In particular, for $n = 6$ and $h = 4$, $S(x, 6, 4) = (1 + x + x^2 + x^3)^2$ satisfies
  $S(-1, 6, 4) = 0$ with $n$ even and $h = 4 \neq 2$.
- **Lean counterexample**: `Papers.arxiv_2012_15663.counterexample_remark_neg_one_root`
  (`Roots.lean`), verifying at $n = 6, h = 4$ over `ℝ[X]` that `staircasePoly ℝ 6 4` satisfies
  `IsStaircasePalindromic 6 4`, vanishes at $-1$, and refutes `Odd 6 ∨ (Even 6 ∧ 4 = 2)`.
- **Amended statements**: `Papers.arxiv_2012_15663.isRoot_neg_one_staircasePoly_iff` and
  `Papers.arxiv_2012_15663.IsStaircasePalindromic.isRoot_neg_one_iff` (`Roots.lean`), proving
  that $-1$ is a root of $S(x, n, h)$ if and only if $n$ is odd or $h$ is even.

---

### 3. Reduced Degree $n / d$ in Missing Terms SP Polynomials (Lemma 4.4)

- **Source location**: `main.tex`, Section 4.3, Definition 4.3 (line 532) and Lemma 4.4
  (lines 541, 543, 545, and 564), `arXiv:2012.15663v1`.
- **Note**: A missing terms SP polynomial $M(x, n, h) = S(x^d, n / d, h)$ with divisor
  $d \mid n$ has nonzero coefficients at multiples of $d$ forming the staircase palindromic
  polynomial of reduced degree $n / d$ (rather than degree $n$ on line 532). While the general
  product formula on line 539 uses the reduced degree $(n / d) + 2 - h$, the accompanying text on
  line 541 writes $n + 2 - h$ and the $h = 1$ specialization on lines 543 and 564 indexes $\tau_1$
  over nontrivial divisors of $n + 1$ rather than $(n / d) + 1$. For $n = 4, d = 2, h = 1$,
  $M(x, 4, 1) = x^4 + x^2 + 1$ has degree $4$, whereas $\prod_{\tau_1 \mid 5, \tau_1 \neq 1}
  \Psi_{\tau_1}(x^2) = \Psi_5(x^2)$ has degree $8$.
- **Lean counterexample**: `Papers.arxiv_2012_15663.counterexample_msp_one_unscaled_divisors`
  (`Extensions.lean`), giving a counterexample to the unscaled $n + 1$ divisor product at $n = 4, d = 2, h = 1$ over
  `ℝ[X]`.
- **Amended statements**: `Papers.arxiv_2012_15663.missingStaircasePoly_one_eq_prod_cyclotomic_X_pow`
  and `Papers.arxiv_2012_15663.IsMissingStaircasePoly.eq_prod_cyclotomic_X_pow_one`
  (`Extensions.lean`), indexing $\tau_1$ over `(n / d + 1).divisors.erase 1`.

---

### 4. Zero-Indexed Peak Coefficient in Geometric SP Polynomials (Lemma 4.7)

- **Source location**: `main.tex`, Section 4.4, Lemma 4.7 (line 677;
  cf. also Definition 4.3, line 532), `arXiv:2012.15663v1`.
- **Note**: Under the $0$-indexed coefficient convention $S(x, n, h) = \sum_{i=0}^{n} a_i x^i$
  of Definition 3.1, line 677 writes the height parameter as $h = a_{\lceil (n + 1) / 2 \rceil}$.
  When $n = 2r$ is even and $h = r + 1 = \lceil (n + 1) / 2 \rceil$ is the maximal height ($r \ge 1$),
  the central peak occurs at index $\lfloor n / 2 \rfloor = r = \lceil (n + 1) / 2 \rceil - 1$,
  whereas $a_{r + 1} = r = h - 1 \neq h$. For $n = 4, h = 3, \alpha = 3$ ($G(x) = 81x^4 + 54x^3 +
  27x^2 + 6x + 1$), $a_{\lceil 5 / 2 \rceil} = a_3 = 2 \neq 3$, and substituting $2$ for $h$ in the
  cyclotomic product yields $(3x + 1)^2 (9x^2 + 1) \neq G(x)$.
- **Lean counterexample**: `Papers.arxiv_2012_15663.counterexample_gsp_ceil_index_height`
  (`Extensions.lean`), verifying at $n = 4, h = 3, \alpha = 3$ over `ℝ[X]` both that
  $a_{\lceil (4 + 1) / 2 \rceil} \neq 3$ and that the product evaluated at height $2$ differs from
  `geomStaircasePoly ℝ 4 3 3`.
- **Amended statements**: `Papers.arxiv_2012_15663.IsGeomStaircasePoly.eq_prod_cyclotomic_C_mul_X`
  (stating the factorization directly in terms of the height $h$ of the rescaled SP polynomial) and
  `Papers.arxiv_2012_15663.IsGeomStaircasePoly.coeff_half_div_pow_eq_height` (`Extensions.lean`),
  recovering $h = b_{\lfloor n / 2 \rfloor} / \alpha^{\lfloor n / 2 \rfloor}$ for all $n$ and $h$.

## Source & Attribution

- **Title**: *Staircase palindromic polynomials*
- **Author(s)**: Rabi K. C., Abdalnaser Algoud
- **Copyright**: Copyright © 2020 Rabi K. C., Abdalnaser Algoud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.15663 (`arXiv:2012.15663`, formalized version `arXiv:2012.15663v1`, submitted December 31, 2020); arXiv math.NT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, worked example, and mathematical remark in the compiled preprint
(`main.tex`, Sections 1–4) is formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axiom extensions or open-conjecture hypotheses.
All paper-specific declarations are placed inside `namespace Papers.arxiv_2012_15663`, building on
`Polynomial.cyclotomic` in Mathlib and `Polynomial.IsSelfReciprocal` in
`PaperLib.Algebra.Polynomial.SelfReciprocal`.

Four minor indexing and parity discrepancies in the preprint statements (none affecting the headline
cyclotomic factorization results Theorem 3.3 or Lemma 4.2) are documented in
`## Formalization Notes` alongside compiling counterexamples on `ℝ[X]` and sharp amended theorems.

## Module Overview

| Preprint Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section 2.1–2.2, Section 3 (through Theorem 3.3) | `Papers/arxiv_2012_15663/Basic.lean` | Complex roots of unity (`unitRootGenerator`), uniqueness of `Polynomial.cyclotomic n ℤ` (`cyclotomic_int_unique_divisor`), prime cyclotomic and divisor-product identities (Theorem 2.3), all-one polynomials (`allOnePoly`, `IsAllOnePoly`), staircase palindromic polynomials (`IsStaircasePalindromic`, `staircasePoly`), exact count `⌈((n : ℝ) + 1) / 2⌉₊` (`ncard_setOf_isStaircasePalindromic`), all-one product decomposition (Lemma 3.2), and cyclotomic factorizations (Theorem 3.3, Eqs. (3.1)–(3.2)). |
| Section 1, Section 2.1 note, Section 3 (examples & root structure) | `Papers/arxiv_2012_15663/Roots.lean` | Monic irreducible cyclotomic factorizations over `ℤ[X]` and `ℚ[X]`, root-of-unity and unit-circle characterizations (`‖ζ‖ = 1`), worked degree-`7` classification and `S(x, 4, 3) = (x^2 + x + 1)^2` example, complex-conjugate root symmetry, proof that `-1` is the unique possible real root, and sharp parity criterion `Odd n ∨ Even h` for `-1` to be a root. |
| Section 4.1–4.4 | `Papers/arxiv_2012_15663/Extensions.lean` | Cyclotomic substitution identities for `Ψ_m(-x)` and `Ψ_m(x^p)`, alternating sign SP polynomials (`IsAltStaircasePoly`, `altStaircasePoly`, Lemma 4.2), missing terms SP polynomials (`IsMissingStaircasePoly`, `missingStaircasePoly`, Lemma 4.4), and geometric SP polynomials (`IsGeomStaircasePoly`, `IsGSP`, `geomStaircasePoly`, parameter uniqueness, `α = ±1` specializations, and Lemma 4.7). |
| Umbrella | `Papers/arxiv_2012_15663.lean` | Public re-export of all three modules. |

## Verification

To build, lint, and audit the axioms of this formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2012_15663
```
