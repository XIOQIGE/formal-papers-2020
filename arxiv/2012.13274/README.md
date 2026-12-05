# Fundamental Region Areas of Algebraic Trigonometric Binary Forms (`arXiv:2012.13274`)

Lean 4 formalization of Anton Mosunov, *On the Area of the Fundamental Region of a Binary Form Associated with Algebraic Trigonometric Quantities* (`arXiv:2012.13274`, *Mathematika* **67** (2021), 532–551).

## Scope & Verification Status

Every theorem, proposition, lemma, and corollary in the compiled source (`mosunov-chebyshev-area.tex`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems:

- **Proposition 3.1** and Stewart–Xiao's Beta formula: exact area $A_{F_n}$ of $F_n(x, y) = ax^n + by^n$ for nonzero $a, b \in \mathbb{Z}$, $n \ge 3$, and $\lim_{n \to \infty} A_{F_n} = 4$.
- **Theorem 1.1** and **Lemmas 4.1–4.4**: trigonometric/hyperbolic evaluations of $\Psi_n$, cyclotomic $\ell_1$-norm bounds (`l1Norm_cyclotomic_le`, `prod_l1Norm_cyclotomic_le`), integral bounds on $\int_{\mathbb{R}} |\Psi_n(x)|^{-\alpha}\,dx$, sharp two-sided bounds on $A_{\Psi_n}$ for $\varphi(n) \ge 6$, and $\lim_{n \to \infty} A_{\Psi_n} = 16/3$.
- **Corollary 1.2**: five-case conjugacy identity $\Pi_n(x, y) = \Psi_{c(n)}(x, y)$ for all $n \ge 1$ and $\lim_{n \to \infty} A_{\Pi_n} = 16/3$.
- **Theorem 1.3** and **Lemma 6.1**: root product formula for $T_n(x, y)$ (`chebyshevTForm_eq_prod`), sharp two-sided bounds on $A_{T_n}$ for all $n \ge 3$, and $\lim_{n \to \infty} A_{T_n} = 8/3$.
- **Theorem 1.4** and **Lemma 7.1**: root product formula for $U_n(x, y)$ (`chebyshevUForm_eq_prod`), sharp two-sided bounds on $A_{U_n}$ for all $n \ge 3$, and $\lim_{n \to \infty} A_{U_n} = 8/3$.
- **Proposition 8.1**: discriminant-rescaled upper bounds, exact degree-$3$ identity $Q(T_3) = Q(U_3) = Q(S_3) = 3 B(1/3, 1/3)$, full analytic proof of $Q(T_n) \le Q(S_n)$ and $Q(U_n) \le Q(S_n)$ for every integer $n \ge 3$ (without relying on floating-point numerical tables for $3 \le n \le 9$), and $\lim_{n \to \infty} Q(\Psi_n) = \lim_{n \to \infty} Q(\Pi_n) = \lim_{n \to \infty} Q(T_n) = \lim_{n \to \infty} Q(U_n) = 16/3$.
- **Conjecture 1.5**: Bean's open isoperimetric conjecture is formulated as the predicate `Polynomial.BeanConjecture` in `PaperLib.NumberTheory.BinaryForm.BeanExtremal`, together with its conditional consequences ($M_n = Q(S_n) = Q(F_n^*)$, equality attainment if and only if $F$ is $(\mathbb{C}^\times \times \mathrm{GL}_2(\mathbb{R}))$-equivalent to $S_n$, and $\lim_{n \to \infty} M_n = 2\pi$).

Numeric decimal approximation entries in Tables 1 and 2 of the paper (computed in Mathematica) and the illustrative contour plots (Figures 1–3) are non-theorem display artifacts and are not formalized as decimal tables; all inequalities proved in Proposition 8.1 via those tables are established analytically for every $n \ge 3$.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Polynomial.BeanConjecture` (`PaperLib.NumberTheory.BinaryForm.BeanExtremal`), passed explicitly as `(h : BeanConjecture)` to `Papers.arxiv_2012_13274.beanConjecture_scaledBeanForm_sup_and_limit` and `Papers.arxiv_2012_13274.beanConjecture_eq_iff_isComplexScaleGL2REquiv_scaledBeanForm`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2012_13274`)

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2012_13274` | Umbrella re-exporting all paper modules. |
| `Papers.arxiv_2012_13274.BinomialForm` | Binomial forms $F_n(x, y) = ax^n + by^n$, Stewart–Xiao area formula, and Proposition 3.1. |
| `Papers.arxiv_2012_13274.PsiIntegral` | Cyclotomic positivity on $\mathbb{R}$, disk bounds, angle-folding + Chebyshev integral bound for $C_1$, and hyperbolic Beta-substitution bounds for $C_2, C_3$. |
| `Papers.arxiv_2012_13274.TrigMinpoly` | Homogenized minimal polynomials $\Psi_n$ and $\Pi_n$, Lemmas 4.1–4.4, Theorem 1.1, Corollary 1.2, and discriminant bounds on $\Psi_n$. |
| `Papers.arxiv_2012_13274.ChebyshevFirst` | Homogenized Chebyshev forms $T_n(x, y)$, root product formula (`chebyshevTForm_eq_prod`), Lemma 6.1, Theorem 1.3, and folded $[0, 1]$ bound for $T_n$. |
| `Papers.arxiv_2012_13274.ChebyshevSecond` | Homogenized Chebyshev forms $U_n(x, y)$, root product formula (`chebyshevUForm_eq_prod`), Lemma 7.1, Theorem 1.4, and folded $[0, 1]$ representation for $U_n$. |
| `Papers.arxiv_2012_13274.ChebyshevTBeanBound` | Discriminant-rescaled bounds, degree-$3$ Beta evaluation $Q(T_3) = Q(U_3) = Q(S_3) = 3 B(1/3, 1/3)$, limits $Q(T_n), Q(U_n) \to 16/3$, and $Q(T_n) \le Q(S_n)$ for all $n \ge 3$. |
| `Papers.arxiv_2012_13274.ChebyshevUCore` | Folded angle sums, Hölder inequality, tail bounds, and degree-$4$ secant bound for $U_n$. |
| `Papers.arxiv_2012_13274.ChebyshevUBeanBound` | Complete analytic proof of $Q(U_n) \le Q(S_n)$ for all $n \ge 3$. |
| `Papers.arxiv_2012_13274.BeanConjecture` | Limits $Q(\Psi_n), Q(\Pi_n) \to 16/3$, full Proposition 8.1, and conditional consequences of Conjecture 1.5. |

### Reusable Library Foundations (`PaperLib`)

- `PaperLib.NumberTheory.BinaryForm.FundamentalRegion`: classical binary-form discriminant, $\mathrm{GL}_2$ substitution action, fundamental region $R_F$, Mahler finiteness, Bean's integral formula, and Bean's invariant $Q(F)$.
- `PaperLib.NumberTheory.BinaryForm.BeanExtremal`: Bean's extremal form $F_n^*$, Mosunov's scaled form $S_n$, exact formulas for $A_{F_n^*}$, $A_{S_n}$, $Q(F_n^*) = Q(S_n)$, limits $A_{S_n} \to \pi$ and $Q(S_n) \to 2\pi$, and the canonical `Polynomial.BeanConjecture` predicate.
- `PaperLib.NumberTheory.Cyclotomic.RealMinpoly`: minimal polynomial of $2\cos(2\pi/n)$, Lehmer's identity, discriminant bounds $1 \le |D(\Psi_n)| \le n^{\varphi(n)/2}$, Fouvry–Waldschmidt $\ell_1$-norm bounds, and divisor/totient asymptotic limits.
- `PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDiscriminant`: exact discriminants $D_{T_n} = 2^{(n-1)^2} n^n$ and $D_{U_n} = 2^{n^2} (n + 1)^{n - 2}$, hyperbolic evaluations, and Beta-function identities.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On the Area of the Fundamental Region of a Binary Form Associated with Algebraic Trigonometric Quantities*
- **Author(s)**: Anton Mosunov
- **Copyright**: Copyright © 2020 Anton Mosunov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.13274 (`arXiv:2012.13274`); DOI: https://doi.org/10.1112/mtk.12087; Mathematika 67 (2021) 532-551 (Rank #136)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
