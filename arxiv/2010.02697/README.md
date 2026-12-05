# Semi-Discrete Grüss–Voronovskaya-Type and Grüss-Type Estimates for Bernstein–Kantorovich Polynomials

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Sorin G. Gal, *Semi-discrete Grüss-Voronovskaya-type and Grüss-type estimates for Bernstein-Kantorovich polynomials* (`arXiv:2010.02697v1`).

## Formalization Notes

All mathematical results in `main.tex` (`arXiv:2010.02697v1`) hold as intended. The following minor typographical items in the compiled source were noted during formalization:

1. **Omitted equality sign in Bernstein basis definition (`main.tex`, Section 2, line 133)**:
   The source writes $p_{n, k}(x){n\choose k}x^{k}(1-x)^{n-k}$ without an explicit `=` sign between $p_{n, k}(x)$ and $\binom{n}{k}x^k(1-x)^{n-k}$. The formalization uses the standard binomial basis polynomial `bernsteinPolynomial ℝ n k`.

2. **Index range $n \ge 1$ in the Acu–Gonska $1/(2n)$ bound (`main.tex`, Section 2, Remark 2.2, line 177)**:
   Remark 2.2 cites the Acu–Gonska (2019) inequality
   $$|K_n(h)(x) - h(x)| \le \frac{1}{2n}\|h'\| + \frac{8}{9n}\|h''\|$$
   with $n \in \mathbb{N}$ (which in the paper's convention includes $0$, as in line 135). Because $1/(2n)$ requires $n \ge 1$, the quantitative inequality `Polynomial.abs_eval_bernsteinKantorovich_sub_le_acu_gonska` states the explicit hypothesis `1 ≤ n` (while `Polynomial.abs_eval_bernsteinKantorovich_sub_le_c2` covers all $n \in \mathbb{N}$ with denominators $2(n + 1)$ and $(n + 1)^2$), and the asymptotic derivation `isBigO_sSup_gruss_voronovskaya_c3` restricts to $n \ge 1$.

3. **Theorem numbering cross-reference (`main.tex`, Section 2, lines 143 and 192)**:
   In Remark 2.3 (line 192), the text refers to `Theorem 2.1`, whereas the theorem environment at line 143 carries  (which renders as Theorem 2.1 in Section 2).

## Source & Attribution

- **Title**: *Semi-discrete Grüss-Voronovskaya-type and Grüss-type estimates for Bernstein-Kantorovich polynomials*
- **Author(s)**: Sorin G. Gal
- **Copyright**: Copyright © 2020 Sorin G. Gal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.02697 (`arXiv:2010.02697v1`); arXiv math.CA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Formalized version**: `arXiv:2010.02697v1` (`main.tex`).
- **Axioms**: Every theorem in `Papers/arxiv_2010_02697/` and its supporting `PaperLib/Analysis/BernsteinKantorovich/` modules is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Shared library carriers**: Built directly on the canonical Bernstein–Kantorovich polynomial operator `Polynomial.bernsteinKantorovich`, its positive linear operator realization `bernsteinKantorovichPosLinearMap`, exact moments, and quantitative `C²([0, 1])` bounds in `PaperLib.Analysis.BernsteinKantorovich.Basic` and `PaperLib.Analysis.BernsteinKantorovich.Moments`, together with `Metric.modulusOfContinuityOn` from `PaperLib.Analysis.Approximation.Korovkin`.

## Module Structure

- [`Papers/arxiv_2010_02697.lean`](Papers/arxiv_2010_02697/): Top-level export module re-exporting all formalization files in `namespace Papers.arxiv_2010_02697`.
- [`Papers/arxiv_2010_02697/SemiDiscreteVoronovskaya.lean`](Papers/arxiv_2010_02697/SemiDiscreteVoronovskaya.lean): Definitions and uniform $\mathcal{O}(1/n)$ bounds for the moment kernels $F_n(x)$ and $E_n(x, y)$, uniform supremum norm $\|f\|$ on $[0, 1]$, $C^2([0, 1])$ product Leibniz rules, and a self-contained proof of the semi-discrete quantitative Voronovskaya estimate for $K_n$ cited from S. G. Gal (2020), *Results Math.* **75**(3), Art. 117, Corollary 4.1.
- [`Papers/arxiv_2010_02697/GrussVoronovskaya.lean`](Papers/arxiv_2010_02697/GrussVoronovskaya.lean): First-order divided differences $[x, y; f]$ and their Leibniz product identity, the algebraic decomposition and main semi-discrete Grüss–Voronovskaya-type theorem, the diagonal ($y \to x$) quantitative estimate on $C^2([0, 1])$, the uniform $\mathcal{O}(1/\sqrt{n})$ Grüss–Voronovskaya asymptotic bound on $C^3([0, 1])$ (Remark 2.2), the perturbed (discrete) Grüss-type inequality and uniform $\mathcal{O}(1/n)$ Grüss-type bound on $C^2([0, 1])$ (Remark 2.3), and a concrete non-vacuity specialization.
- `## Formalization Notes`: Minor typographical and index-domain notes recorded from `arXiv:2010.02697v1`.

## Main Theorems

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2010_02697`) | Summary |
|:--- |:--- |:--- |
| Section 2, lines 135–142 | `bernsteinKantorovichF`, `bernsteinKantorovichE`, `isBigO_sSup_abs_bernsteinKantorovichF`, `isBigO_sSup_abs_bernsteinKantorovichE` | Definitions of $F_n(x)$ and $E_n(x, y)$ and uniform $\mathcal{O}(1/n)$ bounds on $[0, 1]$ and $[0, 1]^2$. |
| Section 2, lines 157–172 (Gal 2020, Cor. 4.1) | `abs_eval_bernsteinKantorovich_semiDiscrete_voronovskaya` | Semi-discrete quantitative Voronovskaya estimate for $K_n(h)(x)$ with $h \in C^2([0, 1])$ and $x \ne y$. |
| Section 2, lines 143–174 | `semiDiscrete_gruss_voronovskaya_identity`, `abs_semiDiscrete_gruss_voronovskaya` | Algebraic decomposition and main semi-discrete Grüss–Voronovskaya-type estimate for $f, g \in C^2([0, 1])$. |
| Section 2, lines 175–183 (Remark 2.2) | `abs_gruss_voronovskaya_c2`, `isBigO_sSup_gruss_voronovskaya_c3` | Limit $y \to x$ and uniform $\mathcal{O}(1/\sqrt{n})$ Grüss–Voronovskaya bound for $f, g \in C^3([0, 1])$. |
| Section 2, lines 184–211 (Remark 2.3) | `abs_perturbed_gruss_estimate`, `isBigO_sSup_gruss_c2` | Perturbed discrete Grüss-type inequality and uniform $\mathcal{O}(1/n)$ Grüss-type bound for $f, g \in C^2([0, 1])$. |
