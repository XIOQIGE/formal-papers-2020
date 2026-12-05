# Exponential--Weierstrass Type, Exponential--Jacobi Type and Solitary Type Solutions to Some Conformable Fractional Equations

## Source & Attribution

- **Title**: *Exponential--Weierstrass type, exponential--Jacobi type and solitary type solutions to some conformable fractional equations*
- **Author(s)**: Sirendaoreji
- **Copyright**: Copyright © 2020 Sirendaoreji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.05635 (`arXiv:2011.05635`); arXiv math.CA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Sirendaoreji's preprint *Exponential--Weierstrass type, exponential--Jacobi type and solitary type solutions to some conformable fractional equations* (`arXiv:2011.05635`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `TauCeti`, and reusable `PaperLib` modules for conformable fractional calculus (`PaperLib.Analysis.FractionalCalculus.Conformable`, `PaperLib.Analysis.FractionalCalculus.ConformableWave`), real-invariant Weierstrass elliptic functions (`PaperLib.Analysis.SpecialFunctions.RealWeierstrass`), and Glaisher's reciprocal/quotient Jacobi elliptic functions (`PaperLib.Analysis.SpecialFunctions.JacobiElliptic.GlaisherQuotients`).

All mathematical statements in Sections 1--3 of the source preprint are formalized:

1. **Conformable Fractional Calculus & Auxiliary Nonlinear ODE Method (Sections 1--2)**:
   - Difference-quotient conformable fractional derivatives $D_t^\alpha$, linearity, power rule, Leibniz product rule, chain rule, and traveling-wave coordinate reduction $\xi = x^\beta/\beta + \omega t^\alpha/\alpha$.
   - First auxiliary second-order nonlinear ODE $F''(\xi) = b F^2(\xi) - 6 a^2 F(\xi) + 5 a F'(\xi)$ and its three explicit solutions (exponential--Weierstrass with equianharmonic invariants $(g_2, g_3) = (0, g_3)$, squared hyperbolic tangent, and squared hyperbolic cotangent away from poles).
   - Second auxiliary second-order nonlinear ODE $F''(\xi) = c F^3(\xi) - 2 a^2 F(\xi) - 3 a F'(\xi)$ and its six explicit solutions (exponential--$\mathrm{ds}$, exponential--$\mathrm{nc}$, hyperbolic tangent, hyperbolic cotangent for $c = 2$; exponential--$\mathrm{cn}$ and exponential--$\mathrm{sd}$ for $c = -2$, all at the lemniscatic modulus $k = \sqrt{2}/2$).
   - Higher-derivative expansions and algebraic coefficient reductions for the affine ansatz $u(\xi) = a_0 + a_1 F(\xi)$ and linear ansatz $u(\xi) = a_1 F(\xi)$.
2. **Applications to Nonlinear Conformable Fractional PDEs (Section 3, Examples 1--6)**:
   - **Example 1**: Space--time fractional KdV--Burgers equation and its three traveling-wave solutions $u_1, u_2, u_3$ (with the corrected leading coefficient $-12\nu/\lambda$ in $u_1$).
   - **Example 2**: Time-fractional Fisher equation and all six traveling-wave solutions $u_1, \dots, u_6$ across both parameter branches $(a, \omega) = (1, 5)$ and $(a, \omega) = (-1, -5)$.
   - **Example 3**: Time-fractional RLW--Burgers equation, its traveling-wave ODE, and solutions $u_1, u_2, u_3$ (proved for the conformable dispersion operator $s D_t^\alpha u_{xx}$ for all $\alpha \neq 0$, and for the classical mixed derivative $s u_{xxt}$ at $\alpha = 1$, with the corrected leading coefficient $-12s\omega/q$ in $u_1$).
   - **Example 4**: Time-fractional Cahn--Allen equation and all four traveling-wave solutions $u_1, \dots, u_4$ across both sign branches $(a, \omega) = (\pm \sqrt{2}/2, \mp 3\sqrt{2}/2)$.
   - **Example 5**: Space--time fractional mKdV--Burgers equation and all six traveling-wave solutions $u_1, \dots, u_6$ (with the corrected side condition $s\lambda > 0$ for $u_6$).
   - **Example 6**: Space--time fractional telegraph equation and all twelve traveling-wave solutions $u_1, \dots, u_{12}$ across both wave-speed branches $\omega = \pm 3\sqrt{\mu/(9\mu - 2)}$ (with the corrected half-argument $\eta^\pm / 2$ in $u_3, u_4, u_9, u_{10}$).

Five minor formula discrepancies in Section 3 of the preprint are documented in [Formalization Notes](#formalization-notes), proved false on concrete non-degenerate parameters in `ErrataCounterexamples.lean`, and repaired in the main solution theorems.

## Module Map

- [`Papers/arxiv_2011_05635.lean`](Papers/arxiv_2011_05635/): root export module.
- [`Papers/arxiv_2011_05635/AuxiliaryMethod.lean`](Papers/arxiv_2011_05635/AuxiliaryMethod.lean): conformable derivative rules (`eq1:2`--`eq1:6`), traveling-wave coordinate (`eq2:2`), auxiliary ODEs (`eq2:5`, `eq2:8`), all nine explicit auxiliary solutions (`eq2:6`, `eq2:9`), and Step 3 algebraic coefficient reductions.
- [`Papers/arxiv_2011_05635/WeierstrassExamples.lean`](Papers/arxiv_2011_05635/WeierstrassExamples.lean): Examples 1, 2, and 3 (fractional KdV--Burgers, Fisher, and RLW--Burgers equations and solutions).
- [`Papers/arxiv_2011_05635/JacobiExamples.lean`](Papers/arxiv_2011_05635/JacobiExamples.lean): Examples 4, 5, and 6 (fractional Cahn--Allen, mKdV--Burgers, and telegraph equations and solutions).
- [`Papers/arxiv_2011_05635/ErrataCounterexamples.lean`](Papers/arxiv_2011_05635/ErrataCounterexamples.lean): compiling counterexamples for the five source discrepancies and joint non-vacuity witnesses across Examples 1--6.
- [Formalization Notes](#formalization-notes): formalization notes and counterexample references for statement discrepancies in `arXiv:2011.05635`.

## Formalization Notes

This file records mathematical discrepancies between printed formulas in the source preprint *Exponential--Weierstrass type, exponential--Jacobi type and solitary type solutions to some conformable fractional equations* (`arXiv:2011.05635`, `main.tex`) and the exact symbolic derivations required for the solutions to satisfy their respective equations. Each discrepancy is accompanied by a compiling counterexample in `Papers/arxiv_2011_05635/ErrataCounterexamples.lean` and a sharp repaired theorem.

1. **Missing factor $\nu$ in the exponential--Weierstrass solution $u_1(x, t)$ of Example 1 (, `main.tex` line 233)**:
   - **Printed claim**: From $a_1 = -2b\nu/\lambda$ (`eq3:3`) and $F_1(\xi) = (6/b) e^{2a\xi} \wp(e^{a\xi}/a + c_1, 0, g_3)$ (`eq2:6`), the product $a_1 F_1(\xi)$ has leading coefficient $-12\nu/\lambda$, whereas line 233 prints $-12/\lambda$.
   - **Counterexample & repair**: `kdvBurgersSol₁_printed_counterexample` shows that for $(\alpha, \beta, \lambda, \mu, \nu, \omega, c_1, g_3) = (1/2, 1/2, 1, -5, 2, -1, 5/2, g_3^{\mathrm{eq}})$ at $(x, t) = (1/4, 1/4)$ (where the argument of $\wp$ is the pole-free half-period $1/2$), the printed formula `kdvBurgersSol₁Printed` does not solve the space--time fractional KdV--Burgers equation (`eq3:1`). Theorem `kdvBurgersSol₁_solves` proves the repaired formula with leading coefficient $-12\nu/\lambda$.

2. **Classical mixed derivative $s u_{xxt}$ versus reduced ODE term $\omega s u'''$ in Example 3 (, --, `main.tex` lines 297 and 304)**:
   - **Printed claim**: The PDE (`eq3:8`) writes the classical mixed derivative $s u_{xxt}$, while the traveling-wave ODE (`eq3:9`) writes $\omega s u'''$. For $u(x, t) = U(x + \omega t^\alpha/\alpha)$ with $t > 0$, the chain rule gives $\partial_t(\partial_x^2 u)(x, t) = \omega t^{\alpha - 1} U'''(\xi)$, whereas the conformable mixed derivative satisfies $D_t^\alpha(\partial_x^2 u)(x, t) = \omega U'''(\xi)$; the two agree for $0 < \alpha < 1$ only at $t = 1$ (or identically when $\alpha = 1$).
   - **Counterexample & repair**: `rlwBurgers_classical_vs_conformable_counterexample` shows that `rlwBurgersSol₂` satisfies `RLWBurgersConformablePDE` (with $s D_t^\alpha u_{xx}$) at $(\alpha, p, q, r, s, \omega) = (1/2, 0, 1, 5, 1, -1)$ and $(x, t) = (4, 4)$, yet fails `RLWBurgersClassicalPDE` (`eq3:8`) at the same point. Theorems `rlwBurgersSol₁_solves`--`rlwBurgersSol₃_solves` establish the solutions for `RLWBurgersConformablePDE` for all $\alpha \neq 0$, and `rlwBurgersSol₂_solves_classical_one` establishes the classical-dispersion PDE at $\alpha = 1$.

3. **Missing factor $s\omega$ in the exponential--Weierstrass solution $u_1(x, t)$ of Example 3 (, `main.tex` line 328)**:
   - **Printed claim**: From $a_1 = -2bs\omega/q$ (`eq3:10`) and $F_1(\xi) = (6/b) e^{2a\xi} \wp(e^{a\xi}/a + c_1, 0, g_3)$ (`eq2:6`), the product $a_1 F_1(\xi)$ has leading coefficient $-12s\omega/q$, whereas line 328 prints $-12/q$.
   - **Counterexample & repair**: `rlwBurgersSol₁_printed_counterexample` shows that `rlwBurgersSol₁Printed` fails `RLWBurgersConformablePDE` (and `RLWBurgersODE` (`eq3:9`)) at $(\alpha, p, q, r, s, \omega, c_1, g_3) = (1/2, -2, 1, 5, 2, -1, 5/2, g_3^{\mathrm{eq}})$ and $(x, t) = (4, 4)$. Theorem `rlwBurgersSol₁_solves` proves the repaired formula with leading coefficient $-12s\omega/q$.

4. **Reversed sign condition $s\lambda < 0$ in $u_6(x, t)$ of Example 5 (, `main.tex` line 432)**:
   - **Printed claim**: For $c = -2$, (`eq3:16`) gives $a_1 = \pm\sqrt{6s/\lambda}$, which requires $s\lambda > 0$ (as correctly stated for $u_5$ on line 430). Line 432 prints $s\lambda < 0$ at the end of $u_6(x, t)$, under which $3s/\lambda < 0$ and $6s/\lambda < 0$ make $\sqrt{3s/\lambda}$ and $\sqrt{6s/\lambda}$ non-real.
   - **Counterexample & repair**: `mkdvBurgersSol₆_printed_sign_obstruction` proves that $s\lambda < 0$ implies $3s/\lambda < 0$ and $6s/\lambda < 0$ (so neither admits a real square root) and forces the $c = -2$ amplitude equation (`main.tex` line 399) to have no nonzero real solution. Theorem `mkdvBurgersSol₆_repaired_nontrivial_witness` shows that under the repaired condition $s\lambda > 0$, $3s/\lambda > 0$, a nonzero real amplitude exists, and `mkdvBurgersSol₆` produces a nonzero solution; Theorem `mkdvBurgersSol₆_solves` proves the full solution theorem under $s\lambda > 0$.

5. **Omitted factor $1/2$ inside $\tanh$ and $\coth$ in $u_3, u_4, u_9, u_{10}$ of Example 6 (, `main.tex` lines 480, 482, 504, 506)**:
   - **Printed claim**: In (`eq2:9`), the solitary-wave solutions contain $\tanh(a\xi/2)$ and $\coth(a\xi/2)$. With $\eta^+ = a\xi$ (for `eq3:19`) and $\eta^- = -a\xi$ (for `eq3:20`), $(a/2)\xi$ equals $\eta^+/2$ and $-\eta^-/2$, respectively; lines 480, 482, 504, and 506 omit the factor $1/2$ and print $\tanh\eta^\pm$ and $\coth\eta^\pm$.
   - **Counterexample & repair**: `telegraphSol₉_printed_counterexample` shows that at $(\alpha, \mu, \nu, \varepsilon) = (1, -2/7, 2/7, 1)$ and $(x, t) = (3/4, 1)$, the printed formula `telegraphSol₉Printed` fails the space--time fractional telegraph equation (`eq3:17`), whereas the repaired solution `telegraphSol₉` with $\tanh(\eta^-/2)$ satisfies (`eq3:17`). Theorems `telegraphSol₃_solves`, `telegraphSol₄_solves`, `telegraphSol₉_solves`, and `telegraphSol₁₀_solves` prove the repaired formulas.
