# Formalization of `arXiv:2011.01471v1`

## Source & Attribution

- **Title**: *New multi-hump exact solitons of a coupled Korteweg-de-Vries system with conformable derivative describing shallow water waves via RCAM*
- **Author(s)**: Prakash Kumar Das
- **Copyright**: Copyright © 2020 Prakash Kumar Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.01471 (`arXiv:2011.01471v1`); DOI: https://doi.org/10.1088/1402-4896/abb738; Physica Scripta 95, 105212 (2020) (Rank #164)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, proofs, modified Rapidly Convergent Approximation Method (RCAM), exact multi-hump soliton solutions, and boundedness theorems of `arXiv:2011.01471v1` (`FcKdV_IOP.tex`). All Lean 4 declarations are self-contained inside `namespace Papers.arxiv_2011_01471`, reuse canonical Khalil conformable derivative carriers from `PaperLib`, contain zero `sorry`s, and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All compiled claims—covering Section 2, Section 3, Section 4, and Theorems 5.1 and 5.2 (including Tables 1–2 parameter non-vacuity and homoclinic exponential tail decay)—are verified as stated, with one minor sign discrepancy in Section 2 Item 5 (`FcKdV_IOP.tex:157`) resolved by counterexample and sharp repair under `## Formalization Notes` below. Numerical figure plots (`fig1`, `fig2`) and Mathematica/Maple symbolic-computation remarks are out of formal scope and replaced by explicit algebraic/analytic proofs.

## Formalization Notes

1. **Conformable quotient rule sign (`FcKdV_IOP.tex:157`, Section 2, Item 5, `arXiv:2011.01471v1`)**: Under $0 < \alpha \le 1$ and $\alpha$-differentiability of $f, g$ at $t > 0$ (with $g(t) \neq 0$), the source prints
   $$T_{\alpha}\!\left(\frac{f}{g}\right) = \frac{g\,T_{\alpha}(f) + f\,T_{\alpha}(g)}{g^2}$$
   with a $+$ sign instead of a $-$ sign in the numerator. `Papers.arxiv_2011_01471.conformableDeriv_div_paper_erratum` in [`ConformableProperties.lean`](Papers/arxiv_2011_01471/ConformableProperties.lean) establishes under all standing hypotheses ($0 < \alpha \le 1$, $t = 1 > 0$, $f = g = \mathrm{id}$, both $\alpha$-differentiable with $g(1) = 1 \neq 0$) that
   $$T_\alpha(f / g)(1) = 0 \neq 2 = \frac{g(1)\,T_\alpha(f)(1) + f(1)\,T_\alpha(g)(1)}{g(1)^2},$$
   and `Papers.arxiv_2011_01471.conformableDeriv_div_repair` proves the repaired quotient rule with $g(t)\,T_\alpha(f)(t) - f(t)\,T_\alpha(g)(t)$ in the numerator. Sections 4 and 5 of `arXiv:2011.01471v1` do not rely on Item 5's printed sign; all downstream reductions, RCAM iterates, exact solutions, and boundedness theorems hold unconditionally.

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`../arxiv-2011.01471.lean`](Papers/arxiv_2011_01471/) | Barrel export importing all six modules below. |
| [`Defs.lean`](Papers/arxiv_2011_01471/Defs.lean) | Conformable derivative at `0`, coupled conformable KdV PDE, classical Hirota–Satsuma PDE, traveling-wave coordinate, reduced ODE and wave parameters, RCAM operators (–), Adomian polynomials, generating functions (–), exact solutions (–), and the 12 parameter regimes (`ODEBoundedCondition`, `PDEBoundedCondition`). |
| [`ConformableProperties.lean`](Papers/arxiv_2011_01471/ConformableProperties.lean) | Definition 2.1 uniqueness/evaluation and $\sqrt{\cdot}$ witness; Section 2 Properties 1–6, Property 5 counterexample (`conformableDeriv_div_paper_erratum`) and sharp repair (`conformableDeriv_div_repair`); Theorem 2.2 Chain Rule; $\alpha = \beta = 1$ Hirota–Satsuma limit; arbitrary-order space/time traveling-wave derivative rules and full PDE↔ODE equivalence (`solvesCoupledConformableKdVAt_travelingWave_iff`). |
| [`ModifiedRCAM.lean`](Papers/arxiv_2011_01471/ModifiedRCAM.lean) | Section 3 exponential matrix operator factorization (`rcamScalarOp_eq`, `rcamOp_eq`), triple-integral right/left inverses (`rcamScalarOp_rcamScalarInv`, `rcamScalarInv_rcamScalarOp`, `rcam_integral_equation`), Adomian polynomial Cauchy product (`adomianPoly_mul`), and localized boundary-condition Cases I–III at $-\infty$ and $+\infty$ (–). |
| [`RCAMIterates.lean`](Papers/arxiv_2011_01471/RCAMIterates.lean) | Section 4 explicit RCAM iterates `rcamU0`..`rcamU3` and `rcamV0`..`rcamV3`, verification of all six RCAM recurrence equations (`rcam_step_U1`..`rcam_step_V3`), $-\infty$ decay, exact Adomian/Taylor expansion match of `genU`, `genV` through order 3 (`adomianPoly_genU_zero`..`three`, `adomianPoly_genV_zero`..`three`), and $\epsilon = 1$ recovery (`genQ_one_eq_solQ`, `genU_one_eq_solU`, `genV_one_eq_solV`). |
| [`Boundedness.lean`](Papers/arxiv_2011_01471/Boundedness.lean) | Section 5 sign and exponential lower bound for `solQ` across Cases I–III (`abs_solQ_ge_sum_exps`), continuity, two-sided homoclinic exponential tail decay (`solU_exp_decay_of_odeBoundedCondition`, `solV_exp_decay_of_odeBoundedCondition`), zero limits at $\pm\infty$, boundedness on $\mathbb{R}$ (Theorem 5.1) and $\mathbb{R} \times \mathbb{R}$ (Theorem 5.2), radical regime equivalences, and Table 1–2 non-vacuity witnesses. |
| [`ExactSolution.lean`](Papers/arxiv_2011_01471/ExactSolution.lean) | Hirota bilinear representation (`solUNum_eq_hirota`), abstract bilinear ODE criteria (`hirota_first_integral_eq`, `hirota_first_ode_of_bilinear`, `hirota_second_ode_eq`), bilinear identities for `solQ` and `solVNum`, exact ODE/PDE solution theorems (`solvesReducedKdVODEAt_solU_solV`, `solvesCoupledConformableKdVAt_solUWave_solVWave`), and packaged headline theorems `theorem_5_1`, `theorem_5_2`, and `theorem_5_2_classical`. |
