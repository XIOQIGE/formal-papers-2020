# Boundedness of Weighted Multilinear $p$-Adic Hardy Operator on Herz Type Spaces

## Formalization Notes

The notes below record six statement discrepancies identified in the compiled LaTeX source of Amjad Hussain and Naqash Sarfraz, *Boundedness of weighted multilinear $p$-adic Hardy operator on Herz type spaces*, `arXiv:2003.02009v1` (`main.tex`, lines 1–327), together with the corresponding compiling counterexamples in `Papers/arxiv_2003_02009/ConcreteExamples.lean` and the repaired formal statements.

### Note

1. **Dual weighted multilinear $p$-adic Hardy operator formula (`main.tex`, Section 1, lines 79–80)**
   - **Printed statement**: Line 80 writes $H^{p, m}_\psi$ on the left-hand side of the display for $H^{p, m, *}_\psi$, prints $x$ in the $m$-th factor, and writes $f_i(\mathbf{x} / |\mathbf{t}_i|_p)$ (dividing the vector $\mathbf{x} \in \mathbb{Q}_p^n$ by the real norm $|\mathbf{t}_i|_p$ rather than by the $p$-adic scalar $t_i \in \mathbb{Z}_p^*$).
   - **Note**: Interpreting the real number $|t|_p = p^{-1}$ at $t = p \in \mathbb{Z}_p^*$ as an element of $\mathbb{Q}_p$ gives $|(p^{-1})^{-1} \mathbf{x}|_p = p^{-1} |\mathbf{x}|_p$, whereas the true dual scaling $|t^{-1} \mathbf{x}|_p = p |\mathbf{x}|_p$ inverts the norm; moreover, dilation by $t_i^{-1}$ only matches the Jacobian factor $|t_i|_p^{-n}$ and the dual exponents in Theorems 2.2 and 3.2.
   - **Counterexample and formalization**: `Papers.arxiv_2003_02009.counterexample_dual_scalar_norm_division` in `ConcreteExamples.lean` exhibits $t = p \in \mathbb{Z}_p^*$ and $\mathbf{x} = (1, 1) \in \mathbb{Q}_p^2$ with $|t^{-1}\mathbf{x}|_p \ne |(|t|_p)^{-1}\mathbf{x}|_p$. The formalization defines `padicMultilinearHardyDual` and `padicMultilinearHardyDualENorm` in `Operators.lean` using $f_i(t_i^{-1} \mathbf{x}) |t_i|_p^{-n}$.

2. **Ambient function class in Definition 1.1 (`main.tex`, Section 1, line 85)**
   - **Printed statement**: $\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$ is written as $\{f \in L^q(\mathbb{Q}_p^n) : \|f\|_{\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)} < \infty\}$.
   - **Note**: Requiring global $L^q(\mathbb{Q}_p^n)$ integrability excludes standard homogeneous Herz functions when $\alpha \ne 0$, including the radial power test functions used in the necessity proofs of Theorems 2.1 and 2.2 (lines 133–138). The standard ambient condition (as in Definition 1.2 on line 88) is $f \in L^q_{\mathrm{loc}}(\mathbb{Q}_p^n \setminus \{0\})$.
   - **Counterexample and formalization**: `Papers.arxiv_2003_02009.counterexample_def11_not_in_global_Lp` in `ConcreteExamples.lean` proves that $f(\mathbf{x}) = \mathbf{1}_{|\mathbf{x}|_p \ge 1} |\mathbf{x}|_p^{-1/4}$ lies in $\dot{K}^{-1, 2}_2(\mathbb{Q}_p^2)$ (`MemPadicHomHerz`) while $\|f\|_{L^2(\mathbb{Q}_p^2)} = \infty$. `MemPadicHomHerz` and `PadicHomHerzSpace` in `HerzSpaces.lean` and `HerzBanach.lean` use $L^q_{\mathrm{loc}}(\mathbb{Q}_p^n \setminus \{0\})$.

3. **Outer exponent in Definition 1.1 (`main.tex`, Section 1, line 86)**
   - **Printed statement**: The homogeneous Herz norm is printed as $\big(\sum_{k=-\infty}^{\infty} p^{k\alpha r} \|f \chi_k\|_{L^q(\mathbb{Q}_p^n)}^r\big)^{1/q}$ with outer exponent $1/q$ instead of $1/r$.
   - **Note**: Whenever $r \ne q$, raising an $\ell^r$-sum of $r$-th powers to $1/q$ fails positive homogeneity $\|c f\| = |c| \|f\|$ (unlike Definition 1.2 on line 89 and the proof computations on lines 118, 122–125, and 146–150, which all use $1/r$).
   - **Counterexample and formalization**: `Papers.arxiv_2003_02009.counterexample_def11_outer_exponent_not_homogeneous` in `ConcreteExamples.lean` shows that for $r = 2$, $q = 4$, and $f = \mathbf{1}_{S_0}$, the printed formula fails homogeneity under scaling by $2$. `padicHomHerzENorm` in `HerzSpaces.lean` uses the outer exponent $1/r$.

4. **Inner summation range in Definition 1.2 (`main.tex`, Section 1, line 89)**
   - **Printed statement**: $\|f\|_{M\dot{K}^{\alpha, \lambda}_{r, q}(\mathbb{Q}_p^n)} = \sup_{k_0 \in \mathbb{Z}} p^{-k_0 \lambda} \big(\sum_{k=-\infty}^{\infty} p^{k\alpha r} \|f \chi_k\|_{L^q(\mathbb{Q}_p^n)}^r\big)^{1/r}$, summing over all $k \in \mathbb{Z}$ rather than $k \le k_0$.
   - **Note**: Because the inner sum does not depend on $k_0$, taking $\sup_{k_0 \in \mathbb{Z}} p^{-k_0 \lambda}$ as $k_0 \to -\infty$ yields $\infty$ for every $\lambda > 0$ and every function not vanishing a.e., collapsing the space to $\{0\}$ (and contradicting line 91 at $\lambda = 0$ unless $k \le k_0$, as well as line 197 of the proof which writes $\sum_{k=-\infty}^{k_0}$).
   - **Counterexample and formalization**: `Papers.arxiv_2003_02009.counterexample_def12_full_sum_collapses_to_zero` in `ConcreteExamples.lean` proves that the printed expression equals $\infty$ whenever $\lambda > 0$ and $f$ is not a.e. zero. `padicMorreyHerzENorm` in `HerzSpaces.lean` sums over $\{k \in \mathbb{Z} : k \le k_0\}$.

5. **Operator symbol in the converse of Theorem 2.2 (`main.tex`, Section 2, line 102)**
   - **Printed statement**: The converse of Theorem 2.2 states: *"Conversely, if $q_1, q_2, \dots, q_m = m q$, $p_1, p_2, \dots, p_m = m p$ and $H^{p, m}_\psi$ is bounded from $\dot{K}^{\alpha_1, p_1}_{q_1}(\mathbb{Q}_p^n) \times \dots \times \dot{K}^{\alpha_m, p_m}_{q_m}(\mathbb{Q}_p^n)$ to $\dot{K}^{\alpha, p}_q(\mathbb{Q}_p^n)$ then (2.3) holds."*
   - **Note**: Boundedness of the primal operator $H^{p, m}_\psi$ is governed by the primal weight integral (2.1), which does not imply convergence of the dual weight integral (2.3); the converse hypothesis applies to the dual operator $H^{p, m, *}_\psi$.
   - **Counterexample and formalization**: `Papers.arxiv_2003_02009.counterexample_theorem22_converse_primal_vs_dual` in `ConcreteExamples.lean` shows that for $n = m = 2$, $P_0 = Q_0 = 2$, $P_i = Q_i = 4$, $\alpha = (-1/2, -1/2)$, $\alpha_0 = -1$, and $\psi \equiv 1$, the primal weight equals $1 < \infty$ (so $H^{p, 2}_\psi$ is bounded) whereas the dual weight (2.3) equals $\infty$. `padicMultilinearHardyDualHomWeight_le_of_enorm_bound` and `padicMultilinearHardyDual_hom_bounded_iff` in `HerzBoundedness.lean` formalize the converse for $H^{p, m, *}_\psi$.

6. **Operator symbol and exponent misprint in Theorem 3.2 (`main.tex`, Section 3, lines 185–188)**
   - **Printed statement**: Theorem 3.2 prints $H^{p, m}_\psi$ instead of $H^{p, m, *}_\psi$ in both the boundedness/norm-equality statement (lines 185 & 188) and the converse hypothesis (line 187), and omits the numerator `1` in `n(1-/q_1)` (lines 186 & 188).
   - **Note**: Boundedness and the operator norm of $H^{p, m}_\psi$ on Morrey-Herz spaces are determined by (3.1), not (3.3); neither direction of Theorem 3.2 holds for $H^{p, m}_\psi$.
   - **Counterexample and formalization**: `Papers.arxiv_2003_02009.counterexample_theorem32_primal_vs_dual` in `ConcreteExamples.lean` exhibits both failure directions at $n = m = 2$, $P_0 = Q_0 = 2$, $P_i = Q_i = 4$, $\lambda_0 = 1$, $\lambda_i = 1/2$, $\psi \equiv 1$: at $\alpha = (2, 2)$ the dual weight (3.3) equals $1$ while the primal weight (3.1) is $\infty$, and at $\alpha = (0, 0)$ the primal weight equals $1$ while the dual weight is $\infty$. `MorreyHerzBoundedness.lean` formalizes Theorem 3.2 for $H^{p, m, *}_\psi$ with the corrected exponent $\alpha_i - \lambda_i - n(1 - 1/q_i)$.

### Additional Proof-Line Notes

- Intermediate display lines in the preprint contain minor typographical slips that do not affect the formal proofs: line 156 prints $\alpha_1$ in place of $\alpha = \alpha_1 + \alpha_2$, lines 247–249 print $p^{\lambda_1 p^1}$ and $p^{\lambda_2 p^2}$ in place of $p^{\lambda_1 p_1}$ and $p^{\lambda_2 p_2}$, and line 279 prints $p^{-(\alpha_2 - \lambda_2 k p)}$ in place of $p^{-k(\alpha_2 - \lambda_2)p}$.
- In Theorems 3.1 and 3.2, the necessity and exact operator norm proofs in `MorreyHerzBoundedness.lean` hold for any $\alpha_1, \dots, \alpha_m \in \mathbb{R}$ satisfying $\sum_{i=1}^m \alpha_i = \alpha_0$, without requiring the extra symmetry assumption $\alpha_i = \alpha_0 / m$ or splitting into cases according to whether $\alpha_i = \lambda_i$.

## Source & Attribution

- **Title**: *Boundedness of weighted multilinear $p$-adic Hardy operator on Herz type spaces*
- **Author(s)**: Amjad Hussain, Naqash Sarfraz
- **Copyright**: Copyright © 2020 Amjad Hussain, Naqash Sarfraz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.02009 (`arXiv:2003.02009v1`); arXiv math.CA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) all $p$-adic definitions, function spaces, coincidence identities, sufficient and necessary boundedness conditions, and exact Banach operator norms in:

- Amjad Hussain and Naqash Sarfraz, *Boundedness of weighted multilinear $p$-adic Hardy operator on Herz type spaces*, `arXiv:2003.02009v1` (submitted `2020-03-04`, compiled source `main.tex`, lines 1–327 up to `\end{document}`).

Specifically, the formalization covers:

1. **Section 1 (Preliminaries & Function Spaces)**: Normalized additive Haar measures on $\mathbb{Q}_p$ and $\mathbb{Q}_p^n$, the ultrametric inequality (Eq. (1.4)), $p$-adic balls $B_\gamma(\mathbf{a})$ and spheres $S_\gamma(\mathbf{a})$ with exact Haar measures $p^{n\gamma}$ and $p^{n\gamma}(1 - p^{-n})$, punctured unit balls $\mathbb{Z}_p^*$ and $(\mathbb{Z}_p^*)^m$, scalar dilation change-of-variables formulas, homogeneous $p$-adic Herz spaces $\dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$ (Definition 1.1) and Morrey-Herz spaces $M\dot{K}^{\alpha, \lambda}_{r, q}(\mathbb{Q}_p^n)$ (Definition 1.2) realized as Banach spaces modulo `padicVecHaar`-a.e. equality, and the coincidence identities $\dot{K}^{0, q}_q(\mathbb{Q}_p^n) = L^q(\mathbb{Q}_p^n)$, $\dot{K}^{\alpha/q, q}_q(\mathbb{Q}_p^n) = L^q(|\mathbf{x}|_p^\alpha)$, and $M\dot{K}^{\alpha, 0}_{r, q}(\mathbb{Q}_p^n) = \dot{K}^{\alpha, r}_q(\mathbb{Q}_p^n)$.
2. **Section 2 (Boundedness on Homogeneous $p$-Adic Herz Spaces)**: Complete necessity and sufficiency characterizations and exact `ContinuousMultilinearMap` operator norm formulas for the weighted multilinear $p$-adic Hardy operator $H^{p, m}_\psi$ (Theorem 2.1, Eqs. (2.1)–(2.2)) and its dual operator $H^{p, m, *}_\psi$ (Theorem 2.2, Eqs. (2.3)–(2.4)) on $\prod_{i=1}^m \dot{K}^{\alpha_i, P_i}_{Q_i}(\mathbb{Q}_p^n) \to \dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$, together with their $m = 1$ linear specializations.
3. **Section 3 (Boundedness on Homogeneous $p$-Adic Morrey-Herz Spaces)**: Complete necessity and sufficiency characterizations and exact `ContinuousMultilinearMap` operator norm formulas for $H^{p, m}_\psi$ (Theorem 3.1, Eqs. (3.1)–(3.2)) and $H^{p, m, *}_\psi$ (Theorem 3.2, Eqs. (3.3)–(3.4)) on $\prod_{i=1}^m M\dot{K}^{\alpha_i, \lambda_i}_{P_i, Q_i}(\mathbb{Q}_p^n) \to M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$, together with their $m = 1$ linear specializations.

Historical introductory formulas over $\mathbb{R}$ and $\mathbb{R}^n$ (Eqs. (1.1)–(1.3) in Section 1) serve only as background motivation in the preprint and are not formalized.

## Module Map

- `Papers/arxiv_2003_02009/Basic.lean`: Normalized Haar measures on $\mathbb{Q}_p$ and $\mathbb{Q}_p^n$, ultrametric inequality, balls, spheres, Haar volumes, $\mathbb{Z}_p^*$, and dilation change-of-variables formulas.
- `Papers/arxiv_2003_02009/HerzSpaces.lean`: Clopenness of $p$-adic balls and spheres, $L^q_{\mathrm{loc}}(\mathbb{Q}_p^n \setminus \{0\})$ characterization, extended Herz and Morrey-Herz norms, Minkowski triangle inequalities, and coincidence identities.
- `Papers/arxiv_2003_02009/HerzBanach.lean`: Banach spaces `PadicHomHerzSpace` and `PadicMorreyHerzSpace` and the isometric linear equivalence `padicMorreyHerzZeroLamEquiv`.
- `Papers/arxiv_2003_02009/Operators.lean`: Definitions and measurability/linearity/sphere-wise Minkowski–Hölder–scaling estimates for $H^{p, m}_\psi$, $H^{p, m, *}_\psi$, $H^p_\psi$, and $H^p$.
- `Papers/arxiv_2003_02009/ContinuousOperators.lean`: Sharp weight integrals (Eqs. (2.1), (2.3), (3.1), and (3.3)) and global Herz and Morrey-Herz norm upper bounds.
- `Papers/arxiv_2003_02009/BanachOperators.lean`: `ContinuousMultilinearMap ℝ` operator constructions and sharp operator norm upper bounds.
- `Papers/arxiv_2003_02009/RadialTestFunctions.lean`: Radial power test functions (`padicPowerFn`, `padicPowerTail`, `padicPowerHead`) and exact sphere, Herz, and Morrey-Herz geometric norms.
- `Papers/arxiv_2003_02009/TruncatedBoxes.lean`: Inner-truncated product boxes `padicUnitsBox`, bounded weight truncations `padicTruncWeight`, monotone exhaustion, and homogeneous Herz lower bounds.
- `Papers/arxiv_2003_02009/TruncatedWeights.lean`: Morrey-Herz truncated-weight lower bounds and full-weight operator comparisons.
- `Papers/arxiv_2003_02009/HerzBoundedness.lean`: Theorems 2.1 and 2.2 necessity proofs, exact operator norms, characterizations, and $m = 1$ specializations.
- `Papers/arxiv_2003_02009/MorreyHerzBoundedness.lean`: Theorems 3.1 and 3.2 necessity proofs, exact operator norms, characterizations, and $m = 1$ specializations.
- `Papers/arxiv_2003_02009/ConcreteExamples.lean`: Joint intended-domain non-vacuity witnesses for Theorems 2.1, 2.2, 3.1, and 3.2 and compiling counterexamples for the source preprint discrepancies.
