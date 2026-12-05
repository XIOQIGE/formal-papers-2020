# Formalization of *An ${}^{\ast}\mathbb{R}$-Based Perspective on Solving Ordinary Differential Equations* (`arXiv:2006.08395v2`)

This directory contains a Lean 4 formalization of Marcus Weber's preprint *"An
${}^{\ast}\mathbb{R}$-based perspective on solving ordinary differential equations"*,
`arXiv:2006.08395v2` (a conceptual and mathematical revision of `v1`, *"A novel \*R-based
perspective on solving ordinary differential equations"*). Every theorem, proposition, definition,
and concrete example in the compiled LaTeX source (`mycitations.tex`) is formalized in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero
imported megatheorems.

## Source & Attribution

- **Title**: *An ${}^{\ast}\mathbb{R}$-based perspective on solving ordinary differential equations* (`arXiv:2006.08395v2`; originally submitted in `v1` as *A novel \*R-based perspective on solving ordinary differential equations*)
- **Author(s)**: Marcus Weber
- **Copyright**: Copyright © 2020 Marcus Weber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.08395 (`arXiv:2006.08395v2`); arXiv math.CA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record minor statement discrepancies encountered while formalizing the compiled LaTeX
source `mycitations.tex` of Marcus Weber, *"An ${}^{\ast}\mathbb{R}$-based perspective on solving
ordinary differential equations"*, `arXiv:2006.08395v2` (a revision of `v1`, *"A novel \*R-based
perspective on solving ordinary differential equations"*, `arXiv:2006.08395`). Every item below
refers to compiled text prior to `\end{document}` in `mycitations.tex` and is accompanied in
`Papers/arxiv_2006_08395/` by both a compiling counterexample satisfying all standing assumptions of
the paper and the corresponding amended statement proved under standard Lean axioms.

---

### 1. Theorem 1(iv), Second Claim (`mycitations.tex`, Section 2, line 171, `arXiv:2006.08395v2`)

- **Source statement**: Theorem 1(iv) asserts: *"Every hyper-solution of $F$ is also a hyper Taylor
  approximation. Every hyper Taylor approximation is also a hyper local approximation."*
- **Note**: Definition 2 (`mycitations.tex`, lines 157–159) defines a hyper Taylor
  approximation of $F$ via $F(f', f, x) = r x^n + \alpha \cdot G(x, \alpha)$ with $G \in
  \mathbb{C}[X, Y]$, $n \in \mathbb{N}_{>0}$, $r \in \mathbb{C}$, and $\deg_X(G) < n$, permitting
  $r = 0$ (which is required by the first sentence of Theorem 1(iv) so that exact hyper-solutions of
  $F$ in $\mathbb{C}$ qualify as hyper Taylor approximations). Definition 3 (`mycitations.tex`,
  lines 160–162) defines a hyper local approximation via $F(f', f, x) = P(x) + \alpha \cdot
  G(x, \alpha)$ where $P \in \mathbb{C}[X]$ has no constant term and $\deg_X(G) < \deg(P)$. Because
  every nonzero infinitesimal $\alpha \in {}^{\ast}\mathbb{R}_i[\mathrm{i}]$ is transcendental over
  $\mathbb{C}$, the polynomials $(P, G)$ in $F(f', f, x) = P(x) + \alpha \cdot G(x, \alpha)$ are
  uniquely determined by $(F, f)$. When $r = 0$, uniqueness forces $P = 0$, for which
  $\deg_X(G) < \deg(P)$ cannot hold (`(0 : ℂ[X]).degree = ⊥`, and even `natDegree = 0` fails whenever
  $G \neq 0$). In particular, in Example 1 of Section 2 (`mycitations.tex`, lines 92–95),
  $F(Z, Y, X) = Z - 3 X^2$ and $f(X) = X^3$ yield $F(f'(x), f(x), x) = \alpha(3x + \alpha)$, so $f$
  is a hyper-solution of $F$ in $\mathbb{C}$ and a hyper Taylor approximation ($r = 0, n = 2$), but
  not a hyper local approximation.
- **Lean counterexamples**:
  - `Papers.arxiv_2006_08395.example1_isHyperTaylorApprox_and_not_isHyperLocalApprox` (for every
    nonzero infinitesimal $\alpha \in \mathbb{C}^*$) in
    `Papers/arxiv_2006_08395/HyperSolutions.lean`.
  - `Papers.arxiv_2006_08395.example1_epsilon_counterexample` (concrete specialization at
    $\alpha = (\varepsilon : \mathbb{C}^*)$) in `Papers/arxiv_2006_08395/HyperSolutions.lean`.
- **Amended statements**: Adding the non-degeneracy hypothesis $r \neq 0$ (equivalently,
  $\neg\,\text{IsHyperSolution } F\ \alpha\ (\text{Set.range Hypercomplex.ofComplex})\ f$, matching
  the explicit $r \neq 0$ hypothesis in Theorem 1(ii) on line 169), every hyper Taylor approximation
  is a hyper local approximation:
  - `Papers.arxiv_2006_08395.isHyperLocalApprox_of_monomial_ne_zero`
  - `Papers.arxiv_2006_08395.IsHyperTaylorApprox.isHyperLocalApprox_of_not_isHyperSolution`

---

### 2. Center-Shift Remark Before Definition 6 (`mycitations.tex`, Section 3, line 202, `arXiv:2006.08395v2`)

- **Source statement**: In motivating Definition 6, Section 3 (line 202) remarks: *"if a hyper
  Taylor approximation $f$ leads to the polynomial $F(f', f, x) = r x^n + \alpha G$, then a
  substitution of $x \to x + x_0$ in $F(f', f, x)$ turns a monomial $r x^n$ into a polynomial
  $r(x + x_0)^n$. A hyper Taylor approximation turns into a hyper local approximation. Only in the
  case of $r = 0$ this transformation is valid."*
- **Note**: While the conclusion that $x \mapsto x + x_0$ preserves hyper Taylor
  approximations only when $r = 0$ holds as stated, when $r \neq 0$ and $x_0 \neq 0$ the shifted
  standard-part polynomial $P_{x_0}(X) = r(X + x_0)^n$ has constant coefficient
  $P_{x_0}(0) = r x_0^n \neq 0$, so $f_0(X + x_0)$ does not satisfy Definition 3's vanishing
  constant-term condition ($P_{x_0}(0) = 0$) and is therefore not a hyper local approximation of
  $F_{x_0}$ either.
- **Lean 4 counterexample and formalization**:
  `Papers.arxiv_2006_08395.not_isHyperTaylorApprox_and_not_local_shiftOde_comp_add` in
  `Papers/arxiv_2006_08395/Transport.lean` (instantiated for example on `odeExp` and `expTaylor3`,
  where `isHyperTaylorApprox_odeExp_expTaylor3` and `not_isHyperSolution_odeExp_of_eval_zero_eq_one`
  hold at $x_0 = 1$).
- **Amended statements**: When $r = 0$ (exact hyper-solutions in $\mathbb{C}$), shifting
  $f_0(X) \mapsto f_0(X + x_0)$ preserves hyper-solutions and hence hyper Taylor approximations at
  every $x_0 \in \mathbb{C}$ (`Papers.arxiv_2006_08395.isHyperSolution_shiftOde_comp_add_iff` and
  `Papers.arxiv_2006_08395.IsHyperSolution.isHyperTaylorApprox_shiftOde_comp_add`), yielding the
  exact characterization `Papers.arxiv_2006_08395.isPolynomialLikeSolvable_iff`.

---

### 3. Good Example Transported Initial Value Typo (`mycitations.tex`, Section 4, lines 262 & 264, `arXiv:2006.08395v2`)

- **Source statement**: For the initial value problem $F = f' - 2x$ with initial condition
  $f(0) = 0$ (line 260), the third bullet (line 262) writes *"we need a polynomial $f_2$ with
  $f_2(-2) = 1$"* for $f_2(x) = (x + 2)^2 = x^2 + 4x + 4$, and line 264 writes *"The three
  polynomials satisfy the (transported) initial value condition $f(0) = 1$."*
- **Note**: Under Definition 8 (`mycitations.tex`, lines 252–254) applied to
  $\mathbb{P} = \{g \in \mathbb{C}[X] \mid g(0) = 0\}$, membership in $\mathbb{P}_t$ is
  $f_t(-t) = 0$ (in particular $f_2(-2) = 0$ at $t = 2$, matching $f_1(-1) = 0$ in the second bullet
  on line 261; the value $1$ is a typographical carryover from the $f(0) = 1$ Bad Example on
  lines 268–273). Indeed, $f_2(x) = (x + 2)^2$ evaluates at $-2$ to $(-2 + 2)^2 = 0 \neq 1$.
- **Lean verification**: `Papers.arxiv_2006_08395.goodExampleFamily_mem_shiftFeasibleSet` and
  `Papers.arxiv_2006_08395.goodExampleFamily_zero_one_two_props` in
  `Papers/arxiv_2006_08395/Transport.lean`.

---

### 4. Finiteness of Infinitesimal Root Sets $T_f(F)$ (`mycitations.tex`, Section 5, line 307, `arXiv:2006.08395v2`)

- **Source statement**: Section 5 (line 307) writes: *"If we insert one hyper-solution $f$ in
  $D = {}^{\ast}\mathbb{R}_i[\mathrm{i}]$, then the corresponding polynomial $F(f', f, x)$ only has
  a finite set of infinitesimal roots with $F(f'(\beta), f(\beta), \beta) = 0$ denoted as
  $T_f(F)$."*
- **Note**: For an exact polynomial solution whose difference-quotient residual vanishes
  identically as a polynomial in $x$ — for example $F(Z, Y, X) = Z - 1$ and $f(X) = X$, where
  $f'(x) = ((x + \alpha) - x)/\alpha = 1$ for every $x \in \mathbb{C}^*$ — $f$ is a hyper-solution
  of $F$ in ${}^{\ast}\mathbb{R}_i[\mathrm{i}]$, yet $F(f'(\beta), f(\beta), \beta) = 0$ holds for
  every infinitesimal $\beta$, so $T_f(F) = {}^{\ast}\mathbb{R}_i[\mathrm{i}]$ is infinite.
- **Lean counterexample**:
  `Papers.arxiv_2006_08395.infinite_infinitesimalZeroSet_varZ_sub_one_X` in
  `Papers/arxiv_2006_08395/AlgebraicRecipe.lean`.
- **Amended statements**: Whenever the bivariate residual polynomial `odeResidualPoly F f` (or
  equivalently `odeEvalPoly F α f` for nonzero infinitesimal $\alpha$) is nonzero, $T_f(F)$ is
  finite of cardinality at most $\deg_x F(f'(x), f(x), x)$
  (`Papers.arxiv_2006_08395.finite_infinitesimalZeroSet_of_odeResidualPoly_ne_zero` and
  `Papers.arxiv_2006_08395.finite_infinitesimalZeroSet_of_odeEvalPoly_ne_zero`). In particular, in
  the `insola` setting (`mycitations.tex`, lines 321–322) where $f$ is a hyper Taylor approximation
  with $r \neq 0$, non-vanishing holds automatically and $T_f(F)$ is unconditionally both nonempty
  and finite (`Papers.arxiv_2006_08395.IsHyperTaylorApprox.nonempty_and_finite_infinitesimalZeroSet`).

## Mathematical Scope and Carriers

- **Nonstandard fields and subrings**: The hyperreal field ${}^{\ast}\mathbb{R}$ is Mathlib's
  ultrapower `Hyperreal` (`ℝ*`), and its complexification ${}^{\ast}\mathbb{R}[\mathrm{i}]$ is
  `PaperLib.Hypercomplex` (`ℂ* = QuadraticAlgebra ℝ* (-1) 0`), equipped with the subring of finite
  elements ${}^{\ast}\mathbb{R}_f[\mathrm{i}]$ (`Hypercomplex.finiteSubring` /
  `Hypercomplex.IsFinite`), the ideal of infinitesimals ${}^{\ast}\mathbb{R}_i[\mathrm{i}]$
  (`Hypercomplex.infinitesimalIdeal` / `Hypercomplex.IsInfinitesimal`), infinite elements
  (`Hypercomplex.IsInfinite`), componentwise standard part (`Hypercomplex.stdPart : ℂ* → ℂ`), and
  algebraic closedness (`IsAlgClosed ℂ*`).
- **Polynomial differential equations and difference quotients**: First-order polynomial ordinary
  differential equations $F(Z, Y, X) \in \mathbb{C}[Z, Y, X]$ are modeled on
  `MvPolynomial (Fin 3) ℂ` (`varZ`, `varY`, `varX`), candidate recipes $f \in \mathbb{C}[X]$ on
  `Polynomial ℂ`, and bivariate residual cofactors $G \in \mathbb{C}[X, Y]$ on
  `MvPolynomial (Fin 2) ℂ`. All paper-specific definitions and theorems live in
  `namespace Papers.arxiv_2006_08395`.
- **Empirical plots and Appendix code**: Section 5 includes four numerical figures (Figures 1–4)
  and an Appendix MATLAB script illustrating `insola` at $\alpha^\ast = 10^{-3}, 10^{-4}, 10^{-5}$.
  Rather than hardcoding floating-point plot coordinates, `AlgebraicRecipe.lean` formalizes the
  exact algebraic objects computed by the script (`insolaPoly`, `insolaZeroSet`, `insolaPoly_zero`)
  and proves the underlying mathematical phenomena: nonemptiness and finiteness of root sets,
  ultrafilter convergence $t^\ast \to 0$ as $\alpha^\ast \to 0$, finite-root clustering of hyper
  local approximations near roots of $P(X) = F(f', f, X)|_{\alpha = 0}$, and the existence of both
  infinitesimal and spurious finite non-infinitesimal roots for cubic $\sin(x)$ approximations on
  $(f')^2 + f^2 - 1 = 0$.

## Section-to-Module Mapping

| Paper Section (`mycitations.tex`) | Module | Highlights |
|:--- |:--- |:--- |
| Section 1 (Introduction, Equation (1), Table 1) | `Papers/arxiv_2006_08395/HyperSolutions.lean` | Nonstandard continuity (`continuousAt_iff_mk_map_sub_pos`) and standard-part derivative characterization (`stdPart_hyperreal_diffQuot_of_hasDerivAt`, `hasDerivAt_iff_stdPart_diffQuot`). |
| Section 2 (What is a solution?, Equation (2), Examples 1–3, Definitions 1–3, Tables 2–3, Theorem 1(i)–(iv)) | `Papers/arxiv_2006_08395/HyperSolutions.lean` | Hypercomplex difference quotient `hyperDeriv`, formal decomposition `odeResidualPoly_eq`, transcendence uniqueness `eq_odeStdPartPoly_and_odeInfinitesimalPoly`, Definitions 1–3 (`IsHyperSolution`, `IsHyperTaylorApprox`, `IsHyperLocalApprox`), Theorem 1(i)–(iv), Examples 1–3, and all seven equations in Tables 2 and 3. |
| Section 3 (Transporting recipes, Equations (3)–(5), Definitions 4–7, Examples 4–6) | `Papers/arxiv_2006_08395/Transport.lean` | Shifted ODEs `shiftOde` (Def. 4), Example 4 (`odeLog`), exponential-, polynomial-, and logarithm-like solvability (Defs. 5–7), autonomous criterion, exact hyper-solution transport and `isPolynomialLikeSolvable_iff`, logarithm-like solvability of $x f' - 1$ and $x f' + n f$ (Example 5), and uniqueness of $f = 0$ with polynomial-like solvability for $2 f - x^3 f'$ (Example 6). |
| Section 4 (Numerically motivated choice of the recipe, Definition 8, Equation (6)) | `Papers/arxiv_2006_08395/Transport.lean` | Transported initial value problem sets `shiftFeasibleSet` (Def. 8), Good and Bad Examples, uniform residual bounds `IsUniformGoodApprox` and local step existence `exists_step_bound_of_isHyperSolution_infinitesimals`, and multi-step continuation `IsStepContinuation` verified on the two-step logarithmic example (`isStepContinuation_numExample`). |
| Section 5, Section 6 (Conclusion), Figures 1–4 & Appendix (Matlab Code) | `Papers/arxiv_2006_08395/AlgebraicRecipe.lean` | Hypercomplex residual polynomial `odeEvalPoly`, infinitesimal zero sets `infinitesimalZeroSet` ($T_f(F)$), multi-valued algebraic solution relation `algebraicSolutionRel`, `insola` discretization `insolaPoly` and scaling limit `tendsto_zero_of_insolaZeroSet_of_isHyperTaylorApprox`, spurious-root clustering `IsHyperLocalApprox.spurious_root_iff_infinitelyClose_insolaPoly_zero_root`, cubic $\sin(x)$ witness `exists_infinitesimal_and_spurious_roots_odeCircle_sinTaylor3`, and joint non-vacuity `intended_domain_nonvacuity_expTaylor3`. |
