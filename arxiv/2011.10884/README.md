# Orthogonal Polynomials on Planar Cubic Curves (`arXiv:2011.10884v1`)

Lean 4 formalization of *Orthogonal polynomials on planar cubic curves* by Marco Fasondini, Sheehan Olver, and Yuan Xu (`paper_OPs_cubic.tex`, compiled lines 1–2620 up to `\end{document}`).

## Source & Attribution

- **Title**: *Orthogonal Polynomials on Planar Cubic Curves*
- **Author(s)**: Marco Fasondini, Sheehan Olver, Yuan Xu
- **Copyright**: Copyright © 2020 Marco Fasondini, Sheehan Olver, Yuan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.10884v1 (`arXiv:2011.10884v1`); DOI: https://doi.org/10.1007/s10208-021-09540-w; *Foundations of Computational Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, proposition, corollary, and counterexample across all modules is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

- **Formalized mathematical content**: All compiled theorems, propositions, corollaries, algebraic constructions, inner-product spaces, three-term recurrences, quadrature rules, interpolation results (with the even-degree Lagrange interpolation membership/characterization explicitly scoped to `1 ≤ m` due to `n = 0` node emptiness), worked Laguerre/Jacobi/elliptic examples (including the general Eqs. (2.14)–(2.15) endpoint factorizations), and analytical/differential-equation derivations in Sections 2, 3, and 4 of `paper_OPs_cubic.tex`.
- **Non-formalized numerical experiments & source-status exclusions**: Numerical convergence plots, floating-point conditioning comparisons, and SVD timing remarks in Sections 4.1–4.2 are outside the scope of proof-theoretic formalization; commented-out draft passages and un-`\input`ed orphan copies are likewise excluded.
- **Source discrepancies**: Eight compiled statement discrepancies identified during formalization (including the `m = 0, n = 0` failure in Theorem 3.2) are documented with compiling Lean counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Module Architecture

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| [`CubicCurve.lean`](Papers/arxiv_2011_10884/CubicCurve.lean) | §2.1 (Eqs. (2.1)–(2.3)) | Domain trichotomy Cases (I)–(III), elliptic discriminant & nonsingularity, shifted forms, concrete curve witnesses |
| [`CoordinateRing.lean`](Papers/arxiv_2011_10884/CoordinateRing.lean) | §2.2, §3.1 (Proposition 2.1, Eq. (3.1)) | Coordinate ring `R[X][Y]/⟨Y² - φ(X)⟩`, `{1, y}` decomposition, bivariate quotient equivalence, filtration `Π_n(γ)`, basis `B_n`, `dim V_n` |
| [`UnivariateQuadrature.lean`](Papers/arxiv_2011_10884/UnivariateQuadrature.lean) | §2, §3.1–3.3, §4 (Eq. (2.5), Eqs. (3.6)–(3.7), Eq. (3.8), Proposition 3.3, DLMF (18.9.15)) | Orthogonal polynomial measures, simple real zeros, Gaussian quadrature & degree-`2N` defect, Christoffel–Darboux Lagrange interpolation, Legendre Jacobi operator & derivative identity |
| [`CurveMeasure.lean`](Papers/arxiv_2011_10884/CurveMeasure.lean) | §2.2, §3.2 (Eqs. (2.4), (2.6), (2.7)–(2.9), (2.10)) | Polynomial-weighted measure, two-branch curve measure, algebraic evaluation, `⟨·, ·⟩_{γ,w}` parity & positivity, even/odd `L²` decomposition, arc-length counterexample |
| [`OrthogonalBasis.lean`](Papers/arxiv_2011_10884/OrthogonalBasis.lean) | §2.2 (Theorem 2.2) | Explicit orthogonal basis `Y_{n,i}`, squared norms `H_{n,i}`, `Π_n` direct-sum decomposition and basis expansion |
| [`FourierSeries.lean`](Papers/arxiv_2011_10884/FourierSeries.lean) | §2.3 (Theorem 2.3, Eq. (2.11), Corollary 2.4) | Univariate and curve Fourier partial sums, even/odd splitting, Parseval norm identity, `L²` convergence under polynomial density (plus exponential-moment sufficiency) |
| [`JacobiOperators.lean`](Papers/arxiv_2011_10884/JacobiOperators.lean) | §2.4 (Eqs. (2.12)–(2.13), ll. 773–827) | Orthonormal basis `\wh Y_{n,i}`, block Jacobi matrices `A_{n,i}`/`B_{n,i}`, self-adjointness, two-variable recurrences, all 12 sparsity patterns, row-2 transpose fix |
| [`WorkedExamples.lean`](Papers/arxiv_2011_10884/WorkedExamples.lean) | §2.5 (Eqs. (2.14)–(2.15), ll. 854–1000) | General Jacobi/Laguerre endpoint factorizations & classical vs. non-classical criterion, cuspidal Laguerre (`y² = x³`), teardrop Jacobi (`4y² = (1-x)²(1+x)`), one- and two-component elliptic orthogonal polynomial families, weight/norm counterexamples |
| [`QuadratureInterpolation.lean`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean) | §3.1–3.3 (Theorem 3.1, Remark 3.1, Theorem 3.2, Eqs. (3.8)–(3.11)) | Curve Gaussian quadrature, curve Lagrange interpolation, `n = 0` and affine solution line (`1 ≤ m`) counterexamples, real-zero location counterexample, discrete `⟨·, ·⟩_{N,γ}` orthogonality & obstruction |
| [`BracketQuadrature.lean`](Papers/arxiv_2011_10884/BracketQuadrature.lean) | §3.3–3.4 (Eq. (3.12), Proposition 3.5, Theorem 3.6, Eqs. (3.15)–(3.16)) | Alternative inner product `[·, ·]_{γ,w}`, non-self-adjointness of `y`, complete `2N`-function discrete orthogonality `[·, ·]_N`, quadrature-based expansion |
| [`Applications.lean`](Papers/arxiv_2011_10884/Applications.lean) | §4 (Eqs. (4.1)–(4.2), (4.4)–(4.15)) | Canonical `Real.signedCbrt` singular transforms, entire `Real.besselJ` curve lift, Hermite–Padé minimization & interpolation, collocation derivative identity, elliptic-integral & singular ODE solutions |

## Formalization Notes

This note records mathematical statement discrepancies identified while formalizing Marco Fasondini, Sheehan Olver, and Yuan Xu, *Orthogonal Polynomials on Planar Cubic Curves* (`arXiv:2011.10884v1`, `paper_OPs_cubic.tex`, lines 1–2620 up to `\end{document}`). Every entry below reflects an exact difference between a compiled statement or proof step in `paper_OPs_cubic.tex` and the theorem verified under standard Lean axioms, backed by a compiling counterexample on genuine objects satisfying the paper's assumptions.

---

### 1. Euclidean arc-length measure vs. parameterized `dx` inner product (Eq. (2.4) vs. Eq. (2.6))

- **Source location**: `paper_OPs_cubic.tex`, Section 2.2 (`ll. 330–333`, `358–362`, Eq. (2.4), Eq. (2.6)) and Section 2.5 (`ll. 914–915`, `946–948`).
- **Discrepancy**: Eq. (2.4) defines $\langle f, g \rangle_{\gamma, w} = \int_\gamma f(x, y) g(x, y) w(x)\,\mathrm{d}\sigma(x, y)$ where `l. 333` explicitly specifies that $\mathrm{d}\sigma$ is the Euclidean arc-length measure on $\gamma$. Eq. (2.6) subsequently rewrites Eq. (2.4) as a parameterization over $\Omega_\gamma$ with $\mathrm{d}x$ (`\left[f(x,\sqrt{\phi(x)})g(x,\sqrt{\phi(x)}) + f(x,-\sqrt{\phi(x)})g(x,-\sqrt{\phi(x)})\right] w(x)\,\mathrm{d}x`), omitting the arc-length Jacobian factor $\sqrt{1 + (\phi'(x))^2 / (4\phi(x))}$. Thus the two right-hand sides are distinct bilinear forms, and all subsequent orthogonal basis results of the paper hold with respect to the $\mathrm{d}x$-parameterized inner product Eq. (2.6) rather than Euclidean arc-length Eq. (2.4).
- **Lean counterexample**: [`arcLength_ne_curveMeasure_witness`](Papers/arxiv_2011_10884/CurveMeasure.lean) exhibits the cuspidal cubic $\phi(x) = x^3$ and Laguerre weight $w(x) = e^{-x}$ on $(0, \infty)$, proving `curveInner φ μ 1 1 = 2 < 2 * ∫ x in Set.Ioi 0, Real.exp (-x) * Real.sqrt (1 + (9 / 4 : ℝ) * x)`.
- **Repaired formulation**: [`curveInner`](Papers/arxiv_2011_10884/CurveMeasure.lean) formalizes the $\mathrm{d}x$-parameterized inner product Eq. (2.6), on which [`curveInner_eq_integral_even_add_odd`](Papers/arxiv_2011_10884/CurveMeasure.lean) and all downstream orthogonality theorems (Theorem 2.2, Theorem 2.3, Theorem 3.1) hold.

---

### 2. Missing transpose on $A_{2m-1, 1}$ in the row-2 recurrence example (Section 2.4, `line 823`)

- **Source location**: `paper_OPs_cubic.tex`, Section 2.4, unlabelled display equation at `l. 823`.
- **Discrepancy**: For $m \ge 1$, `l. 823` prints
  $$x\widehat{Y}_{2m,2} = (B_{2m,1})_{2,1}\widehat{Y}_{2m,1} + (B_{2m,1})_{2,2}\widehat{Y}_{2m,2} + (A_{2m-1,1})_{2,1}\widehat{Y}_{2m-1,1},$$
  omitting the transpose on $A_{2m-1, 1}$ from the general recurrence Eq. (2.12) (`l. 786`). By the sparsity structure on `ll. 800, 803`, $(A_{2m-1,1})_{2,1} = 0$ (0-indexed `(1, 0)`), whereas the true coefficient is $(A_{2m-1,1}^t)_{2,1} = (A_{2m-1,1})_{1,2} \neq 0$ (0-indexed `(0, 1)`).
- **Lean counterexample**: [`jacobi_line823_transpose_erratum_counterexample`](Papers/arxiv_2011_10884/JacobiOperators.lean) proves for every cubic curve and orthogonal polynomial system that `jacobiA1 φ μ p q hp hq 1 ⟨1, ...⟩ ⟨0, ...⟩ = 0` while `(jacobiA1 φ μ p q hp hq 1)ᵀ i1 j0 ≠ 0`.
- **Repaired formulation**: [`x_mul_curveOrthonormalBasis_even_one`](Papers/arxiv_2011_10884/JacobiOperators.lean) establishes the corrected identity with `(jacobiA1 φ μ p q hp hq (2 * m - 1))ᵀ i1' j0`.

---

### 3. Missing weight factor $x^\alpha$ in the Laguerre norm integral (Section 2.5.1, `line 924`)

- **Source location**: `paper_OPs_cubic.tex`, Section 2.5.1, `l. 924`.
- **Discrepancy**: The norm formula prints $h_n^{(\alpha)} = \frac{1}{\Gamma(\alpha + 1)} \int_0^\infty [L_n^{(\alpha)}(x)]^2 e^{-x}\,\mathrm{d}x = \binom{n + \alpha}{n}$, omitting the Laguerre weight factor $x^\alpha$ inside the integrand.
- **Lean counterexample**: [`laguerre_normSq_line924_erratum_counterexample`](Papers/arxiv_2011_10884/WorkedExamples.lean) evaluates both sides at $\alpha = 2, n = 0$, proving `(1 / Real.Gamma (2 + 1)) * ∫ x in Set.Ioi 0, (genLaguerre ℝ 2 0).eval x ^ 2 * Real.exp (-x) = 1 / 2 ≠ 1 = Ring.choose (2 + 0) 0`.
- **Repaired formulation**: [`laguerre_normSq_binomial_identity`](Papers/arxiv_2011_10884/WorkedExamples.lean) proves the identity with $x^\alpha e^{-x}$ inside the integral for all $-1 < \alpha$ and $n \in \mathbb{N}$.

---

### 4. Sign reversal in the two-component elliptic Jacobi weight (Section 2.5.3, `line 996`)

- **Source location**: `paper_OPs_cubic.tex`, Section 2.5.3, `l. 996`.
- **Discrepancy**: For $y^2 = \phi(x) = x^3 - 4x$ on the compact component $x \in [-2, 0]$ under $u = x + 1 \in [-1, 1]$, substituting $x = u - 1$ gives $\phi(u - 1) = (1 - u)(1 + u)(3 - u)$, so $\phi w_{\alpha, \beta} = w_{\alpha + 1, \beta + 1}(u)(3 - u) > 0$ on $(-1, 1)$. Line 996 instead prints $\phi w = w_{\alpha + 1, \beta + 1}(u - 3)$, which is negative on $(-1, 1)$.
- **Lean counterexample**: [`ellipticTwoComp_line996_sign_counterexample`](Papers/arxiv_2011_10884/WorkedExamples.lean) evaluates at $u = 0, \alpha = \beta = 0$, proving `φ.eval 0 * jacobiWeight 0 0 0 = 3 ≠ -3 = jacobiWeight 1 1 0 * (0 - 3)`.
- **Repaired formulation**: [`ellipticTwoComp_jacobi_weight_identity`](Papers/arxiv_2011_10884/WorkedExamples.lean) establishes the positive identity $\phi(u - 1) w_{\alpha, \beta}(u) = w_{\alpha + 1, \beta + 1}(u)(3 - u) > 0$ on $(-1, 1)$ and constructs the resulting orthogonal polynomial family.

---

### 5. Non-uniqueness and the `n = 0` (`m = 0`) base case in curve Lagrange interpolation (Theorem 3.2, `lines 1226–1256`)

- **Source location**: `paper_OPs_cubic.tex`, Section 3.2, Theorem 3.2 (`ll. 1226–1256`).
- **Discrepancy**: The theorem claims for all $n = 0, 1, 2, \dots$ that $\mathcal{L}_n(w; f)$ is the *unique* interpolation polynomial at the $2N_n$ nodes $(x_{k,N_n}, \pm y_{k,N_n})$ in $\Pi_{2m+1}(\gamma)$ (when $n = 2m + 1$, $N = 3m + 1$) and in $\Pi_{2m}(\gamma) \cup \{Y_{2m+1,3}\}$ (when $n = 2m$, $N = 3m$). Two distinct issues arise:
  1. For all $n \ge 1$, as noted in the paper's own proof (`ll. 1247–1256`), the target space has dimension $2N_n + 1$, and $p_{N_n}(w; x)$ belongs to the space while vanishing at all $2N_n$ nodes. Consequently, uniqueness does not hold in the ambient space: the affine set of all interpolants is the 1-dimensional line $\mathcal{L}_n(w; f) + \mathbb{R}\, p_{N_n}(w; x)$ (with uniqueness restored inside the $2N_n$-dimensional subspace where both `evenPart` and `oddPart` have degree $< N_n$).
  2. At $n = 0$ ($m = 0$), $N_0 = 3 \cdot 0 = 0$ gives an empty node set, $\dim \mathcal{V}_1 = 2$ (so $Y_{1, 3}$ does not exist and $3m - 1 = -1$ is undefined; adjoining $y$ leaves $\Pi_0(\gamma)$), and uniqueness in $\Pi_0(\gamma)$ fails because any two distinct constants in $\Pi_0(\gamma)$ vacuously interpolate at $0$ nodes.
- **Lean counterexamples**: [`laginterp_nonuniqueness_counterexample`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean) exhibits $\phi(x) = x^3$, $w(x) = e^{-x}$ on $(0, \infty)$, and $n = 1$ ($N = 1$), constructing two distinct elements $0 \neq p_1(w)$ in `polySubspace φ 1` that both vanish at all $2N = 2$ nodes. [`laginterp_n0_nonuniqueness_counterexample`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean) certifies at $n = 0$ ($m = 0$) that `quadNodeCount 0 = 0`, `y φ ∉ polySubspace φ 0`, and `0 ≠ 1` in `polySubspace φ 0` both interpolate vacuously on `Fin 0` while differing at `(0, 0)`.
- **Repaired formulation**: [`eq_curveInterpPoly_of_degree_lt`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean) proves uniqueness when both `evenPart` and `oddPart` have degree $< N$, while [`interpolates_polySubspace_odd_iff`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean) (`m : ℕ`) and [`interpolates_polySubspace_even_sup_iff`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean) (explicitly guarded by `hm : 1 ≤ m`, matching [`curveInterpPoly_mem_polySubspace_even_sup`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean)) characterize the exact 1-dimensional affine family of interpolants.

---

### 6. Interior-zero claim in Case (II) (Theorem 3.2 proof, `line 1268`)

- **Source location**: `paper_OPs_cubic.tex`, Section 3.2, proof of Theorem 3.2 (`l. 1268`).
- **Discrepancy**: The proof asserts unconditionally that for any weight $w$ on $\Omega_\gamma$, every zero of $p_N(w)$ lies in $\Omega_\gamma$ (so $y_{k, N} = \sqrt{\phi(x_{k, N})} > 0$). This holds when $\mathrm{supp}(w)$ is contained in a single connected interval inside $\Omega_\gamma$, but can fail in Case (II) where $\Omega_\gamma = (A_1, B_1) \cup (A_2, \infty)$ is disconnected and $\mathrm{supp}(w)$ meets both components, because orthogonal polynomial zeros lie in the convex hull of $\mathrm{supp}(w)$ rather than in $\mathrm{supp}(w)$ itself.
- **Lean counterexample**: [`orthoZero_outside_posDomain_counterexample`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean) takes the Case (II) elliptic cubic $\phi(x) = (x + 2)(x + 1)(x - 1)$ ($\Omega_\gamma = (-2, -1) \cup (1, \infty)$) and the symmetric uniform weight $\mu = \mathbf{1}_{[-7/4, -5/4] \cup [5/4, 7/4]}\,\mathrm{d}x$ (compactly supported strictly inside open $\Omega_\gamma$), showing that the unique root of $p_1(x) = x$ is `orthoZero p 1 0 = 0 ∉ nonnegDomain φ` with $\phi(0) = -2 < 0$.
- **Repaired formulation**: [`eval_orthoZero_pos_of_Icc_subset`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean) and [`eval_orthoZero_pos_of_Ici_subset`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean) prove $0 < \phi(x_{k, N})$ when $\mu$ is supported in a closed interval `[A, B]` or half-line `[A, ∞)` whose open interior lies in `posDomain φ`.

---

### 7. Failure of maximality in Proposition 3.4 (Eqs. (3.9)–(3.10), `lines 1310–1321`)

- **Source location**: `paper_OPs_cubic.tex`, Section 3.3, Proposition 3.4, Eqs. (3.9)–(3.10) (`ll. 1310–1321`).
- **Discrepancy**: Proposition 3.4 states for $n = 2m + 1, N = 3m + 1$ (including $m = 0, n = 1, N = 1$) and $n = 2m, N = 3m$ that the $2N - 1$ basis functions in Eqs. (3.9)–(3.10) form the largest subset among all $Y_{k, i}$ that are mutually orthogonal with nonzero norms under $\langle \cdot, \cdot \rangle_{N, \gamma}$. This global maximality claim fails in two distinct regimes:
  1. At $m = 0, n = 1, N = 1$, the two basis elements $\{Y_0, Y_{1,2}\} = \{1, y\}$ (scalar multiples of $\{p_0(w), y\,p_0(\phi w)\}$) form a set of size $2 = 2N > 2N - 1 = 1$ that is mutually orthogonal with strictly positive norms under $\langle \cdot, \cdot \rangle_{1, \gamma}$ (and for $N = 1$ the top-index obstruction $\langle y\,p_{N-1}, y\,p_{N-2} \rangle_{N, \gamma} \neq 0$ has no $N - 2$ partner).
  2. Global maximality over higher-degree indices $k \ge N + 1$ also fails in the interior regime (e.g., at $n = 2, N = 3$, adding $y\,q_4(\phi w)$ for the smooth Case (I) elliptic cubic $\phi(x) \approx x^3 - 0.00114737 x^2 - 0.85397195 x + 20$ on $[-1, 1]$ with Legendre weight $w = 1$ yields a $2N = 6$-element orthogonal set among the $Y_{k, i}$ with strictly positive norms).
- **Lean counterexample**: [`curveDiscreteInner_n1_counterexample`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean) proves at $n = 1, N = 1$ on $\phi(x) = x^3$ with $w(x) = e^{-x}$ that `p 0` and `y * q 0` are orthogonal and both have strictly positive norms under `curveDiscreteInner φ μ p 1`.
- **Repaired formulation**: [`curveDiscreteInner_obstruction_even_ge`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean) proves that no polynomial $r(x)$ orthogonal to $\{p_j(w)\}_{j < N}$ has nonzero norm, and [`curveDiscreteInner_obstruction_odd_top`](Papers/arxiv_2011_10884/QuadratureInterpolation.lean) establishes the next-degree `y q_{N-1}(φ w)` vs. `y q_{N-2}(φ w)` non-orthogonality obstruction explicitly under `2 ≤ N`.

---

### 8. Derivative typo in the odd part of the collocation differentiation formula (Eq. (4.12), `line 1818`)

- **Source location**: `paper_OPs_cubic.tex`, Section 4.2, Eq. (4.12), `l. 1818`.
- **Discrepancy**: The odd-part term in Eq. (4.12) prints $b_{k, N} \left(p_k'(w) + \frac{\phi'}{2\phi} p_k'(w)\right)$ instead of $b_{k, N} \left(p_k'(w) + \frac{\phi'}{2\phi} p_k(w)\right)$ (whereas `l. 1818` comes from differentiating $y\,p_k(w)$ via $y' = \frac{\phi'}{2y} = \frac{\phi'}{2\phi} y$).
- **Lean counterexample**: [`collocation_erratum_line1818_counterexample`](Papers/arxiv_2011_10884/Applications.lean) evaluates at $\phi(x) = x^3$, Laguerre weight $e^{-x}$ on $(0, \infty)$ ($p = \mathrm{genLaguerre}\;\mathbb{R}\;0$), Gauss–Laguerre collocation node $x = x_{0, 1} = 1$, $N = 1$, $a_0 = 0$, $b_0 = 1$, proving that the true derivative is $3 / 2$ whereas the printed expression evaluates to $0$.
- **Repaired formulation**: [`deriv_poly_collocation_sum`](Papers/arxiv_2011_10884/Applications.lean) and [`collocation_deriv_orthoZero`](Papers/arxiv_2011_10884/Applications.lean) prove the corrected expansion with `(φ.derivative.eval x / (2 * φ.eval x)) * (p k).eval x`.
