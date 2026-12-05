# Formalization of arXiv:2012.11351

Lean 4 formalization of **Existence results and iterative method for solving a fourth order
nonlinear integro-differential equation** by Dang Quang A and Dang Quang Long.

## Source & Attribution

- **Title**: *Existence results and iterative method for solving a fourth order nonlinear integro-differential equation*
- **Author(s)**: Dang Quang A, Dang Quang Long
- **Source**: https://arxiv.org/abs/2012.11351 (`arXiv:2012.11351v1`, submitted `2020-12-21`, `Paper2toArchive.tex`)
- **Copyright**: Copyright © 2020 Dang Quang A, Dang Quang Long (retained by the authors under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications**: These Lean 4 modules (`Papers/arxiv-2012.11351.lean` and `Papers/arxiv-2012.11351/*.lean`), and `README.md` are an AI-generated formalization adapted from the source preprint. No endorsement by the original authors is implied.

## Scope

- **Coverage**: All formalizable mathematical statements in the compiled text of `Paper2toArchive.tex` (before `\end{document}`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
  - **Section 2**: Operator $A$ (`Eq. (4)`–`Eq. (5)`), Lemma 2.1 (`Eq. (6)`), Green's functions $G_0, G_1$ and exact $L^1$ norms $M_0 = 5/384$, $M_1 = 1/24$, $M_2$ (`Eq. (7)`–`Eq. (12)`), Theorem 2.2, and Theorem 2.3.
  - **Section 3**: Continuous iterative method (`Eq. (15)`–`Eq. (17)`), Theorem 3.1 (`Eq. (18)`), discrete trapezoidal iterative method (`Eq. (19)`–`Eq. (21)`), Proposition 3.2, Proposition 3.3 (`Eq. (22)`), Proposition 3.4 (`Eq. (23)`–`Eq. (24)`), and Theorem 3.5 (`Eq. (28)`).
  - **Section 4**: Complete analytical verifications for Example 1 (`M = 113`, exact solution $u(x) = \sin(\pi x)$, uniqueness, contraction, and discrete convergence) and Example 2 (`Eq. (29)`–`Eq. (30)`, Wang's nonlinear integro-differential BVP, `M = 1.1`).
- **Excluded empirical material**: The floating-point numerical tables (Tables 1–2) and plot (Figure 1) in Section 4 record empirical solver runs rather than formal theorems and are not re-executed in Lean; Theorem 3.5 supplies the underlying rigorous $O(p_k d + h^2)$ convergence guarantee.
- **Repairs**: Two mathematical formula discrepancies (`Eq. (8)` and `Eq. (28)`), two statement-formulation discrepancies in Theorems 2.2–2.3, and 4-decimal truncation bounds in Section 4 are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Formalization Notes

The notes below record verified mathematical statement and formula discrepancies found while
formalizing the compiled source `Paper2toArchive.tex`
(`arXiv:2012.11351v1`, submitted `2020-12-21`). All counterexamples below are proved under
standard Lean axioms in [Errata.lean](Papers/arxiv_2012_11351/Errata.lean) on genuine functions satisfying the paper's
standing and local assumptions.

### 1. Green's Function Formula `G_0(x, s)` (`Eq. (8)`, lines 168–173)

* **Compiled source statement**: `Eq. (8)` writes
  $$G_0(x, s) = \frac{1}{6}\begin{cases} s(x - 1)(x^2 - x + s^2), & 0 \le s \le x \le 1, \\ x(s - 1)(s^2 - s + x^2), & 0 \le x \le s \le 1. \end{cases}$$
* **Note**: The linear terms in the quadratic factors are missing a factor of `2`. With the
  printed formula (`Papers.arxiv_2012_11351.navierGreen0Printed`), integrating against `φ ≡ 1` yields
  $u_{\mathrm{printed}}(x) = (5x^4 - 6x^3 + x) / 72$, which satisfies $u_{\mathrm{printed}}''(1) = 1/3 \ne 0$
  and $u_{\mathrm{printed}}^{(4)}(1/2) = 5/3 \ne 1$, and has midpoint $L^1$ norm $1/576 \ne 5/384$.
* **Counterexamples (`Errata.lean`)**: `Papers.arxiv_2012_11351.navierGreen0Printed_integral_one`,
  `Papers.arxiv_2012_11351.navierGreen0Printed_not_navierBVP_one`,
  `Papers.arxiv_2012_11351.integral_abs_navierGreen0Printed_half_ne`.
* **Amended statement (`PaperLib.Analysis.ODE.NavierBVP`)**: The actual Green's function for
  $u^{(4)} = \varphi$ with $u(0) = u''(0) = u(1) = u''(1) = 0$ is `ODE.navierGreen0` with factors
  $x^2 - 2x + s^2$ and $s^2 - 2s + x^2$, whose $x$-derivative matches `Eq. (10)` (`ODE.navierGreen1`),
  whose $L^1$ norm is $M_0 = 5/384$ (`Eq. (12)`), and which satisfies the complete Navier BVP
  characterization `ODE.isNavierBVPSol_iff_eqOn_navierGreenOp`.

### 2. Derivative Error Bound Coefficient in Theorem 3.5 (`Eq. (28)`, line 444)

* **Compiled source statement**: Theorem 3.5 (`Eq. (28)`) writes
  $$\|U_k - u\| \le M_0 p_k d + O(h^2), \qquad \|V_k - u'\| \le M_2 p_k d + O(h^2).$$
* **Note**: The coefficient in the second inequality prints `M_2` (the kernel norm from
  `Eq. (11)`) instead of `M_1 = 1 / 24` (from `Eq. (12)` and Theorem 3.1). When
  $k(x, t) \equiv 0$, $M_2 = 0$, whereas $\|v_0 - u'\|$ can remain strictly positive even as $h \to 0$.
* **Counterexample (`Errata.lean`)**: `Papers.arxiv_2012_11351.errata_satisfies_all_hypotheses` and
  `Papers.arxiv_2012_11351.thm4_printed_M2_counterexample` construct the smooth polynomial problem
  $k(x, t) \equiv 0$, $f(x, u, v, z) = 1 + u$, $M = 2$, $L_0 = 1$, $L_1 = L_2 = 0$ satisfying every
  hypothesis of Theorems 2.2–3.5 and Proposition 3.2, with $M_2 = 0$, and prove that
  $|V_0(0) - u'(0)|$ cannot be bounded by $M_2 p_0 d + C / N^2$ as $N \to \infty$.
* **Amended statement (`Examples.lean`)**: `Papers.arxiv_2012_11351.thm4_total_error` proves the bound
  $|V_k(x_i) - u'(x_i)| \le M_1 p_k d + C / N^2$ with `M_1 = 1 / 24`.

### 3. Lipschitz Quantifier, Cone `S_M`, and Contraction Factor in Theorems 2.2–2.3 (lines 213, 246, 252–253)

* **Compiled source statements**:
  1. Theorem 2.2(ii) (line 213) and Theorem 2.3(ii) (line 252) write the Lipschitz condition across
     arbitrary pairs $(x_1, u_1, v_1, z_1), (x_2, u_2, v_2, z_2) \in \mathcal{D}_M$ (resp.
     $\mathcal{D}_M^+$) without an $|x_2 - x_1|$ term, which forces $f$ to be independent of $x$.
  2. Line 246 defines $S_M = \{\varphi \in C[0, 1], \|\varphi\| \le M\}$ without the nonnegativity
     condition $0 \le \varphi(x)$.
  3. Theorem 2.3(iii) (line 253) writes $q = L_0 M_0 + L_1 M_1 + L_2 M_2 < 1$, omitting the factor
     $M_0 = 5/384$ in the last term.
* **Counterexamples (`Errata.lean`)**: `Papers.arxiv_2012_11351.thm1_thm2_distinct_x_counterexample`
  shows that Example 2's nonlinearity $f(x, u, v, z) = (2 - u^2)z + \sin(\pi x)$ violates the
  distinct-$x$ phrasing at $(0, 0, 0, 0)$ and $(1/2, 0, 0, 0)$;
  `Papers.arxiv_2012_11351.printed_cone_SM_not_in_posDom` shows $\varphi \equiv -1$ satisfies
  $\|\varphi\| \le 2$ while $u(1/2) = -5/384 < 0$; and
  `Papers.arxiv_2012_11351.thm2_printed_q_omits_M0` exhibits a smooth positive BVP where
  $L_0 M_0 + L_1 M_1 + L_2 M_0 M_2 = 5/384 < 1$ while $L_0 M_0 + L_1 M_1 + L_2 M_2 = 1$.
* **Amended statements (`Existence.lean`)**: `Papers.arxiv_2012_11351.thm1_existence_uniqueness` and
  `Papers.arxiv_2012_11351.thm2_positivity_sharp` use the same-$x$ Lipschitz condition (with
  `Papers.arxiv_2012_11351.navierPosCone` enforcing $0 \le \varphi \le M$ and the sharp factor
  $L_2 M_0 M_2$), while `Papers.arxiv_2012_11351.thm1_existence_uniqueness_jointLip` and
  `Papers.arxiv_2012_11351.thm2_positivity` also deduce the literal printed versions as corollaries.

### 4. Four-Decimal Rounding in Section 4 Examples (lines 480, 482, 550–551)

* **Compiled source statements**: Example 1 displays $L_0 = 12.2010$ and $|u'(x)| \le 4.7083$ for
  $M = 113$; Example 2 displays $q = 0.0130$, $|u(x)| \le 0.0143$, and $|u'(x)| \le 0.0458$ for
  $M = 1.1$.
* **Note**: Each of these five 4-decimal truncations is strictly smaller than the exact
  quantity it bounds: $2(M_0 \cdot 113)(M_0 M_2 \cdot 113) + M_1 \cdot 113 \approx 12.201045 > 12.2010$,
  $113/24 = 4.7083\overline{3} > 4.7083$, $q_2 > 2 M_0 (1/2) = 5/384 \approx 0.013021 > 0.0130$,
  $1.1 M_0 \approx 0.014323 > 0.0143$, and $1.1 M_1 \approx 0.045833 > 0.0458$.
* **Counterexamples (`Errata.lean`)**: `Papers.arxiv_2012_11351.ex1_rounded_L0_counterexample` and
  `Papers.arxiv_2012_11351.section4_rounded_bounds_strict`.
* **Formalization (`Examples.lean`)**: `Papers.arxiv_2012_11351.ex1_unique_solution` and
  `Papers.arxiv_2012_11351.ex2_existsUnique_solution` prove Theorem 2.2 and Theorem 3.5 using the
  exact constants `Papers.arxiv_2012_11351.ex1L₀Exact`, `Papers.arxiv_2012_11351.ex2L₀Exact` and
  safe rounded-up numerical bounds (`4.7084`, `q < 0.0131`, `0.0144`, `0.0459`).

### Formalization Notes (Minor Proof Cross-References)

The following minor typographical slips appear only inside proof prose and do not alter any theorem
statement:
* Theorem 2.2 proof (line 224) omits $M_0$ in $|(Ku)(x)| \le M_2 \|\varphi\|$ before restoring
  $M_0 M_2 M$ on line 225.
* Theorem 3.1 (line 295) writes $u_k(t)$ in prose alongside $\|u_m - u\| \le M_0 p_m d$.
* Proposition 3.2 proof (line 343) writes $k = 0$ for $m = 0$.
* Proposition 3.3 proof (line 371) writes $[0, t_j]$ and $[t_j, 1]$ for $[0, x_i]$ and $[x_i, 1]$.
* Proposition 3.4 proof (lines 423, 435) cites Proposition 3.4 instead of Proposition 3.3 and writes
  $z_{k+1}$ for $z_{m+1}$.
* Theorem 3.5 proof (lines 439, 454) cites Theorem 2.2 instead of Theorem 3.1 and `Eq. (24)`
  instead of `Eq. (23)`.

## Module Structure

| Module | Contents | Source Correspondence |
|:--- |:--- |:--- |
| [PaperLib.Analysis.ODE.NavierBVP](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/NavierBVP.lean) | Fourth-order Navier Green's kernels $G_0, G_1$, $L^1$ norms $5/384$ and $1/24$, concavity grid-sum bounds, $C^n \to C^{n+4}$ lifting, BVP equivalence, and split-panel $C^2$ composite trapezoidal error | Reusable fourth-order Navier BVP infrastructure (`Eq. (5)`, `Eq. (7)`–`Eq. (12)`, Prop. 3.3 kernel theory) |
| [Papers/arxiv-2012.11351.lean](Papers/arxiv_2012_11351/) | Umbrella re-export | Full paper |
| [Defs.lean](Papers/arxiv_2012_11351/Defs.lean) | `Papers.arxiv_2012_11351.kernelL1Sup`, domains $\mathcal{D}_M, \mathcal{D}_M^+$, `Papers.arxiv_2012_11351.IsFourthOrderNavierIDESol`, operator $A$, continuous/discrete iterations, Example 1–2 data | `Eq. (3)`, `Eq. (4)`–`Eq. (6)`, `Eq. (11)`–`Eq. (14)`, `Eq. (15)`–`Eq. (21)` |
| [Existence.lean](Papers/arxiv_2012_11351/Existence.lean) | Fixed-point equivalences, Banach contraction existence/uniqueness, positivity theorem + positive witness, continuous iteration geometric convergence | Section 2 (Lemma 2.1, Theorems 2.2–2.3) and Section 3 (Theorem 3.1) |
| [Discrete.lean](Papers/arxiv_2012_11351/Discrete.lean) | Closed-square $C^2$ parametric integral differentiation, inductive smoothness, Green and kernel quadrature bounds, $O(h^2)$ discrete iteration error | Section 3 (Propositions 3.2–3.4) |
| [Examples.lean](Papers/arxiv_2012_11351/Examples.lean) | Repaired total discrete error bound and analytical verifications of Examples 1 and 2 | Section 3 (Theorem 3.5) and Section 4 (Examples 1–2, `Eq. (29)`) |
| [Errata.lean](Papers/arxiv_2012_11351/Errata.lean) | Compiling counterexamples on genuine carriers for source formula, statement, and rounding discrepancies | See `## Formalization Notes` |
