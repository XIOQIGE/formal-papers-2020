# On the Stochastic Magnus Expansion and Its Application to SPDEs

Formalization in Lean 4 of Kevin Kamm, Stefano Pagliarani, and Andrea Pascucci,
*On the Stochastic Magnus Expansion and Its Application to SPDEs* (`arXiv:2001.01098v5`,
2022-05-19; *Journal of Scientific Computing* 89, 56 (2021), DOI `10.1007/s10915-021-01633-6`),
built on `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title:** On the Stochastic Magnus Expansion and Its Application to SPDEs
- **Authors:** Kevin Kamm, Stefano Pagliarani, Andrea Pascucci
- **Source:** [`arXiv:2001.01098v5`](https://arxiv.org/abs/2001.01098) (updated 2022-05-19,
  `magnus_final.tex`), DOI
  [`10.1007/s10915-021-01633-6`](https://doi.org/10.1007/s10915-021-01633-6)
- **Original copyright:** Copyright (c) 2020 the author(s)
- **License:** [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer:** Provided without warranties (see CC BY 4.0 Section 5,
  [legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications:** AI-generated Lean 4 adaptation translating and formalizing the mathematical
  definitions, statements, and proofs; no endorsement by the original authors is implied.

## Scope & Module Map

Every compiled mathematical definition, lemma, proposition, remark, example, and theorem in
`magnus_final.tex` (`arXiv:2001.01098v5`) is formalized in `namespace Papers.arxiv_2001_01098`.
Two reusable finite-dimensional $C^2$ Itô calculus modules are also provided in `PaperLib`:

- `PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FiniteDimCovariation`:
  linearity, predictable congruence, pathwise locality, discrete covariation convergence,
  subsequence pathwise quadratic/cross-variation, and Fréchet chain-rule local Brownian
  integrability on finite product spaces $\mathbb{R}^K$ and finite-dimensional real normed spaces.
- `PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FiniteDimIto`:
  global and open-domain finite-dimensional $C^2$ Itô formulas on $\mathbb{R}^K$ and
  finite-dimensional real normed spaces $E$ on an arbitrary raw filtration $\mathcal{F}$.

### Paper Modules (`Papers.arxiv_2001_01098.*`)

- `AdjointOperators`: matrix Lie bracket `matComm`, iterated adjoints `adOp` / `adPow`, `expAd`
  (Section 2.1, Eq. (2.1)), and first differential operator `dExpOp` (Eq. (2.2)).
- `ExponentialDifferentials`: second differential operator `ddExpOp` (Eqs. (2.3)–(2.4)), symmetry,
  and first/second Fréchet differentials of `exp` (Lemma 2.1, Eqs. (2.5)–(2.6)).
- `BakerInversion`: Bernoulli zeta-growth bounds, radius-$2\pi$ generating-series identity, and
  Baker power-series inverse `dExpInvOp` on $\|A\| < \pi$ (Lemma 2.3, Eq. (2.9)).
- `BakerSpectralAndCoeffs`: sharp $2m\pi i$ spectral invertibility criterion for `dExpOp`
  (Lemma 2.3), real $2 \times 2$ counterexamples to the literal $2m\pi$ condition, and logarithmic
  SDE coefficients `magnusSigmaCoeff`, `magnusMuCoeff` (Section 2.2).
- `MatrixLogarithm`: Mercator power series, improper resolvent integral representation, norm bound
  `‖log M‖ ≤ -log(1 - ‖M - 1‖)`, multi-valuedness witnesses, and principal-strip uniqueness
  (Lemma 2.9, Eq. (2.24)).
- `MatrixLogarithmAnalytic`: real-entry preservation, $C^2$ and complex analyticity, and
  resolvent-derivative formulas on $\{M : \|M - I_d\| < 1\}$.
- `MatrixProcesses`: matrix time/local Itô integrals, `procFrobSupNorm` (`‖M‖_T`), bounded
  progressive matrix processes, predictable representatives on raw filtrations, and linear matrix
  SDE solution predicates (Eqs. (1.1)–(1.2), Eq. (2.10)).
- `MatrixItoFormula`: exponential matrix Itô formula (Proposition 2.2, Eq. (2.8)), open-ball
  logarithm Itô formula, and Baker SDE inversion (Eqs. (2.12)–(2.14)).
- `StoppedLogarithmicSDE`: truncated open-ball logarithm `logBallMatrix` and stopped logarithmic
  SDE up to $\tau \le T$.
- `MagnusAlgebraicSeries` & `MagnusRecursion`: parabolic weight reordering (Remark 2.4), recursive
  bivariate Magnus operators/processes (Eq. (2.16), Eqs. (2.20)–(2.22)), well-definedness,
  initial-condition vanishing (Remark 2.5), and order 0–2 formulas (Eqs. (2.17)–(2.19)).
- `PolydiscCauchy` & `VerificationLemma`: bivariate Cauchy polydisc coefficient extraction and
  verification lemma (Lemma 2.8).
- `BallSobolev`, `BallMorrey`, `MaximalInequalities`, `ParametricLinearSDE`, `ParametricFlow`,
  `ParametricFlowRegularity`, `ParametricFlowSDE`, `ParametricFlowUniqueness`,
  `ParametricFlowEstimates`, and `ParametricFlowMorrey`: Picard bivariate power-series flow,
  strong existence and pathwise uniqueness, global joint continuity and entire holomorphicity in
  $(\varepsilon, \delta) \in \mathbb{C}^2$, real-$p \ge 1$ $L^{2p}$ Hölder and deviation estimates
  (Lemma 2.10, Eqs. (2.25)–(2.26)), counterexample and sharp uniform bound for Lemma 2.10 Part (iii)
  (Eq. (2.27)), and $p = 3$ Morrey ball $L^2$ expectation bound with explicit norm-only constant
  `magnusConvBallConst`.
- `RawHittingTime` & `MainConvergence`: raw-filtration hitting stopping time
  `magnusConvStoppingTime` (Eq. (2.28)), Theorem 1.1 (Eqs. (1.8)–(1.10)) via
  `stochastic_magnus_convergence`, `stochastic_magnus_convergence_exists`, and
  `stochastic_magnus_convergence_uniform_tail` with explicit norm-only constant
  `magnusConvTailConst`, and explicit non-commuting $d = 2, q = 2$ joint non-vacuity witness
  `stochastic_magnus_convergence_nonvacuity`.
- `OneDimItoIBP`, `ConstantMagnusExamples`, `SPDEApplications`, and `UpperTriangularExample`:
  1D Itô integration-by-parts identities, constant-coefficient examples (Example 2.7 with
  $B \equiv 0$, and Section 3.1 orders 1–3, Eq. (3.2)), 1D parabolic SPDE finite-difference
  equivalence (Section 3.2, Eqs. (3.3)–(3.7)) and stochastic heat-equation fundamental solution
  (Remark 3.3 Eq. (3.8), Example 3.4 Eqs. (3.9)–(3.11), `spdeHeat_noncommuting`), and
  upper-triangular time-dependent benchmark (Section 3.3, Eq. (3.12)) with closed-form solution,
  orders 1–3, and exact spectral norm `l2_opNorm_upperTriangA`.

The empirical MATLAB/GPU Monte Carlo experiments, runtime tables, and empirical trajectory/CDF
plots in Section 3 are computational benchmarks outside theorem scope; all analytical formulas,
coefficient matrices, norm identities, and error definitions in Section 3 are formalized.

## Formalization Notes

1. **Baker invertibility criterion (Lemma 2.3, `magnus_final.tex:1322-1324`, `arXiv:2001.01098v5`)**:
   The compiled statement asserts that $\mathcal{L}_\Sigma$ (`dExpOp`) on real $d \times d$
   matrices is invertible iff the eigenvalues of $\mathrm{ad}_\Sigma$ differ from $2m\pi$ for
   $m \in \mathbb{Z} \setminus \{0\}$. Because $(e^z - 1)/z$ vanishes at nonzero integer multiples
   of $2\pi i$ in $\mathbb{C}$, the exact necessary and sufficient condition is that the
   complexified adjoint operator has no eigenvalue of the form $2m\pi i$ with
   $m \in \mathbb{Z} \setminus \{0\}$
   (`Papers.arxiv_2001_01098.bijective_dExpOp_complex_iff`,
   `Papers.arxiv_2001_01098.bijective_dExpOp_real_iff`). Both literal directions admit
   explicit $2 \times 2$ real counterexamples:
   `Papers.arxiv_2001_01098.dExpOp_bijective_with_real_two_pi_eigenvalue` and
   `Papers.arxiv_2001_01098.dExpOp_not_bijective_without_real_two_pi_eigenvalue`. The
   power-series inversion formula Eq. (2.9) on $\|\Sigma\| < \pi$ is unaffected.

2. **Derivative moment estimate at the origin (Lemma 2.10 Part (iii), Eq. (2.27), `magnus_final.tex:1758-1763`, `arXiv:2001.01098v5`)**:
   The literal right-hand side $\kappa t^p (|\varepsilon| + |\delta|)^p$ vanishes at
   $(\varepsilon, \delta) = (0, 0)$, whereas $\partial_\varepsilon X^{0,0}_s$ equals the
   first-order Brownian integral $\int_0^s A^{(j)}_u \, \mathrm{d}W^j_u$. This is witnessed by
   `Papers.arxiv_2001_01098.derestimates_Xepsdel_literal_false` (for $d = 1, q = 1,
   A \equiv 1, B \equiv 0, T = 1, p = 1$). Dropping the vanishing origin factor yields the sharp
   uniform sum-of-suprema estimate $\mathbb{E}[\sup_{0 \le s \le t} \|\partial_\varepsilon X^{\varepsilon,\delta}_s\|_F^{2p}
   + \sup_{0 \le s \le t} \|\partial_\delta X^{\varepsilon,\delta}_s\|_F^{2p}] \le \kappa t^p$ for
   $\|\varepsilon\|, \|\delta\| \le h$ (`Papers.arxiv_2001_01098.paramFlowDeriv_moment_le`),
   which directly implies the supremum-of-sum bound and suffices for the $W^{1,2p}$ Sobolev bound
   in Theorem 1.1 Part (iii).

3. **Minor inline clarifications (conclusions unaffected)**:
   - *Matrix logarithm uniqueness (Lemma 2.9, `magnus_final.tex:1701-1704`)*:
     a matrix $M$ with $\|M - I_d\| < 1$ admits infinitely many solutions $Y$ to $e^Y = M$
     (`Papers.arxiv_2001_01098.exists_ne_zero_complex_exp_eq_one_fin_two`,
     `Papers.arxiv_2001_01098.exists_ne_zero_real_exp_eq_one_fin_two`); uniqueness holds for the
     principal branch with eigenvalues in $\{\lambda \in \mathbb{C} : \mathrm{Im}\,\lambda \in (-\pi, \pi)\}$
     (`Papers.arxiv_2001_01098.existsUnique_principal_log_matrix`).
   - *Resolvent-derivative sign (proof of Theorem 1.1 Part (ii), `magnus_final.tex:1868-1871`)*:
     differentiating $(\mu I_d + X)^{-1}$ introduces a minus sign on the second integral term
     (`Papers.arxiv_2001_01098.fderiv_complex_log_matrix_apply`,
     `Papers.arxiv_2001_01098.hasDerivAt_complex_log_comp`,
     `Papers.arxiv_2001_01098.deriv_log_ne_add_resolvent_integral_fin_one`).
