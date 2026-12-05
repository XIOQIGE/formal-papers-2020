# Unlinking Theorem for Symmetric Quasi-convex Polynomials

Formalization in Lean 4 of He-Jing Hong and Ze-Chun Hu,
*Unlinking Theorem for Symmetric Quasi-convex Polynomials* (`arXiv:2012.14568v1`).

## Formalization Notes

Source verified: He-Jing Hong and Ze-Chun Hu, *Unlinking Theorem for Symmetric Quasi-convex
Polynomials*, `arXiv:2012.14568v1` (2020-12-28, `main.tex`).

All numbered statements of the paper (Theorem 1.1, Lemma 2.1, Corollaries 2.2–2.4, Definition of
concordant order, Theorem 2.6, and Remark 2.7) are true as stated. One intermediate claim inside the
proof of Theorem 2.6 requires an alternative argument and is documented below.

### 1. Conditional expectation does not preserve quasi-convexity (`main.tex`, lines 366–367 and 416–418)

- **Source location**: Proof of Theorem 2.6, `main.tex`
  (2020-12-28), lines 359–367 and 412–418.
- **Note**: Given symmetric quasi-convex polynomials $U, V$ on $\mathbb{R}^n$ with
  $U(0) = V(0) = 0$ and concordant order $r > 0$, the proof decomposes
  $S_U^\perp = H_1 \oplus_\perp H_2$ with orthonormal basis $\{\alpha_1, \dots, \alpha_r\}$ of
  $H_1 = S_U^\perp \cap (S_U^\perp \cap S_V)^\perp$ and $\{\alpha_{r+1}, \dots, \alpha_{r+t}\}$ of
  $H_2 = S_U^\perp \cap S_V$, and defines the conditional expectation
  $$
  U^*(y^*) := \mathbb{E}\!\left[U\!\left(\sum_{i=1}^r y_i \alpha_i + \sum_{j=r+1}^{r+t} Y_j \alpha_j\right)\right]
  $$
  for independent $Y_j \sim N(0, 1)$, and analogously $V^*(y^*)$. Line 366 then asserts:
  *"Then $U^*$ and $V^*$ are two symmetric quasi-convex polynomials of $y^*$."* Lines 416–418 repeat
  this claim to conclude that the sublevel sets $A_{k_1} = \{y^* : U^*(y^*) \le k_1\}$ and
  $B_{k_2} = \{y^* : V^*(y^*) \le k_2\}$ are symmetric convex sets to which the Gaussian correlation
  inequality applies. While $U^*$ and $V^*$ are indeed symmetric polynomials, quasi-convexity is in
  general not preserved under Gaussian expectation (even when sublevel sets of $U$ are convex
  ellipsoids).
- **Lean 4 counterexample (`Papers/arxiv-2012.14568/ErrataCounterexample.lean`)**: On $\mathbb{R}^3$
  ($r = 2$, $t = 1$), let
  $$
  Q(y_1, y_2, z) := y_1^2 + (z - y_2)^2 + \frac{1}{4}(y_2^2 + z^2), \qquad
  g(s) := 6s^5 - 315s^4 + 6370s^3 - 61740s^2 + 288150s,
  $$
  and set $U := g \circ Q$ (`ErrataCounterexample.uErr`) and $V(y_1, y_2, z) := y_1^2 + y_2^2$
  (`ErrataCounterexample.vErr`). Both $U$ and $V$ satisfy every standing and local assumption of
  Theorem 2.6: $U, V$ are even (`uErr_even`, `vErr_even`), quasi-convex (`uErr_quasiconvex`,
  `vErr_quasiconvex`, since $Q$ is convex and $g'(s) = 30(s - 7)^2(s - 14)^2 + 30 \ge 30$),
  vanish at $0$ (`uErr_zero`, `vErr_zero`), with $S_U = \{0\}$ (`uErr_constancySubspace`),
  $S_V = \mathrm{span}\{e_2\}$ (`vErr_constancySubspace`), and concordant order $r = 2 > 0$
  (`uErr_vErr_concordantOrder`). Writing $U^*(y_1, y_2) = \mathbb{E}[U(y_1, y_2, Z)]$ for
  $Z \sim N(0, 1)$ (`ErrataCounterexample.uStarErr`), exact Gaussian moment evaluations at
  $p = (5/2, -1/2)$, $q = (2, -1)$, and $m = \frac{1}{2}(p + q) = (9/4, -3/4)$ yield:
  - $U^*(p) = 276792218895 / 524288 \approx 527939.26$ (`uStarErr_pErr`),
  - $U^*(q) = 8448819 / 16 = 528051.1875$ (`uStarErr_qErr`),
  - $U^*(m) = 283619090552547 / 536870912 \approx 528281.72$ (`uStarErr_mErr`),
  giving $\max(U^*(p), U^*(q)) < U^*(m)$ (`max_uStarErr_lt_midpoint`), hence
  `ErrataCounterexample.uStarErr_not_quasiconvex` and
  `ErrataCounterexample.uStarErr_sublevel_not_convex`.
- **Formalized repair (`Papers/arxiv-2012.14568/CovariancePositivity.lean`)**: Theorem 2.6 itself
  holds without any additional hypothesis. In
  `ProbabilityTheory.covariance_evalEuclidean_pos_of_concordantOrder_pos`, rather than taking
  expectations $U^*, V^*$, we condition on $Y_1 \in H_1$ using the slice measures
  $$
  q_1(k_1, y_1) := \gamma_{H_2}\{y_2 \in H_2 : U(y_1 + y_2) \le k_1\}, \qquad
  q_2(k_2, y_1) := \gamma_{H_3}\{y_3 \in H_3 : V(y_1 + y_3) \le k_2\}.
  $$
  Because the joint sublevel sets $\{(y_1, y_2) : U(y_1 + y_2) \le k_1\}$ and
  $\{(y_1, y_3) : V(y_1 + y_3) \le k_2\}$ are convex and origin-symmetric, Prékopa's marginal
  log-concavity theorem implies that $q_1(k_1, \cdot)$ and $q_2(k_2, \cdot)$ are even, log-concave
  functions on $H_1$. Applying Hoeffding's layer-cake identity and Royen's Gaussian correlation
  inequality to the symmetric convex superlevel sets $\{y_1 \in H_1 : q_i(k_i, y_1) > t_i\}$ yields a
  uniform strictly positive lower bound on
  $P(U(X) \le k_1, V(X) \le k_2) - P(U(X) \le k_1) P(V(X) \le k_2)$ on a rectangle of positive
  Lebesgue measure in $(0, \infty)^2$, proving $\mathrm{Cov}(U(X), V(X)) > 0$.

## Source & Attribution

- **Title**: *Unlinking Theorem for Symmetric Quasi-convex Polynomials*
- **Authors**: He-Jing Hong, Ze-Chun Hu
- **Source**: `arXiv:2012.14568v1` (2020-12-28; compiled TeX source
  `main.tex`), <https://arxiv.org/abs/2012.14568>
- **Public-Domain Dedication**: Dedicated to the public domain under CC0 1.0 Universal (no
  copyright reserved by the original authors).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication —
  <https://creativecommons.org/publicdomain/zero/1.0/>
  (legalcode: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see
  Section 4(b) of the CC0 1.0 legalcode at
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2012.14568.lean` and
  `Papers/arxiv-2012.14568/*.lean`) and companion documentation (`README.md`) are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors is implied.

## Scope

- **Scope**: Every formalizable mathematical definition, lemma, corollary, theorem, and remark in
  `main.tex` (Theorem 1.1, Lemma 2.1, Corollaries 2.2–2.4, the
  definition and symmetry of concordant order, Theorem 2.6, and Remark 2.7) is formalized faithfully
  on genuine canonical carriers (`EuclideanSpace ℝ (Fin n)`, `MvPolynomial (Fin n) ℝ`,
  `QuasiconvexOn ℝ Set.univ`, and `ProbabilityTheory.stdGaussian`).
- **Proof discrepancy & repair**: The source proof of Theorem 2.6 asserts that conditional Gaussian
  expectations $U^*$ and $V^*$ of symmetric quasi-convex polynomials remain quasi-convex (`main.tex`,
  lines 366 and 416–418). That intermediate claim is false in general and is refuted explicitly in
  `Papers/arxiv-2012.14568/ErrataCounterexample.lean` (see `## Formalization Notes`). Theorem 2.6 itself,
  Remark 2.7, and Theorem 1.1 all hold without additional hypotheses and are proved cleanly in
  `Papers/arxiv-2012.14568/CovariancePositivity.lean` via Prékopa's marginal log-concavity
  theorem and Royen's Gaussian correlation inequality.

## Module & Source Correspondence

All declarations live in `namespace Papers.«arxiv_2012_14568»`.

| Compiled source (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Abstract & Sec. 1 (ll. 57–65, 83–92): unlinked polynomials, U-conjecture | `Papers.«arxiv_2012_14568».ProbabilityTheory.AreUnlinked`, `Papers.«arxiv_2012_14568».ProbabilityTheory.UConjectureAt`, `Papers.«arxiv_2012_14568».ProbabilityTheory.KaganLinnikRaoUConjecture` | `Defs.lean` |
| Sec. 2 (ll. 121–126, 374–375): quasi-convexity, minimum at `0` | `Papers.«arxiv_2012_14568».quasiconvexOn_univ_iff_Icc`, `Papers.«arxiv_2012_14568».QuasiconvexOn.apply_zero_le_of_even` | `Defs.lean` |
| Lemma 2.1 (ll. 133–145) | `Papers.«arxiv_2012_14568».Polynomial.quasiconvex_strictMono_atTop_or_strictAnti_atBot` | `UnivariateQuasiconvex.lean` |
| Corollary 2.2 (ll. 233–236) | `Papers.«arxiv_2012_14568».Polynomial.eq_C_of_quasiconvex_bddAbove`, `Papers.«arxiv_2012_14568».Polynomial.eval_eq_const_of_quasiconvex_bddAbove` | `UnivariateQuasiconvex.lean` |
| Corollary 2.3 (ll. 239–247) | `Papers.«arxiv_2012_14568».MvPolynomial.evalEuclidean_add_smul_const_of_quasiconvex` | `UnivariateQuasiconvex.lean` |
| Corollary 2.4 (ll. 279–287) | `Papers.«arxiv_2012_14568».MvPolynomial.constancySubspace`, `Papers.«arxiv_2012_14568».MvPolynomial.coe_constancySubspace_of_quasiconvex`, `Papers.«arxiv_2012_14568».MvPolynomial.mem_constancySubspace_iff` | `UnivariateQuasiconvex.lean` |
| Definition 2.5 (ll. 305–310) & symmetry (ll. 312–316) | `Papers.«arxiv_2012_14568».MvPolynomial.concordantOrder`, `Papers.«arxiv_2012_14568».MvPolynomial.concordantOrder_symm` | `Concordance.lean` |
| Proof of Thm. 2.6: orthogonal split & $r = 0$ unlinking (ll. 335–354) | `Papers.«arxiv_2012_14568».MvPolynomial.splitH₁`, `splitH₂`, `splitH₃`, `Papers.«arxiv_2012_14568».MvPolynomial.areUnlinked_of_concordantOrder_eq_zero` | `Concordance.lean` |
| Proof of Thm. 2.6: $r > 0 \implies \mathrm{Cov}(U(X), V(X)) > 0$ (ll. 340–342, 356–449) | `Papers.«arxiv_2012_14568».ProbabilityTheory.covariance_evalEuclidean_pos_of_concordantOrder_pos` | `CovariancePositivity.lean` |
| Theorem 2.6 (ll. 318–328) | `Papers.«arxiv_2012_14568».ProbabilityTheory.unlinking_of_cov_eq_zero`, `Papers.«arxiv_2012_14568».ProbabilityTheory.unlinking_randomVector_of_cov_eq_zero` | `Unlinking.lean` |
| Remark 2.7 (ll. 452–458) | `Papers.«arxiv_2012_14568».ProbabilityTheory.unlinking_of_cov_eq_zero_of_even_quasiconvex` | `Unlinking.lean` |
| Theorem 1.1 (ll. 112–114) | `Papers.«arxiv_2012_14568».ProbabilityTheory.unlinking_of_indepFun_hasLaw`, `Papers.«arxiv_2012_14568».ProbabilityTheory.unlinking_of_indepFun_stdGaussian`, `Papers.«arxiv_2012_14568».ProbabilityTheory.uConjectureAt_of_even_quasiconvex` | `Unlinking.lean` |
| Proof step disproof (ll. 366, 412, 416–418) | `Papers.«arxiv_2012_14568».ErrataCounterexample.uStarErr_not_quasiconvex`, `Papers.«arxiv_2012_14568».ErrataCounterexample.uStarErr_sublevel_not_convex` | `ErrataCounterexample.lean` |
| Non-convex witness & sharpness of hypotheses | `Papers.«arxiv_2012_14568».Witnesses.fWit_gWit_unlinked`, `Papers.«arxiv_2012_14568».Witnesses.evenSharp_not_unlinked`, `Papers.«arxiv_2012_14568».Witnesses.qcSharp_not_unlinked` | `Witnesses.lean` |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.«arxiv-2012.14568»'
```
