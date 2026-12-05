# Formalization of "On a Security vs Privacy Trade-off in Interconnected Dynamical Systems"

## Formalization Notes

All formal statements in `Papers/arxiv_2006_13416/` match the compiled LaTeX source
`main.tex` (`arXiv:2006.13416v1`) verbatim, with two
connected unguarded positive-semidefinite/singular generalizations repaired and verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

### 1. Generalized Rayleigh-Quotient Bounds for Singular Pairs (Lemma A.4, `main.tex:1620-1641`)

- **Statement in `arXiv:2006.13416v1`**: Appendix Lemma A.4 (`main.tex:1620-1627`)
  asserts that whenever $M_1 \ge M_2 \ge 0$ and $\lambda \ge 0$, the maximum and minimum
  values of $J(x) = x^T M_1 x$ subject to $x^T M_2 x = \lambda$ equal $\lambda \mu_{\max}$
  and $\lambda \mu_{\min}$, where $\mu_{\max}$ and $\mu_{\min}$ are the largest and smallest
  generalized eigenvalues of $(M_1, M_2)$.
- **Issue**: Without an invertibility hypothesis ($M_2 > 0$) or a null-space compatibility
  condition ($M_2 \ne 0$ and $\ker M_2 \subseteq \ker M_1$), the stated bounds fail in two ways
  when $M_2$ is singular:
  1. If $M_1 = \mathrm{diag}(2, 1)$, $M_2 = \mathrm{diag}(1, 0)$, and $\lambda = 1$, then
     $0 \le M_2 \le M_1$ and the unique real generalized eigenvalue of $(M_1, M_2)$ is
     $\mu = 2$, yet $x = [1, t]^T$ satisfies $x^T M_2 x = 1$ with $x^T M_1 x = 2 + t^2$,
     so the constrained quadratic form is unbounded above.
  2. If $M_1 = \mathrm{diag}(2, 0)$ and $M_2 = \mathrm{diag}(1, 0)$, then $0 \le M_2 \le M_1$,
     yet $\det(M_1 - \mu M_2) = 0$ for every $\mu \in \mathbb{R}$, so neither $\mu_{\min}$
     nor $\mu_{\max}$ exists as a finite extremum of generalized eigenvalues.
- **Formalized counterexamples and adjusted formulations (`Papers/arxiv_2006_13416/Appendix.lean`)**:
  - `Papers.arxiv_2006_13416.qcqp_singular_unbounded_counterexample` and
    `Papers.arxiv_2006_13416.qcqp_common_nullspace_counterexample` establish both failures
    under standard Lean axioms.
  - `Papers.arxiv_2006_13416.qcqp_posDef_bounds` and
    `Papers.arxiv_2006_13416.qcqp_posDef_attainment` prove the sharp generalized-eigenvalue
    bounds and attainment when $M_2 > 0$.
  - `Papers.arxiv_2006_13416.qcqp_posSemidef_subspace` proves the sharp positive-semidefinite
    repair under $M_2 \ne 0$ and $\ker M_2 \subseteq \ker M_1$ (with attainment in
    $\mathrm{Im}(M_2)$).

### 2. Upper Generalized-Eigenvalue SNR Bound (Theorem 5.1 (ii), `main.tex:1150-1166`)

- **Statement in `arXiv:2006.13416v1`**: Theorem 5.1 (`main.tex:1150-1166`)
  invokes Appendix Lemma A.4 to conclude in `(ii)` (Eq. (34),
  `main.tex:1159`) that
  $$\lambda^{(2)} \mu_{\max} \ge \lambda^{(1)} \ge \lambda^{(2)} \mu_{\min} \ge \lambda^{(2)},$$
  where $\mu_{\max}$ and $\mu_{\min}$ are the largest and smallest generalized eigenvalues of
  $(\Lambda^{(1)}, \Lambda^{(2)})$.
- **Issue**: While $q^{(1)} \ge q^{(2)}$, $\Lambda^{(1)} \ge \Lambda^{(2)}$, and
  $\lambda^{(1)} \ge \lambda^{(2)}$ hold unconditionally, when $q^{(2)} < T n_1$ the matrix
  $\Lambda^{(2)}$ can have a nontrivial null space strictly larger than $\ker \Lambda^{(1)}$.
  For any attack vector $a \in \ker \Lambda^{(2)} \setminus \ker \Lambda^{(1)}$, one has
  $\lambda^{(2)} = 0 < \lambda^{(1)}$, so $\lambda^{(2)} \mu_{\max} \ge \lambda^{(1)}$ fails
  for every $\mu_{\max} \in \mathbb{R}$.
- **Formalized counterexample and adjusted formulations (`Papers/arxiv_2006_13416/SecurityPrivacyTradeoff.lean`)**:
  - `Papers.arxiv_2006_13416.thm_limit_info_singular_counterexample` constructs an explicit
    2-subsystem interconnected system ($N = 2$, $T = 1$, $n_1 = n_2 = 2$,
    $C_1 = C_2 = B_1 = \Sigma_{w_1} = \Sigma_{v_1} = \Sigma_{v_2} = \Sigma_{x_1(0)} = I_2$,
    $\mathcal{M}_2^{(1)} = (I_2, I_2)$, $\mathcal{M}_2^{(2)} = ([1 \;\; 0], I_1)$) satisfying
    all standing assumptions of Sections 2–5 with $\mathcal{M}_2^{(2)} \ge \mathcal{M}_2^{(1)}$
    and $q^{(1)} = 2 > 1 = q^{(2)}$, for which $a = [0, 1]^T$ gives $\lambda^{(2)} = 0$ and
    $\lambda^{(1)} > 0$.
  - `Papers.arxiv_2006_13416.thm_limit_info_unconditional` proves the unconditional parts
    $q^{(2)} \le q^{(1)}$, $\Lambda^{(2)} \le \Lambda^{(1)}$, and $\lambda^{(2)} \le \lambda^{(1)}$
    for all $a$.
  - `Papers.arxiv_2006_13416.thm_limit_info_posDef` and
    `Papers.arxiv_2006_13416.thm_limit_info_subspace` prove the full four-part chain
    $\lambda^{(2)} \mu_{\max} \ge \lambda^{(1)} \ge \lambda^{(2)} \mu_{\min} \ge \lambda^{(2)}$
    under $\Lambda^{(2)} > 0$ and under $\Lambda^{(2)} \ne 0$ with
    $\ker \Lambda^{(2)} \subseteq \ker \Lambda^{(1)}$ (which covers, for instance,
    same-subspace mechanisms where $q^{(1)} = q^{(2)}$).

### 3. Minor Prose Typo Note (`main.tex:1441`)

- In Section 6 (`main.tex:1440-1441`), the degrees of freedom for Cases 0, 1, and 2 are
  written as "$q^{(0)} = 18, q^{(1)} = 12$ and $q^{(3)} = 6$", where $q^{(3)}$ is a minor
  superscript typo for $q^{(2)}$ (Case 2).

## Source & Attribution

- **Title**: *On a Security vs Privacy Trade-off in Interconnected Dynamical Systems*
- **Author(s)**: Vaibhav Katewa, Rajasekhar Anguluri, Fabio Pasqualetti
- **Copyright**: Copyright © 2020 Vaibhav Katewa, Rajasekhar Anguluri, Fabio Pasqualetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.13416 (`arXiv:2006.13416v1`); arXiv eess.SY (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, lemmas, theorems, corollaries, examples,
and optimization reformulations of Katewa, Anguluri, and Pasqualetti (`arXiv:2006.13416v1`),
together with the supporting noncentral chi-squared detection power monotonicity result of Furman
and Zitikis (2008) in `PaperLib/Analysis/SpecialFunctions/IncompleteGammaQuantile.lean`.

Two connected unguarded positive-semidefinite/singular generalizations in the source paper
(Lemma A.4 at `main.tex:1620-1641` and Theorem 5.1 (ii) at `main.tex:1150-1166`) are
documented with explicit counterexamples and adjusted formulations in
`## Formalization Notes`. In Section 6 (`main.tex:1388-1521`), the analytical swing-equation
dynamics, power-flow Laplacian symmetry/positive-semidefiniteness, zero-order-hold sampled state
and attack matrices ($A = e^{A_c T_s}$, $B^a = (\int_0^{T_s} e^{A_c \tau}\,d\tau) B_c^a$), IEEE
39-bus mechanism definitions $\mathcal{M}^{(0)}, \mathcal{M}^{(1)}, \mathcal{M}^{(2)}$ with
certified ordering $\mathcal{M}^{(2)} \ge \mathcal{M}^{(1)} \ge \mathcal{M}^{(0)}$, noise-only
strict trade-off, and concrete system-level trade-off and counter-trade-off witnesses are
formalized; the random reactance draw $X_{ij} \sim \mathcal{N}(0, 0.01)$ and external MATLAB/CVX
numerical plots (Figures 3, 4, 5, and 6)
are numerical illustrations of these proved theorems.

## Module Structure

- `PaperLib.Analysis.SpecialFunctions.IncompleteGammaQuantile` (`PaperLib/Analysis/SpecialFunctions/IncompleteGammaQuantile.lean`)
  — Furman–Zitikis (2008, Theorem 2.1 and Corollary 3.1) monotonicity of
  $P(s + a, P^{-1}(s, u))$, $Q(s + a, P^{-1}(s, u))$, and noncentral chi-squared right-tail
  detection probability $1 - F_{\chi^2_k(\lambda)}((\chi^2_k)^{-1}(1 - P_F))$ in $k$.
- [`Papers/arxiv_2006_13416/Appendix.lean`](Papers/arxiv_2006_13416/Appendix.lean) — Moore–Penrose pseudoinverse identities, weighted least
  squares (Lemma A.1), Schur complement bound (Lemma A.2), Loewner sandwich
  (Lemma A.3), generalized-eigenvalue QCQP repairs and counterexamples (Lemma A.4),
  and weighted Gram pseudoinverse identity (Lemma A.5).
- [`Papers/arxiv_2006_13416/SystemModel.lean`](Papers/arxiv_2006_13416/SystemModel.lean) — discrete-time interconnected LTI subsystem dynamics,
  block-Toeplitz impulse response $F(Z) = F(I)(I_T \otimes Z)$, control-input elimination,
  privacy mechanisms $\mathcal{M}_i = (S_i, \Sigma_{\tilde{r}_i})$, positive definiteness and
  multivariate Gaussian distributions of local and shared noise vectors.
- [`Papers/arxiv_2006_13416/PrivacyOrdering.lean`](Papers/arxiv_2006_13416/PrivacyOrdering.lean) — single-subsystem ML estimation, estimation
  error covariance $\Sigma_{e_i} = \tilde{H}_i^+$, privacy ordering $\mathcal{M}_i^{(2)} \ge
  \mathcal{M}_i^{(1)}$ (Definition 1) as a reflexive and transitive preorder, 2D threshold
  example ($\alpha \ge 1$), sufficient factor condition (Lemma 4.1), and
  post-processing monotonicity (Lemma 4.2).
- [`Papers/arxiv_2006_13416/AttackDetection.lean`](Papers/arxiv_2006_13416/AttackDetection.lean) — interconnection estimation, orthonormal left
  null-space elimination matrices $M$, undetectable attack subspace condition
  (Lemma 3.1, Eq. (17)) and 2-subsystem example (Example 1, Figure 2), GLRT statistic
  simplification (Lemma 3.2), central and noncentral chi-squared test laws
  (Lemma 3.3), detection probability $P_D(q, \lambda, P_F)$ (Lemma 3.4),
  and simple vs. composite LRT remark (Remark 3).
- [`Papers/arxiv_2006_13416/SecurityPrivacyTradeoff.lean`](Papers/arxiv_2006_13416/SecurityPrivacyTradeoff.lean) — full left null-space basis
  existence, elimination matrix factorization, processed noise comparison, unconditional and
  repaired Theorem 5.1 bounds + counterexample, Theorem 5.2, and strict
  same-subspace / additive-noise trade-offs (Corollary 5.3).
- [`Papers/arxiv_2006_13416/SdpDesignAndExamples.lean`](Papers/arxiv_2006_13416/SdpDesignAndExamples.lean) — Section 5.1 affine trace formulas for
  $\mathrm{Tr}(\Sigma_{e_i})$ and $\mathrm{Tr}(\Lambda^+)$ (Lemma 5.4), exact SDP equivalence (Eq. (39)
  $\leftrightarrow$ Eq. (40)), monotonicity in privacy thresholds $\epsilon_i'$, Section 6
  linearized swing-equation model, IEEE 39-bus privacy mechanism hierarchy, and noise-only
  strict trade-off.
- [`Papers/arxiv_2006_13416/TradeoffWitnesses.lean`](Papers/arxiv_2006_13416/TradeoffWitnesses.lean) — concrete system-level witnesses
  inhabiting both the trade-off regime (`thm_tradeoff_system_witness`) and strict
  counter-trade-off regime (`thm_counter_tradeoff_system_witness`) of Theorem 5.2.
