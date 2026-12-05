# Formalization of arXiv:2012.04909v1 (*3-D Dynamic UAV Base Station Location Problem*)

## Formalization Notes

Six mathematical statement discrepancies in `arXiv:2012.04909v1` are documented with compiling Lean counterexamples on physical suburban carriers and amended theorems in [Formalization Notes](#formalization-notes).

Formalized source: Cihan Tugrul Cicek, Zuo-Jun Max Shen, Hakan Gultekin, and Bulent Tavli,
*3-D Dynamic UAV Base Station Location Problem*, `arXiv:2012.04909v1`
(`arxiv.tex`).

Each entry below identifies a compiled-text mathematical discrepancy under the paper's own standing
assumptions, documents a compiling Lean 4 counterexample on the paper's physical suburban carriers
satisfying all remaining assumptions of the source, and records the corresponding repaired
formulation and proved theorem under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2012_04909`. Minor notational conventions requiring no
added statement hypotheses are collected in the final section.

---

### 1. Altitude Unimodality Direction of the Path-Loss Function

- **Source location**: `arxiv.tex` (`arXiv:2012.04909v1`),
  Section 3.2, line 191:
  *"given the horizontal distance, the loss monotonically increases up to a certain point as the
  altitude increases, then monotonically decreases."*
- **Note**: For fixed horizontal distance $r > 0$ under the paper's suburban parameters
  ($\eta = 2$, $\alpha = 4.88$, $\beta = 0.43$, $\phi_{\mathrm{LoS}} = 0.1$,
  $\phi_{\mathrm{NLoS}} = 21$, $f = 2 \times 10^9\text{ Hz}$, $c = 3 \times 10^8\text{ m/s}$) on the
  operating domain $Q \times S$, the free-space term $10\eta\log_{10}\sqrt{r^2 + H^2}$ grows without
  bound as $H \to +\infty$, while the S-curve LoS probability term improves rapidly at moderate
  altitudes before saturating. Consequently, $H \mapsto L(r, H)$ decreases first to an optimal
  altitude and then increases rather than increasing then decreasing. Specifically, at $r = 450\text{ m}$
  ($y = (500, 500) \in S$ and $x(H) = (950, 500, H) \in Q$ for $H \in \{51, 260, 499\}$),
  $L(x(260), y) < L(x(51), y)$ and $L(x(260), y) < L(x(499), y)$.
- **Compiled Lean counterexamples** (`namespace Papers.arxiv_2012_04909`):
  - `suburban_pathLoss_not_inc_then_dec_in_altitude` (`SystemModel.lean`)
  - `pathLoss_tendsto_atTop_altitude` (`SystemModel.lean`)
- **Amended theorems**:
  - `pathLoss_strictMono_horizDist` and `exists_radius_coveredSet_eq_closedBall`
    (`SystemModel.lean`), proving Proposition 1 solely from horizontal-distance monotonicity and
    fixed-altitude radial growth.

---

### 2. Omitted User Weight Factor $w_i$ in $\kappa_{it}$

- **Source location**: `arxiv.tex` (`arXiv:2012.04909v1`),
  Section 4, line 237 (referring to line 231).
- **Note**: Expanding
  $$w_i \frac{d_{it} - L(x_t, y_{it})}{d_{it} - L^-} z_{it} = \nu_{it} z_{it} - \kappa_{it} z_{it} L(x_t, y_{it})$$
  in line 230 gives $\nu_{it} = w_i d_{it} / (d_{it} - L^-)$ and
  $\kappa_{it} = w_i / (d_{it} - L^-)$. Line 237 writes $\kappa_{it} = 1 / (d_{it} - L^-)$,
  omitting the user weight $w_i$. On the physical suburban channel `pathLoss suburbanChannel` and
  `relocDist` at $(750, 750, 100) \in Q$ and $(750, 750) \in S$ with benchmark weight $w_i = 0.5$,
  MSLT $d_{it} = 105$, $L^- = 70$, and $z_{it} = 1$, the true fractional coverage objective
  `binaryObj` is strictly positive, whereas `binaryObjNuKappaPaper` using $\kappa_{it}^{\mathrm{paper}}$
  is strictly negative.
- **Compiled Lean counterexample** (`namespace Papers.arxiv_2012_04909`):
  - `suburban_kappaParamPaper_ne_binaryObj` (`DiscreteFormulation.lean`)
- **Amended definition and theorem**:
  - `kappaParam w d Lmin := w / (d - Lmin)` (`DiscreteFormulation.lean`)
  - `binaryObj_eq_nu_kappa` (`DiscreteFormulation.lean`)

---

### 3. Insufficient Big-$M$ Choice $M = L^+ - L^-$ in Linearization Constraints

- **Source location**: `arxiv.tex` (`arXiv:2012.04909v1`),
  Section 4, line 237 and Eq. (7) (line 244).
- **Note**: Line 237 suggests $M = L^+ - L^-$ as a valid Big-$M$ constant. While
  $L^+ - L^-$ bounds $L(x_t, y_{it}) - d_{it}$ when $d_{it} \ge L^-$, Eq. (7)
  requires $s_{it} \le M z_{it}$ while Eq. (9) requires $s_{it} \ge L(x_t, y_{it})$
  when $z_{it} = 1$, forcing $M \ge L(x_t, y_{it})$. On the physical suburban channel
  `pathLoss suburbanChannel` with verified box bounds $L^- = 70$ and $L^+ = 131$ on $Q \times S$
  ($M = L^+ - L^- = 61$), at $(750, 750, 100) \in Q$ and $(750, 750) \in S$ with $d_{it} = 105$,
  the user is covered ($L(x_0, y_{00}) \le 82 < 105$, $z_{00} = 1$), yet $L(x_0, y_{00}) > 78 > 61$,
  so no $s_{00} \in \mathbb{R}$ satisfies all constraints of `3MCLP_D`.
- **Compiled Lean counterexamples** (`namespace Papers.arxiv_2012_04909`):
  - `not_isLinearizedFeasible_of_lt_at_one` (`DiscreteFormulation.lean`)
  - `suburban_bigM_diff_infeasible_at_z_one` (`DiscreteFormulation.lean`)
- **Amended theorems**:
  - `isLinearizedFeasible_canonical_of_bounds`, `max_linearizedObj_eq_discreteObj`,
    `suburban_canonical_linearized_feasible`, and `suburban_max_linearizedObj_eq_discreteObj`
    (`DiscreteFormulation.lean`, requiring $M \ge L^+$ when $L^- \ge 0$, instantiated with
    $L^- = 70$ and $M = 131$ on `pathLoss suburbanChannel`).

---

### 4. Non-Convexity of $\log_{10}\|x_t - y_{it}\|$ in 3-D and Direction of Relaxation `(P_2')`

- **Source location**: `arxiv.tex` (`arXiv:2012.04909v1`),
  Section 4.1, lines 296–308.
- **Note**:
  1. Line 308 states that the logarithmic terms $\omega_{5,it}\log_{10}(\|x_t - y_{it}\|)$ are
     convex when $\omega_{5,it} < 0$ and concave when $\omega_{5,it} \ge 0$, reasoning from the
     univariate concavity of $r \mapsto \log_{10} r$. However, composing $\log_{10}$ with the
     Euclidean norm $x \mapsto \|x - y\|$ in $\mathbb{R}^3$ yields a function that is neither
     concave nor convex on $Q$: holding $x_2 = 100$ fixed and averaging $(700, 750, 100)$ with
     $(800, 750, 100)$ violates concavity, while holding horizontal coordinates fixed at
     $(750, 750)$ and averaging $x_2 = 100$ with $x_2 = 300$ violates convexity.
  2. Lines 296–300 relax `(P_2)` to `(P_2')` by replacing the LoS probability term
     $B / (1 + \alpha e^{-\beta(\theta - \alpha)})$ with $B < 0$ (decreasing path loss everywhere).
     Because $\omega_{3,it} = \lambda_{it} - \vartheta_{it} - \delta_{it}$ is unrestricted in sign,
     `(P_2')` provides a valid upper bound for `(P_2)` when $\omega_{3,it} \le 0$ everywhere,
     whereas when $\omega_{3,it} > 0$ at any cell `(P_2')` strictly underestimates `(P_2)`.
- **Compiled Lean counterexamples** (`namespace Papers.arxiv_2012_04909`):
  - `not_concaveOn_logb_norm_paperRegionQ` (`LagrangianDecomposition.lean`)
  - `not_convexOn_logb_norm_paperRegionQ` (`LagrangianDecomposition.lean`)
  - `suburban_p2Prime_lt_p2_at_positive_omega3` and `suburban_p2Prime_lt_p2_witness`
    (`LagrangianDecomposition.lean`)
- **Amended theorems**:
  - `strictConcaveOn_logb_ten_Ioi`, `concaveOn_pos_mul_logb_ten_Ioi`, and
    `convexOn_neg_mul_logb_ten_Ioi` (`LagrangianDecomposition.lean`, establishing the univariate
    radial curvature)
  - `p2Obj_le_p2PrimeObj_of_nonpos` (`LagrangianDecomposition.lean`) and `lossLoS_lt_pathLoss`
    (`SystemModel.lean`)

---

### 5. Joint Concavity of $\Omega_C(h, A)$ and Hessian Entry Sign (Lemma 1)

- **Source location**: `arxiv.tex` (`arXiv:2012.04909v1`),
  Section 5.1, Lemma 1, lines 393–408.
- **Note**: Lemma 1 claims that $\Omega_C(h, A)$ is jointly concave in $(h, A)$, writing
  a negative sign on the $(1, 1)$ Hessian entry $\partial^2 \Omega_C / \partial h^2$. Differentiating
  $\partial \Omega_C / \partial h = -(20 \eta w A^{3/2}) / (3 \ln(10) \sqrt{\pi}(d - L^-) h)$ with
  respect to $h > 0$ cancels the minus sign and yields
  $$\frac{\partial^2 \Omega_C}{\partial h^2} = +\frac{20 \eta w A^{3/2}}{3 \ln(10) \sqrt{\pi}(d - L^-) h^2} > 0$$
  for all $\eta, w, A, h > 0$ and $d > L^-$. Therefore $h \mapsto \Omega_C(h, A)$ is strictly
  convex on $(0, \infty)$, the true Hessian determinant is strictly negative at every interior
  point with $\overline{L}(h) \ge 0$, and $\Omega_C$ is not jointly concave on any nondegenerate
  rectangle $[h_1, h_2] \times [0, \infty)$ (including the suburban benchmark on
  $(50, 500) \times [0, \infty)$). Concavity holds in $A$ for each fixed altitude $h$, which is
  all that is needed to derive the optimal area $A^*(h)$ (Eq. (15)) and monotone
  min-altitude optimum (Eq. (16)).
- **Compiled Lean counterexamples** (`namespace Papers.arxiv_2012_04909`):
  - `hasDerivAt_caObj_altitude_second` and `deriv_deriv_caObj_altitude` (`ContinuumApprox.lean`)
  - `caObjHessian_zero_zero_pos` and `caObjHessian_det_neg` (`ContinuumApprox.lean`)
  - `strictConvexOn_caObj_altitude` (`ContinuumApprox.lean`)
  - `not_concaveOn_caObj` and `not_concaveOn_caObj_suburban` (`ContinuumApprox.lean`)
- **Amended theorems**:
  - `concaveOn_caObj_area` and `strictConcaveOn_caObj_area` (`ContinuumApprox.lean`)
  - `caObj_le_optCaObj`, `caObj_eq_optCaObj_iff`, `optCaObj_lt_of_lt_altitude`, and
    `suburban_optCaObj_lt_of_lt_altitude` (`ContinuumApprox.lean`)

---

### 6. Algorithm 1 `(P_2')`-Based Upper Bound and Stopping Criterion

- **Source location**: `arxiv.tex` (`arXiv:2012.04909v1`),
  Section 4.1, lines 321 and 332–337 (Algorithm 1).
- **Note**: In each iteration, Algorithm 1 sets
  $\mathbf{X}_k \leftarrow \arg\max_{\mathbf{X}\in Q^T} \Omega_{\mathrm{P}_2}'(\mathbf{X})$
  (solving the LoS-relaxed subproblem `(P_2')`), evaluates
  $\Omega_{\mathrm{LR}}(\mathbf{X}_k,\mathbf{Z}_k,\mathbf{S}_k,\lambda,\vartheta,\delta)$,
  updates $\Omega_{\mathrm{UB}} \leftarrow \min(\Omega_{\mathrm{UB}}, \Omega_{\mathrm{LR}})$,
  claims that $\Omega_{\mathrm{UB}}$ provides an upper bound on `(3MCLP_D)`, and terminates when
  $\Omega_{\mathrm{UB}} = \Omega(\mathbf{X}_k)$. Even when $\omega_{3,it} < 0$ everywhere
  (where $\Omega_{\mathrm{P}_2'} \ge \Omega_{\mathrm{P}_2}$ pointwise), a global maximizer
  $\mathbf{X}_k$ of $\Omega_{\mathrm{P}_2}'$ need not maximize $\Omega_{\mathrm{P}_2}$, so
  evaluating $\Omega_{\mathrm{LR}}$ at $\mathbf{X}_k$ can fall strictly below the optimal
  objective of `(3MCLP_D)` and satisfy the stopping test $\Omega_{\mathrm{UB}} = \Omega_D(\mathbf{X}_k)$
  strictly below optimum. On the physical suburban channel `pathLoss suburbanChannel` and
  `relocDist` (`n = 1`, `T = 1`, `x0 = xEnd = (950, 500, 51) ∈ Q`, `Y = (500, 500) ∈ S`,
  `D = 140`, `w = 1`, `Lmin = 70`, `M = 131`, `p = 45/100000`, `λ = 0`, `ϑ = 1/70`, `δ = 0`,
  so `ω₃ = -1/70 < 0`), `Xk = (950, 500, 51)` globally maximizes `p2PrimeObj` over `Q`, Table 1
  selects `Zk = 1, Sk = 131`, and `ub = lagrangianObj Xk Zk Sk = discreteObj Xk`, yet
  `Xs = (950, 500, 187) ∈ Q` satisfies `discreteObj Xk < discreteObj Xs`.
- **Compiled Lean counterexample** (`namespace Papers.arxiv_2012_04909`):
  - `suburban_lda_p2Prime_ub_fails` (`LagrangianDecomposition.lean`)
- **Amended theorems**:
  - `lagrangianObj_ge_discreteObj_of_p2_opt`, `lda_updateUB_stopping_optimal`, and
    `suburban_lagrangian_upper_bound` (`LagrangianDecomposition.lean`, requiring exact
    `(P_2)`-optimality of `XOpt`)
  - `lagrangianObj_p2Prime_gap_ge_discreteObj` (`LagrangianDecomposition.lean`, adding an explicit
    gap bound `gap ≥ p2PrimeObj XOpt - p2Obj XOpt` when `XOpt` only maximizes `(P_2')`)

---

### Minor Formalization Notes

- **Vertical overhead elevation angle (`Section 3.2`, line 179)**: Writing
  $\theta(x, y) = (180/\pi)\arctan(H(x,y)/r(x,y))$ encounters $0/0$ or $H/0$ directly beneath the
  UAV at $r = 0$. `elevAngleDeg` uses $90 - (180/\pi)\arctan(r/H)$ for $H > 0$, agreeing
  identically with $(180/\pi)\arctan(H/r)$ on $r > 0$ (`elevAngleDeg_eq_arctan_div`) while
  remaining continuous at $r = 0$ (`elevAngleDeg_zero_horiz`).
- **Positivity condition $d > L^-$ in Lemma 1 (`Section 5.1`, line 407)**: Line 407 states
  $d \ge L^-$, whereas lines 206 and 383 require $d > L^-$ for division by $d - L^-$ to be
  well-defined.
- **Line 267 variable count, line 306 index, and line 336 stopping objective notation (`Section 4.1`)**:
  Line 267 counts `6nT` constraints in `(3MCLP_LR)`, consisting of `nT` binary restrictions
  (Eq. (6)), `2nT` auxiliary bounds (Eqs. (7) and (10): `s_{it} ≤ M z_{it}` and `s_{it} ≥ 0`),
  and `3nT` dual nonnegativity constraints (Eq. (11): `\lambda_{it}, \vartheta_{it}, \delta_{it} ≥ 0`);
  line 306 writes $t \in T$ for $t \in \mathcal{T}$; Algorithm 1 line 336 writes
  $\Omega_{\mathrm{UB}} = \Omega(X_k)$ where the discrete primal objective $\Omega_D(X_k)$ is
  intended.
- **Fig. 3 `\theta_{kj}` force decomposition and Section 6 computational benchmarks**:
  Section 5.2 (Fig. 3, line 440) decomposes the regularization step on
  `x_k` and `x_j` into horizontal magnitude `\rho \cos \theta_{kj}` and vertical magnitude
  `\rho \sin \theta_{kj}`, which coincides identically with the 3-D unit-direction contraction
  `movePairCloser` (`angleRepulsionForce_eq_smul`, `movePairCloser_eq_angleRepulsion`); the
  pointwise footprint/altitude search (`exists_isMaxOn_heteroOptVal_compact`,
  `heteroOptVal_joint_max_at_min_altitude`), boundary-violation restoring force
  (`boundaryViolationForce`), and `\mathcal{P}`-probabilistic pair selection (`maxRelocConsecPair`,
  `probPairSelect`, `pairSelectWeight`) are formalized directly in
  `HeterogeneousRegularization.lean`. Section 6 (lines 478–715) reports
  Python/BARON solver runs and Monte Carlo simulation tables on the formalized Section 6.1
  operating sets `paperRegionQ`, `paperRegionS`, and channel `suburbanChannel`.

## Source & Attribution

- **Title**: *3-D Dynamic UAV Base Station Location Problem*
- **Author(s)**: Cihan Tugrul Cicek, Zuo-Jun Max Shen, Hakan Gultekin, Bulent Tavli
- **Copyright**: Copyright © 2020 Cihan Tugrul Cicek, Zuo-Jun Max Shen, Hakan Gultekin, Bulent Tavli (retained under CC BY 4.0)
- **Source**: [`arXiv:2012.04909v1`](https://arxiv.org/abs/2012.04909) (`arxiv.tex`), DOI [`10.1287/ijoc.2020.1034`](https://doi.org/10.1287/ijoc.2020.1034)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is and without warranties of any kind (see Section 5 of the [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint `arXiv:2012.04909v1`, translating and verifying the mathematical definitions, propositions, lemmas, algorithms, and errata repairs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all mathematical models, definitions, propositions, lemmas, algebraic/Lagrangian reformulations, closed-form optima, regular-disc geometry, Fig. 3 `\theta_{kj}` force geometry, boundary-violation restoring forces, `\mathcal{P}`-probabilistic pair selection, and iterative algorithm invariants in Cicek, Shen, Gultekin, and Tavli (*3-D Dynamic UAV Base Station Location Problem*, `arXiv:2012.04909v1`, stopping at `\end{document}` in `arxiv.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no external axiomatized pillars or unproven conjectures assumed. All declarations live strictly inside `namespace Papers.arxiv_2012_04909`.

All deterministic operating sets and channel parameters from Section 6.1 (`paperRegionQ`, `paperRegionS`, `suburbanChannel`) are formalized directly; Section 6 otherwise consists of empirical Python/BARON solver runs and Monte Carlo simulation tables rather than mathematical theorems.

Built on `Mathlib` and `TauCeti` (`TauCeti.MeasureTheory.Integral.PolarCoord`).

## Module Map

| Module | Scope |
|:--- |:--- |
| [`Papers.arxiv_2012_04909`](Papers/arxiv_2012_04909/) | Top-level paper umbrella re-exporting all five submodules |
| [`SystemModel.lean`](Papers/arxiv_2012_04909/SystemModel.lean) | Section 3, Proposition 1, & Section 6.1: 3-D projections (`horizProj`, `horizProjCLM`, `vertProjCLM`, `horizDist`, `vertDist`), continuous elevation angle (`elevAngleDeg`), Al-Hourani path loss (`AirToGroundChannel`, `pathLoss`, `suburbanChannel`), radial monotonicity, convex & bounded operating regions (`paperRegionS`, `paperRegionQ`), box bounds `70 < pathLoss < 131`, Section 3.2 altitude-unimodality refutation (`suburban_pathLoss_not_inc_then_dec_in_altitude`), and Proposition 1 regular-disc theorem (`exists_radius_coveredSet_eq_closedBall`, `exists_pos_radius_coveredSet_eq_closedBall`) |
| [`DiscreteFormulation.lean`](Papers/arxiv_2012_04909/DiscreteFormulation.lean) | Section 4: relocation distance (`trajExtend`, `relocDist`, `convexOn_relocDist`), `3MCLP_D` (`coverageLevel`, `coveredUsers`, `discreteObj`, `binaryObj`), Big-$M$ McCormick exactness & sharpness (`linearizedObj`, `IsLinearizedFeasible`, `max_linearizedObj_eq_discreteObj`, `not_isLinearizedFeasible_of_lt_at_one`), `\kappa` formula equivalence, and real-carrier suburban instantiations/counterexamples (`suburban_canonical_linearized_feasible`, `suburban_kappaParamPaper_ne_binaryObj`, `suburban_bigM_diff_infeasible_at_z_one`) |
| [`LagrangianDecomposition.lean`](Papers/arxiv_2012_04909/LagrangianDecomposition.lean) | Section 4.1: Lagrangian relaxation `3MCLP_LR` (`omega1`–`omega5`, `lagrangianObj`, `p1Obj`, `p2Obj`), weak duality (`linearizedObj_le_lagrangianObj`), Table 1 closed-form `(P_1)` optimum (`p1OptZ`, `p1OptS`, `p1Obj_le_p1Opt`, `p1Obj_p1Opt_eq`), LoS relaxation `(P_2')` (`p2PrimeObj`, `posCoeffUsers`, `negCoeffUsers`), 3-D non-convexity refutations (`not_concaveOn_logb_norm_paperRegionQ`, `not_convexOn_logb_norm_paperRegionQ`), Algorithm 1 bounds & `(P_2')` counterexample (`LDAIterate`, `ldaSubgradProject`, `lda_updateUB_stopping_optimal`, `lagrangianObj_ge_discreteObj_of_p2_opt`, `lagrangianObj_p2Prime_gap_ge_discreteObj`, `suburban_lda_p2Prime_ub_fails`), and suburban witnesses (`suburban_lagrangian_upper_bound`, `suburban_p2Prime_lt_p2_witness`, `suburban_joint_inhabited`) |
| [`ContinuumApprox.lean`](Papers/arxiv_2012_04909/ContinuumApprox.lean) | Section 5.1: exact disc average Euclidean distance in `ℂ` and `EuclideanSpace ℝ (Fin 2)` (`avgDist_closedBall_fin2`, `coveredSet_avgDist_eq`), homogeneous CA model (`losLoss`, `losLoss_eq_lossLoS_overhead`, `caObj`), exact partial derivatives & Hessian (`caObjHessian`), Lemma 1 concavity refutation & altitude convexity (`not_concaveOn_caObj_suburban`, `strictConcaveOn_caObj_area`), and closed-form optimum (`optServiceArea`, `optCaObj`, `caObj_le_optCaObj`, `caObj_eq_optCaObj_iff`, `optCaObj_lt_of_lt_altitude`, `suburban_optCaObj_lt_of_lt_altitude`) |
| [`HeterogeneousRegularization.lean`](Papers/arxiv_2012_04909/HeterogeneousRegularization.lean) | Section 5.2: heterogeneous local CA model (`heteroLocalObj`, `heteroOptVal`, `heteroLocalObj_le_opt`, `heteroLocalObj_eq_opt_iff`, `exists_isMaxOn_heteroOptVal_compact`, `exists_isMaxOn_heteroOptVal_finset`, `heteroOptVal_joint_max_at_min_altitude`, `suburban_heteroLocalObj_le_opt`, `caTotalCoverage`, `scaledArea`), Fig. 3 `\theta_{kj}` force equivalence (`pairElevAngle`, `angleRepulsionForce`, `movePairCloser_eq_angleRepulsion`), boundary-violation force (`boundaryViolationForce`, `boundaryViolationForce_eq_zero_of_inside`), `\mathcal{P}`-probabilistic pair selection (`maxRelocConsecPair`, `probPairSelect`, `pairSelectWeight`, `sum_pairSelectWeight_eq_one`), Algorithm 2 trajectory regularization (`CAIterate`, `caInit`, `movePairCloser`, `movePairCloser_mem_paperRegionQ`, `movePairCloser_dist_eq`, `regStep`, `regRun`, `regRun_noImprove_of_le`), and discrete suburban improvement witness (`suburban_regStep_improves_discreteObj`) |

## Source-to-Lean Correspondence

All Lean declarations below lie in `namespace Papers.arxiv_2012_04909`.

| Source Location (`arxiv.tex`) | Content | Key Lean Declarations |
|:--- |:--- |:--- |
| Section 3.1 (L144–172) | Service region `S`, flight box `Q`, coverage set `C_t(x_t)` | `paperRegionS`, `convex_paperRegionS`, `isBounded_paperRegionS`, `paperRegionQ`, `convex_paperRegionQ`, `isBounded_paperRegionQ`, `coveredUsers` |
| Section 3.2, Eq. (1) (L173–192) | Horizontal/vertical projections, elevation angle, Al-Hourani path loss, boundedness, monotonicity | `horizProjCLM`, `vertProjCLM`, `horizDist`, `vertDist`, `elevAngleDeg`, `AirToGroundChannel`, `pathLoss`, `pathLoss_bounds_of_mem_box`, `pathLoss_strictMono_horizDist`, `suburban_pathLoss_not_inc_then_dec_in_altitude` |
| Section 4, Eqs. (2)–(10) (L193–251) | Relocation convexity, `3MCLP_D`, binary & linearized formulations | `relocDist`, `convexOn_relocDist`, `discreteObj`, `isGreatest_binaryObj_eq_discreteObj`, `linearized_exact_s`, `max_linearizedObj_eq_discreteObj`, `suburban_kappaParamPaper_ne_binaryObj`, `suburban_bigM_diff_infeasible_at_z_one` |
| Section 4.1, Eq. (11), Table 1, Eq. (12), Algorithm 1 (L252–353) | Lagrangian decomposition, Table 1 `(P_1)` solution, `(P_2')`, Algorithm 1 bounds | `lagrangianObj_eq_p1_add_p2_add_const`, `linearizedObj_le_lagrangianObj`, `p1Opt_optimal`, `p1Obj_p1Opt_eq`, `p2PrimeObj_eq_pos_add_neg`, `not_concaveOn_logb_norm_paperRegionQ`, `not_convexOn_logb_norm_paperRegionQ`, `suburban_p2Prime_lt_p2_witness`, `lda_updateUB_stopping_optimal`, `lagrangianObj_ge_discreteObj_of_p2_opt`, `lagrangianObj_p2Prime_gap_ge_discreteObj`, `suburban_lda_p2Prime_ub_fails`, `suburban_joint_inhabited` |
| Section 5.1, Proposition 1, Eqs. (13)–(16) (L362–418) | Regular disc coverage, average distance `(2/3)√(A/π)`, Hessian & Lemma 1, closed-form `A*(h)` | `coveredSet_eq_empty_of_lt_center`, `exists_radius_coveredSet_eq_closedBall`, `avgDist_closedBall_fin2`, `coveredSet_avgDist_eq`, `caObjHessian_det_neg`, `not_concaveOn_caObj_suburban`, `strictConcaveOn_caObj_area`, `caObj_le_optCaObj`, `caObj_eq_optCaObj_iff`, `optCaObj_lt_of_lt_altitude` |
| Section 5.2, Eq. (17), Fig. 3, Algorithm 2 (L419–477) | Local heterogeneous CA problem, footprint/altitude maximization, Fig. 3 `\theta_{kj}` forces, altitude scaling, boundary-violation force, `\mathcal{P}`-probabilistic pair selection, Algorithm 2 regularization | `heteroLocalObj_le_opt`, `exists_isMaxOn_heteroOptVal_compact`, `heteroOptVal_joint_max_at_min_altitude`, `suburban_heteroLocalObj_le_opt`, `caTotalCoverage_eq_mul_sum`, `scaledArea_eq_ratio`, `movePairCloser_eq_angleRepulsion`, `boundaryViolationForce_eq_zero_of_inside`, `maxRelocConsecPair_isMax`, `sum_pairSelectWeight_eq_one`, `movePairCloser_dist_eq`, `movePairCloser_mem_paperRegionQ`, `regStep_bestObj_mono`, `regRun_noImprove_of_le`, `suburban_regStep_improves_discreteObj` |
| Section 6.1 (L482) | Suburban parameters `(η, α, β, φ_LoS, φ_NLoS, f, c)` and `Q × S` domain | `suburbanChannel`, `suburban_pathLoss_bounds`, `suburban_canonical_linearized_feasible`, `suburban_lagrangian_upper_bound`, `suburban_lda_p2Prime_ub_fails`, `suburban_joint_inhabited`, `suburban_p2Prime_lt_p2_at_positive_omega3` |
