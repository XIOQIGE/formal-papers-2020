# Point-Based Value Iteration and Approximately Optimal Dynamic Sensor Selection for Linear-Gaussian Processes

Lean 4 formalization of `arXiv:2012.12842v1` (`ACC_extended_version.tex`), proving all mathematical definitions, lemmas, propositions, and theorems of the paper—along with amended formulations and genuine-carrier counterexamples—under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All line numbers and LaTeX labels below refer to the compiled source `ACC_extended_version.tex` (`arXiv:2012.12842v1`). Each mathematical discrepancy identified during formalization is paired with a compiling counterexample on the canonical matrix and value-iteration carriers together with the corresponding amended theorem.

### 1. Empty-Sensor Invariance Under Schur Stability Alone (Section II, L218–219)

- **Source statement**: After introducing $\mathbb{S}_+^n(\gamma)$ and Assumption 1 (L204–206), L218–219 states that by Schur stability of $A$, there always exists a finite $\gamma$ making $\mathbb{S}_+^n(\gamma)$ forward invariant even under the empty sensor selection $S_t = \emptyset$.
- **Mathematical issue**: While a Schur-stable matrix $A$ satisfies $\lim_{t \to \infty} f_\emptyset^t(P_0) = P_\infty$ for each fixed trajectory, forward invariance of the trace ball $\mathbb{S}_+^n(\gamma)$ in one step requires $A P A^\top + W \in \mathbb{S}_+^n(\gamma)$ for *every* $P \in \mathbb{S}_+^n(\gamma)$. When $A$ is Schur stable but non-normal with $\|A\|_2 > 1$, the trace can expand in one step at boundary matrices $P$ with $\mathrm{Tr}(P) = \gamma$, so no finite $\gamma \ge 0$ makes $\mathbb{S}_+^n(\gamma)$ invariant under $S = \emptyset$.
- **Counterexample**: `counterexample_schurStable_empty_invariance` (`InvarianceCounterexamples.lean`), taking $A = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix}$ ($A^2 = 0$, Schur stable), $W = I_2$, $C = 0$, $V = I_2$, `admissible = {∅}`: for $\gamma < 2$, $f(0, \emptyset) = I_2 \notin \mathbb{S}_+^2(\gamma)$, and for $\gamma \ge 2$, $P = \mathrm{diag}(0, \gamma) \in \mathbb{S}_+^2(\gamma)$ satisfies $\mathrm{Tr}(f(P, \emptyset)) = 4\gamma + 2 > \gamma$.
- **Formalized statement**: `exists_hasInvariantPolicy_of_contraction` (`Defs.lean`) establishes `HasInvariantPolicy` for sufficiently large $\gamma$ under the Euclidean contraction condition $A^\top A \preceq \rho I$ ($0 \le \rho < 1$).

### 2. Remark 1 Quantizer $\Theta'(P) \preceq \Theta(P)$ in Dimension $n \ge 2$ (Section IV.B, Remark 1, L350–354)

- **Source statement**: Remark 1 defines the trace-minimal mesh upper bound $\Theta'(P) \in \arg\min_{Q \in \mathbb{M}} \{\mathrm{Tr}(Q) : Q \succeq P\}$ (Eq. (13), L351) and states $\Theta(P) \succeq \Theta'(P) \succeq P$ (L354).
- **Mathematical issue**: Minimizing $\mathrm{Tr}(Q)$ over $Q \in \mathbb{M}$ with $Q \succeq P$ does not determine a unique minimizer satisfying $Q \preceq \Theta(P)$ when $n \ge 2$: off-diagonal rounding differences between a trace minimizer $Q$ and $\Theta(P)$ can make $\Theta(P) - Q$ indefinite.
- **Counterexample**: `counterexample_remark1_thetaPrime_le_theta` (`InvarianceCounterexamples.lean`), with $n = 2$, $\epsilon = 1$, $P = \begin{pmatrix} 2/5 & 51/100 \\ 51/100 & 33/50 \end{pmatrix}$, and $Q' = \mathrm{diag}(2, 1) \in \mathbb{M}$: $Q' \succeq P$ achieves the minimal trace $3$ among all mesh upper bounds $Q \in \mathbb{M}$ with $Q \succeq P$ (tied with matrices such as $\begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix} \preceq \Theta(P)$), yet $\Theta(P) - Q' = \begin{pmatrix} 0 & 1 \\ 1 & 2 \end{pmatrix}$ has determinant $-1 < 0$ and is not positive semidefinite.
- **Formalized statement**: The diagonal-shift quantizer $\Theta''(P) = \epsilon\,\mathrm{round}(\epsilon^{-1} P + t^* I)$ (Eq. (14), L358) genuinely satisfies $P \preceq \Theta''(P) \preceq \Theta(P) \preceq \Omega(P)$ (`posSemidef_quantizerThetaDoublePrime_sub`, `posSemidef_quantizerTheta_sub_quantizerThetaDoublePrime` in `MeshQuantizer.lean`; `posSemidef_operatorOmega_sub_quantizerThetaDoublePrime` in `SuboptimalityBounds.lean`), yielding the Theorem 1 bound for $\Theta''$ (`norm_optimalValFun_sub_quantizerThetaDoublePrime_optimal_le`).

### 3. Literal Quantizer Typo in Eq. (20) (Section V, L466)

- **Source statement**: Following $(\hat{T}J)(P) := \min_S \{c(P, S) + \beta J(\Omega(f(P, S)))\}$ (Eq. (19), L460), Eq. (20) (L466) writes $\hat{J}^*(P) = \min_S \{c(P, S) + \beta \hat{J}^*(\Theta(f(P, S)))\}$ with $\Theta$ in place of $\Omega$.
- **Mathematical issue**: Using $\Theta$ instead of $\Omega$ makes Eq. (20) repeat Eq. (16) (the fixed-point equation for $\bar{J}^*$) rather than characterizing the fixed point $\hat{J}^*$ of $\hat{T}$ used in Proposition 2(iii)–(iv) (L495–529).
- **Counterexample**: `counterexample_literal_upper_bellman_eq` (`InvarianceCounterexamples.lean`) exhibits a $1 \times 1$ system satisfying all standing assumptions and literal $\Omega(f(P, S)) \in \mathbb{M}(\gamma)$, where $\hat{J}^*(0) = 3$ while $c(0, \emptyset) + \beta \hat{J}^*(\Theta(f(0, \emptyset))) = 5/2 \ne 3$.
- **Formalized statement**: `upperBellmanOp_upperOptimalValFun` and `upperOptimalValFun_eq_inf'` (`ValueIteration.lean`) state the fixed-point equation of $\hat{J}^*$ using $\Omega(f(P, S))$.

### 4. Literal Mesh Membership and Existential vs. Uniform $\Omega$-Invariance (Section V.A, L474–477; Propositions 4–6, Theorem 1)

- **Source statement**: Assumption 2 (L474–477) assumes that for every $P \in \mathbb{S}_+^n(\gamma)$ there exists a sensor subset $S$ with $\Omega(f(P, S)) \in \mathbb{M}(\gamma)$. Propositions 4–6 and Theorem 1 apply this assumption in Section V.C–D.
- **Mathematical issue**:
  1. Requiring $\Omega(f(P, S)) \in \mathbb{M}(\gamma)$ on the continuous domain $\mathbb{S}_+^n(\gamma)$ fails for generic observable Schur-stable systems because $\mathbb{M}(\gamma)$ is finite while $\Omega(f(P, S))$ varies continuously in $P$; Proposition 2's proof (L504) uses only $\Omega(f(P, S)) \in \mathbb{S}_+^n(\gamma)$.
  2. Even with $\Omega(f(P, S)) \in \mathbb{S}_+^n(\gamma)$, an *existential* quantifier ("there exists $S$ for each $P$") suffices for Proposition 2 and the lower comparison $J_k \le \bar{J}_k \le \hat{J}_k$, but fails for Proposition 4, Proposition 5, and Theorem 1: Proposition 5 applies $\hat{T}\hat{J}_k \le c(\cdot, S^*) + \beta \hat{J}_k(\Omega(f(\cdot, S^*)))$ at an optimal sensor $S^*$ of $T\hat{J}_k$, requiring $\Omega(f(P, S)) \in \mathbb{S}_+^n(\gamma)$ uniformly over all admissible $S$ and $P \in \mathbb{S}_+^n(\gamma)$.
- **Counterexamples**:
  - `counterexample_literal_assumption2_mesh` (`InvarianceCounterexamples.lean`): $1 \times 1$ observable contraction $A = 1/2$, $W = C = V = 1$, $\epsilon = 1$, $\gamma = 10$ satisfying uniform $\Omega$-invariance on $\mathbb{S}_+^1(\gamma)$, yet $\Omega(f(1, S)) \notin \mathbb{M}(10)$ for both $S = \emptyset$ and $S = \{0\}$.
  - `counterexample_existential_invariance_prop5_and_theorem1` (`InvarianceCounterexamples.lean`): $1 \times 1$ system with $A = 0$, $W = 2$, $C = 2$, $V = 1$, $\gamma = 5/2$, $\beta = 1/2$, $\epsilon = 1$, `g S = 100` for `S.Nonempty` else `0`, satisfying existential `HasOmegaInvariantSensor` and unit-rate `IsUniformGainBounded`, yet violating both $(\hat{T}J_0)(0) - (TJ_0)(0) \le 2\epsilon n^2 / (1-\beta)$ (Proposition 5) and $\|J^* - \bar{J}^*\|_\infty \le 2\epsilon n^2 / (1-\beta)^2$ (Theorem 1).
- **Formalized statement**: `HasOmegaInvariantSensor` is used where existential $\Omega$-invariance suffices (Proposition 2, Lemma 2, Proposition 3, and $J^* \le J^{\pi'}$), while Propositions 4–6 and Theorems 1–2 use `IsUniformOmegaInvariant` together with the contraction criterion `exists_isUniformOmegaInvariant_of_contraction` (`ValueIteration.lean`).

### 5. Strict Slope Inequality at $\beta = 0$ (Section V.C, L626)

- **Source statement**: For $L_0 = 0$, $L_{k+1} = 1 + \beta L_k$ with $0 \le \beta < 1$, L626 writes the strict bound $L_k < L := 1/(1 - \beta)$.
- **Mathematical issue**: When $\beta = 0$, $L_k = 1 = 1/(1 - 0)$ for every $k \ge 1$, so the strict inequality fails while $L_k \le 1/(1 - \beta)$ holds for all $0 \le \beta < 1$ (and strict inequality holds for $0 < \beta < 1$).
- **Counterexample**: `counterexample_prop4_strict_slope_beta_zero` (`InvarianceCounterexamples.lean`).
- **Amended bounds**: `unitSlopeSeq_le_inv_one_sub` and `slopeSeq_le_inv_one_sub` (`0 ≤ β < 1`), alongside strict `unitSlopeSeq_lt_inv_one_sub` and `slopeSeq_lt_inv_one_sub` (`0 < β < 1`) in `SuboptimalityBounds.lean`.

### 6. Perturbation Trace Bounds in Lemma 3(ii), Lemma 4, Proposition 4, and Theorem 1 (Appendix A, L978–982, L1020–1044; Sections V.C–D)

- **Source statements**:
  - Lemma 3(ii) (L978–981) asserts that if $A$ is Schur stable, $M \succ 0$, $N \succ 0$, and $X \succeq 0$, then $\mathrm{Tr}((M^{-1}+N)^{-1} M^{-1} A X A^\top M^{-1} (M^{-1}+N)^{-1}) \le \mathrm{Tr}(X)$.
  - Lemma 4 (L1038–1040) asserts under Schur stability of $A$ that $f(P + \Delta P, S) \preceq f(P, S) + \Delta f$ with $\Delta f \succeq 0$ and $\mathrm{Tr}(\Delta f) \le \mathrm{Tr}(\Delta P)$ (printing $f(P + \Delta P)$ for $f(P + \Delta P, S)$ and applying Lemma 3 to $N = C_S^\top V_S^{-1} C_S$, which is only positive semidefinite when $|S| < n$).
  - Proposition 4 and Theorem 1 rely on Lemma 4 under Schur stability alone.
- **Mathematical issue**: Two gaps affect L1020–1033:
  1. Non-normal Schur-stable matrices can have $\|A\|_2 > 1$, so $\mathrm{Tr}(A X A^\top) \le \mathrm{Tr}(X)$ (L1031) fails even for commuting $M = N = I_n$.
  2. Even when $\|A\|_2 < 1$, the similarity matrix $Z := M^{1/2}(I + M^{1/2} N M^{1/2})^{-1} M^{-1/2}$ in L1020–1024 is generally non-symmetric when $M$ and $N$ do not commute, so $Z^\top Z \prec I$ (L1024) and hence $\mathrm{Tr}(M^{-1}(M^{-1}+N)^{-2} M^{-1} Y) \le \mathrm{Tr}(Y)$ (L1030) can fail.
- **Counterexamples** (`PerturbationCounterexamples.lean`):
  - `counterexample_lemma3_part2_schurStable`: $2 \times 2$ nilpotent $A = \begin{pmatrix} 0 & 20 \\ 0 & 0 \end{pmatrix}$, $M = N = I_2$, $X = \mathrm{diag}(0, 1)$, giving trace $100 > 1$.
  - `counterexample_lemma4_schurStable`: $2 \times 2$ nilpotent $A$, $W = V = I_2$, $C = \frac{1}{10} I_2$, $P = 0$, $\Delta P = \mathrm{diag}(0, 1)$, showing no $\Delta f \succeq 0$ satisfies both $f(P + \Delta P, S) \preceq f(P, S) + \Delta f$ and $\mathrm{Tr}(\Delta f) \le \mathrm{Tr}(\Delta P)$.
  - `counterexample_theorem1_schurStable`: $2 \times 2$ nilpotent $A$ satisfying `IsUniformOmegaInvariant` yet violating $\|J^* - \bar{J}^*\|_\infty \le 2\epsilon n^2 / (1 - \beta)^2$.
  - `counterexample_lemma3_and_lemma4_noncommuting_contraction`: strict scalar contraction $A = \frac{9}{10} I_2$ ($\|A\|_2 = 9/10 < 1$) with non-commuting $M = \mathrm{diag}(100, 1) \succ 0$ and $N = \begin{pmatrix} 10 & 9.9 \\ 9.9 & 10 \end{pmatrix} \succ 0$, simultaneously violating both Lemma 3(ii) and Lemma 4.
- **Amended theorems**:
  - Lemma 3(i) is proved for arbitrary $N \succeq 0$ (`posSemidef_woodbury_perturbation_bound`, `MatrixBounds.lean`).
  - Lemma 3(ii), Lemma 4, Propositions 4–6, and Theorem 1 are proved under `IsPerturbationGainBounded` / `IsUniformGainBoundedOn` (`α * β < 1`, specializing to $\alpha = 1$), together with the explicit spectral/conditioning sufficiency theorem `isUniformGainBoundedOn_of_conditioned_contraction` (`MatrixBounds.lean`) and joint 2D multi-sensor witness `nonvacuous_twoDim_multiSensor_bounds` (`SuboptimalityBounds.lean`).

### 7. Policy Upper Bound $J^{\pi'}(P) \le \bar{J}^*(P)$ in Dimension $n \ge 2$ (Section V.D, Theorem 2, L795 & L831)

- **Source statement**: Theorem 2 (L795) claims $J^*(P) \le J^{\pi'}(P) \le \bar{J}^*(P)$ for all $P \succeq 0$ (within $\mathbb{S}_+^n(\gamma)$), and L831 writes $c(P, \pi'(P)) + \beta \bar{J}_k(f(P, \pi'(P))) \le \min_S \{c(P, S) + \beta \bar{J}_k(f(P, S))\} = \bar{J}_{k+1}(P)$.
- **Mathematical issue**: Line 831 equates $\min_S \{c(P, S) + \beta \bar{J}_k(f(P, S))\}$ with $\bar{J}_{k+1}(P) = \min_S \{c(P, S) + \beta \bar{J}_k(\Theta(f(P, S)))\}$, omitting $\Theta$. While $f(P, S) \preceq \Theta(f(P, S))$ by Lemma 1, $\Theta$ is not Loewner-monotone in dimension $n \ge 2$, so $\bar{J}_k$ and $\bar{J}^*$ need not be Loewner-monotone. As a result, $\bar{J}^*(f(P, S)) \le \bar{J}^*(\Theta(f(P, S)))$ can fail, and the greedy policy $\pi'$ can select a sensor strictly more expensive than $\bar{J}^*(P_0)$, violating $J^{\pi'}(P_0) \le \bar{J}^*(P_0)$ even under strict contraction $\|A\|_2 \le 1/2$, nilpotence $A^4 = 0$, `IsUniformOmegaInvariant`, and $P$-independent sensor costs.
- **Counterexamples** (`PolicyCounterexample.lean`):
  - `counterexample_quantizerTheta_not_mono`: $0 \preceq P \prec Q$ in $\mathbb{S}_+^2$ with $\Theta(Q) - \Theta(P) = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ indefinite.
  - `counterexample_theorem2_upper_bound`: $8$-dimensional nilpotent linear-Gaussian system (`PolicyExIdx := Fin 2 ⊕ (Fin 2 ⊕ Fin 4)`) with $A^4 = 0$, $A^\top A \preceq \frac{1}{4} I_8$, and `IsUniformOmegaInvariant`, where $J^{\pi'}(P_0) \ge 7300125000 > 58400939153 / 8 \ge \bar{J}^*(P_0)$.
- **Repaired guarantees** (`SuboptimalityBounds.lean`):
  - Lower bound $J^*(P) \le J^{\pi'}(P)$ holds unconditionally (`optimalValFun_le_suboptimalPolicyValFun`).
  - The sandwich $J^*(P) \le J^{\pi'}(P) \le \bar{J}^*(P)$ and $\|J^* - J^{\pi'}\|_\infty \le 2\epsilon n^2 / (1-\beta)^2$ hold under quantizer-step monotonicity $\bar{J}^*(f(P, S)) \le \bar{J}^*(\Theta(f(P, S)))$ (`suboptimalPolicyValFun_le_modifiedOptimalValFun_of_step_mono`, `norm_optimalValFun_sub_suboptimalPolicyValFun_le_of_step_mono`), and hold unconditionally when $n \le 1$ (`posSemidef_quantizerTheta_mono_of_subsingleton`, `suboptimalPolicyValFun_le_modifiedOptimalValFun_of_subsingleton`, `norm_optimalValFun_sub_suboptimalPolicyValFun_le_of_subsingleton`).
  - For arbitrary dimension $n$, the suboptimality guarantee holds unconditionally without step monotonicity at rate $2\beta\epsilon n^2 / ((1 - \beta)^2 (1 - \alpha\beta))$ (`norm_suboptimalPolicyValFun_sub_optimalValFun_le_of_gainBounded`) and $2\beta\epsilon n^2 / (1 - \beta)^3$ at $\alpha = 1$ (`norm_suboptimalPolicyValFun_sub_optimalValFun_le`).

### Notation Note

- **Observation matrix dimensions (Section II, L149)**: For $y_t = C x_t + v_t$ with $x_t \in \mathbb{R}^n$ and $m$ sensor rows, L149 writes $C \in \mathbb{R}^{n \times m}$ where $C \in \mathbb{R}^{m \times n}$ is meant (matching Eq. (3) and the $4 \times 3$ matrix in Section VI, L888). The formalization types $C$ canonically as `Matrix κ ι ℝ` ($m \times n$).

## Source & Attribution

- **Title**: *Point-Based Value Iteration and Approximately Optimal Dynamic Sensor Selection for Linear-Gaussian Processes*
- **Author(s)**: Michael Hibbard, Kirsten Tuggle, Takashi Tanaka
- **Copyright**: Copyright © 2020 Michael Hibbard, Kirsten Tuggle, Takashi Tanaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.12842 (`arXiv:2012.12842v1`); arXiv eess.SY (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Included mathematical content**: All definitions, constructions, assumptions, remarks, lemmas, propositions, and theorems in Sections II–V and Appendix A of `ACC_extended_version.tex`, including the Remark 1 diagonal-shift quantizer $\Theta''$ guarantees (`posSemidef_quantizerThetaDoublePrime_sub`, `posSemidef_operatorOmega_sub_quantizerThetaDoublePrime`, `norm_optimalValFun_sub_quantizerThetaDoublePrime_optimal_le`) and a joint 2D multi-sensor non-vacuity witness (`nonvacuous_twoDim_multiSensor_bounds`).
- **Statement clarifications & repairs**: Several statements in the preprint require sharpened hypotheses or modified bounds (e.g., spectral contraction / perturbation gain bounds in Lemmas 3–4, Proposition 4, and Theorem 1; uniform $\Omega$-invariance on $\mathbb{S}_+^n(\gamma)$ in Assumption 2 and Propositions 4–6; and step monotonicity / $(1-\beta)^{-3}$ scaling in Theorem 2). Each discrepancy, its compiling counterexample, and its amended theorem are documented in `## Formalization Notes`.
- **Out of scope**: Empirical MATLAB/CUDA numerical experiments on the 3D four-sensor example in Section VI (Figures 1–2 and Table 2), as well as introductory/concluding motivational prose in Sections I and VII.

## Module Structure

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| `Papers/arxiv-2012.12842.lean` | Public umbrella re-exporting all 9 modules | All |
| `Papers/arxiv-2012.12842/Defs.lean` | `traceBoundedPSD`, `BoundedValFun`, `covUpdate`, costs, `IsInvariantPolicy`, Assumption 1 | Sec. II, III |
| `Papers/arxiv-2012.12842/MatrixBounds.lean` | Woodbury perturbation bounds (Lemma 3), `IsPerturbationGainBounded`, Lemma 4 | App. A |
| `Papers/arxiv-2012.12842/MeshQuantizer.lean` | Finite mesh `traceBoundedMesh`, quantizers $\Theta, \Theta', \Theta'', \Omega$, Remark 1, Lemma 1 | Sec. IV.A–B, V |
| `Papers/arxiv-2012.12842/ValueIteration.lean` | Bellman operators $T, \bar{T}, \hat{T}$, finite-mesh VI, policies, Assumption 2, Props. 1–2 | Sec. III, IV.B–C, V.A |
| `Papers/arxiv-2012.12842/SuboptimalityBounds.lean` | Lemma 2, Props. 3–6, Theorems 1–2 (repaired & unconditional), $\Theta''$ bound, 2D witness | Sec. V.B–D, VI |
| `Papers/arxiv-2012.12842/InvarianceCounterexamples.lean` | Counterexamples for empty-sensor invariance, $\hat{J}^*$ typo, Assumption 2, $\Theta'$, $\beta = 0$ | Sec. II, IV.B, V |
| `Papers/arxiv-2012.12842/PerturbationCounterexamples.lean` | $2 \times 2$ counterexamples for Lemma 3(ii), Lemma 4, and Theorem 1 | Sec. V.C–D, App. A |
| `Papers/arxiv-2012.12842/PolicyCounterexampleSystem.lean` | $8 \times 8$ block system and exact Kalman/quantizer algebra for the Theorem 2 counterexample | Sec. V.D |
| `Papers/arxiv-2012.12842/PolicyCounterexample.lean` | Non-monotonicity of $\Theta$ and $8 \times 8$ counterexample violating $J^{\pi'} \le \bar{J}^*$ | Sec. IV.B, V.D |

## Key Formalized Results

- **Kalman covariance & Assumption 1** (`Defs.lean`): `covUpdate_eq_kalmanMeasUpdateCov`, `posDef_covUpdate`, `posSemidef_covUpdate_mono`, `HasInvariantPolicy`, `exists_hasInvariantPolicy_of_contraction`.
- **Quantizer sandwich & mesh finiteness** (`MeshQuantizer.lean`): `finite_traceBoundedMesh`, `posDef_quantizerTheta_sub`, `posDef_operatorOmega_sub_quantizerTheta` (Lemma 1), `posSemidef_quantizerThetaDoublePrime_sub`, `posSemidef_quantizerTheta_sub_quantizerThetaDoublePrime` (Remark 1 $\Theta''$).
- **Exact, modified, and upper value iteration** (`ValueIteration.lean`): contraction fixed points `optimalValFun`, `modifiedOptimalValFun`, `upperOptimalValFun` (Propositions 1–2), policy cost bridge `discountedCost_optimalPolicy_eq_optimalValFun`, finite-mesh equivalence `modifiedBellmanOp_succ_eq_recoverFromMesh` and `tendsto_iterate_meshBellmanOp`.
- **Main suboptimality theorems** (`SuboptimalityBounds.lean`):
  - `optimalValFun_mono`, `upperOptimalValFun_mono` (Lemma 2);
  - `bellmanOp_iterate_const_le_modifiedBellmanOp_iterate`, `modifiedBellmanOp_iterate_const_le_upperBellmanOp_iterate` (Proposition 3);
  - `upperBellmanOp_iterate_add_le_of_gainBounded`, `upperBellmanOp_sub_bellmanOp_iterate_le_of_gainBounded`, `norm_optimalValFun_sub_upperOptimalValFun_le_of_gainBounded` (Propositions 4–6);
  - `norm_optimalValFun_sub_modifiedOptimalValFun_le`, `limsup_norm_optimalValFun_sub_modifiedBellmanOp_iterate_le`, `norm_optimalValFun_sub_quantizerThetaDoublePrime_optimal_le` (Theorem 1 and Remark 1 $\Theta''$);
  - `optimalValFun_le_suboptimalPolicyValFun`, `suboptimalPolicyValFun_le_modifiedOptimalValFun_of_step_mono`, `suboptimalPolicyValFun_le_modifiedOptimalValFun_of_subsingleton`, `norm_suboptimalPolicyValFun_sub_optimalValFun_le` (Theorem 2).
- **Appendix matrix perturbation bounds** (`MatrixBounds.lean`): `posSemidef_woodbury_perturbation_bound` (Lemma 3(i)), `forall_trace_kalmanGainFactor_conj_le_iff`, `isPerturbationGainBounded_of_conditioned_contraction` (Lemma 3(ii)), `posSemidef_covUpdate_add_le_perturbation`, `isUniformGainBoundedOn_of_conditioned_contraction` (Lemma 4).

## Build Verification

```bash
lake build
```
