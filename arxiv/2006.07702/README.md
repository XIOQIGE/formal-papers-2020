# Low-Rank Factorization for Rank Minimization with Nonconvex Regularizers

Lean 4 formalization of `arXiv:2006.07702v1` (*Low-Rank Factorization for Rank Minimization with
Nonconvex Regularizers* by April Sagan and John E. Mitchell), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems and zero `sorry`s.

## Formalization Notes

The notes below record the statement discrepancies and formalization adjustments identified when
formalizing the compiled text of `arXiv:2006.07702v1` (*Low-Rank Factorization for Rank
Minimization with Nonconvex Regularizers* by April Sagan and John E. Mitchell, `manuscript.tex`
compiled with `\value{verbose} = 0`) in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Each substantive discrepancy is accompanied by a verified
counterexample theorem and the amended formulation proved in `Papers/arxiv_2006_07702/`.

### 1. Assumption 1(iv): Nonemptiness of $\partial \rho(0)$ (`manuscript.tex:166-168`, `As:concave`)

- **Note**: Assumption 1 requires $\rho : [0, \infty) \to [0, \infty)$ to be concave,
  monotonically increasing, satisfy $\rho(0) = 0$, and obey
  $\lim_{x \to 0^+} \sup_{w \in \partial \rho(x)} w = \kappa < +\infty$. Without also requiring
  right-continuity of $\rho$ at $0$, these hypotheses do not ensure that $\partial \rho(0)$ is
  nonempty or that finite supergradients exist at $x = 0$.
- **Counterexample (`Papers.arxiv_2006_07702.exists_indicator_pos_counterexample_subdiff_zero_empty`)**:
  The jump function $\rho = \mathbf{1}_{(0, \infty)}$ (`fun x => if 0 < x then 1 else 0`) is
  nonnegative, concave, and monotone on $[0, \infty)$ with $\rho(0) = 0$ and
  $\partial \rho(x) = \{0\}$ for all $x > 0$ (so $\lim_{x \to 0^+} \sup \partial \rho(x) = 0$), yet
  $\partial \rho(0) = \emptyset$.
- **Repair (`Papers.arxiv_2006_07702.IsConcaveRegularizer`, `Papers.arxiv_2006_07702.concaveSubdiffIci_zero_nonempty_iff`)**:
  `IsConcaveRegularizer ρ` requires `(concaveSubdiffIci ρ 0).Nonempty`, which is proved equivalent
  (under the remaining Assumption 1 clauses) to right-continuity of $\rho$ at $0$ together with
  existence of a finite right-hand supergradient limit $\kappa$.

### 2. Table 1: Regularizer Definitions and Superdifferentials (`manuscript.tex:182-206`, `table:functions`)

- **Statement discrepancies**:
  1. *Capped $\ell_1$ (`manuscript.tex:189`)*: The third branch of $\partial \rho(x)$ writes $0$ for
     $x \ge 1/\gamma$ (overlapping inclusively with $[0, \gamma]$ at $x = 1/\gamma$ instead of
     $x > 1/\gamma$). At $\gamma = 1, x = 1$, $1/2 \in \partial \rho(1)$ with $1/2 \ne 0$.
  2. *LogDet (`manuscript.tex:190, 219`)*: Printing $\rho(x) = \log(x + \gamma)$ violates
     $\rho(0) = 0$ whenever $\gamma \ne 1$ (e.g., $\log(0 + 1/2) < 0$), and its derivative is
     $1/(\gamma + x)$ rather than the listed $\partial \rho(x) = \gamma/(\gamma + x)$ (at
     $\gamma = 2, x = 0$, the derivative of $\log(x + 2)$ is $1/2 \ne 1$).
  3. *Schatten-$p$ (`manuscript.tex:183, 191, 232-234`)*: Printing $\rho(x) = (x + \gamma)^{p/2}$
     violates $\rho(0) = 0$ (e.g., $(0 + 4)^{1/2} = 2 \ne 0$), and the listed superdifferential
     $\frac{p}{2\lambda}(x + \gamma)^{p/2 - 1}$ contains a spurious factor $1/\lambda$ (at $p = 1$,
     $\gamma = 4$, $\lambda = 2$, $x = 0$, the printed expression yields $1/8 \ne 1/4$). In addition,
     the boundary exponent $p = 2$ in $0 < p \le 2$ produces the linear function $\rho(x) = x$,
     which is concave but not strictly concave and makes the Table 2 exponent $p/(p - 2)$ singular.
  4. *SCAD (`manuscript.tex:183, 200`)*: The Table 1 caption and middle $\partial \rho(x)$ interval
     write $\beta > 1$ and $\gamma \le x \le \beta \gamma$ in place of $\alpha > 1$ and
     $\gamma \le x \le \alpha \gamma$ used in the definition of $\rho(x)$ (`manuscript.tex:193-197`).
- **Counterexample and formalization**:
  - Verified in `Papers.arxiv_2006_07702.raw_log_shift_not_zero_at_zero` and
    `Papers.arxiv_2006_07702.tableOne_discrepancies`.
  - Zero-anchored and consistently parameterized forms (`cappedL1Reg`, `logDetReg`, `schattenPReg`,
    `scadReg`) are verified in `Papers.arxiv_2006_07702.isConcaveRegularizer_cappedL1Reg`,
    `Papers.arxiv_2006_07702.isConcaveRegularizer_logDetReg`,
    `Papers.arxiv_2006_07702.isConcaveRegularizer_schattenPReg` (for $0 < p < 2$),
    `Papers.arxiv_2006_07702.schattenPReg_two`, and
    `Papers.arxiv_2006_07702.isConcaveRegularizer_scadReg`.

### 3. Remark 1: Variable Scaling in SDPCC Penalty Equivalence (`manuscript.tex:344`, `eqn:SDPCC_penalty`)

- **Note**: Remark 1 connects Eq. (7) (`eqn:SDPCC_penalty`,
  $n - \mathrm{tr}(U) + \gamma \langle X, U \rangle + \phi(X)$ on $0 \preceq U \preceq I$,
  `manuscript.tex:337`) with Eq. (4) (`eqn:linearizedinX`) via $W = \frac{1}{\gamma} U$,
  $G(W) = -\frac{1}{\gamma}\mathrm{tr}(W)$, and $\rho(x) = \min(\frac{1}{\gamma}x, 1)$. To align
  $\gamma \langle X, U \rangle$ with $\langle X, W \rangle$ and match $\min(\gamma x, 1)$ in
  Tables 1--2, the required scaling is $W = \gamma U$ ($0 \preceq W \preceq \gamma I$) with
  $G(W) = n - \frac{1}{\gamma}\mathrm{tr}(W)$ (i.e., $g(w) = 1 - w/\gamma$).
- **Counterexample (`Papers.arxiv_2006_07702.sdpccPenaltyObj_scale_counterexample`)**:
  At $n = 1, \gamma = 2, X = 1, U = 1, \phi = 0$, the SDPCC penalty objective equals $2$, whereas
  $W_{\mathrm{lit}} = \frac{1}{2} U$ evaluates to $1/4$ (with $-\frac{1}{2}\mathrm{tr}(W)$), $5/4$
  (under `cappedL1Reg 2`), and $1/2$ (under `cappedL1Reg (1/2)`).
- **Repair (`Papers.arxiv_2006_07702.sdpccPenaltyObj_eq_biconvexSDPObj_cappedL1`)**:
  For every $\gamma > 0$, $0 \preceq U \preceq I$ holds iff $0 \preceq \gamma U \preceq \gamma I$,
  and `biconvexSDPObj (dualPenaltyScalar (cappedL1Reg γ)) φ X (γ • U) = sdpccPenaltyObj γ φ X U`.

### 4. Lemma 2 Eq. (12): Inverse-Derivative Identity (`manuscript.tex:388` vs. `557`, `lemma:inverse`)

- **Note**: Line 388 prints $g'((\rho')^{-1}(x)) = -x$, whereas the proof on line
  557 establishes $g'(\rho'(x)) = -x$ (equivalently $g'(w) = -(\rho')^{-1}(w)$).
- **Counterexample (`Papers.arxiv_2006_07702.exists_traceInverse_deriv_inv_counterexample`)**:
  For $\rho(z) = z / (1 + z)$ (`traceInverseReg 1`) and $x = 1/4$, one has
  $(\rho')^{-1}(1/4) = 1$, at which `deriv (dualPenaltyScalar ρ) 1 = 0 ≠ -1/4`.
- **Repair (`Papers.arxiv_2006_07702.deriv_dualPenaltyScalar_derivWithin`)**:
  Under `IsConcaveRegularizer ρ`, `IsStrictConcaveRegularizer ρ`, and
  `IsDiffConcaveRegularizer ρ`, `deriv (dualPenaltyScalar ρ) (derivWithin ρ (Ici 0) x) = -x`
  holds for every $x \ge 0$.

### 5. Lemma 4: Partial Eigenvalue Cluster Differentiability (`manuscript.tex:668-671`, `lemma:derivatives`)

- **Note**: The second display asserts
  $\frac{d}{dX}\sum_{j=0}^k \lambda_{i+j}(X) = \sum_{j=0}^k v_{i+j} v_{i+j}^\top$ under only
  $\lambda_i(X) = \lambda_{i+1}(X) = \dots = \lambda_{i+k}(X)$, without requiring the block
  $\{i, \dots, i+k\}$ to be separated from the remaining eigenvalues.
- **Counterexample (`Papers.arxiv_2006_07702.not_differentiableAt_partial_cluster_fin3`)**:
  For $3 \times 3$ symmetric matrices at $X_0 = I_3$, $\lambda_0(I_3) = \lambda_1(I_3) = 1$, yet
  $Y \mapsto \lambda_0(Y) + \lambda_1(Y)$ is not differentiable at $I_3$ (along
  $t \mapsto I_3 + t\,\mathrm{diag}(1, 0, -1)$, it evaluates to $2 + |t|$).
- **Repair (`Papers.arxiv_2006_07702.hasFDerivAt_sum_eigenvalues₀_cluster`, `Papers.arxiv_2006_07702.hasFDerivAt_sum_eigenvalues₀_Icc`)**:
  Fréchet differentiability of a partial ordered-eigenvalue sum holds whenever the index cluster
  `C` is isolated in value from `Cᶜ` (and hence in particular for all eigenvalues lying in an open
  spectral interval).

### 6. Proposition 1 Proof Step: Upper Box Boundary $\lambda_i(W) = \kappa$ (`manuscript.tex:713`, `prop:linearizeInX`)

- **Note**: In proving that every biconvex KKT point $(X, W)$ satisfies
  $W \in \partial \rho(X)$, `manuscript.tex:713` claims that $\lambda_i(W) = \kappa$ forces
  $\partial g(\kappa) = \{0\}$ and $\lambda_i(X) = 0$. When $\rho$ is linear on an initial interval
  (such as capped $\ell_1$) or nondifferentiable at $0$, $\partial g(\kappa)$ can contain strictly
  negative values and $\lambda_i(X) > 0$ can occur while $\lambda_i(W) = \kappa \in \partial \rho(\lambda_i(X))$.
- **Counterexample (`Papers.arxiv_2006_07702.exists_cappedL1_kkt_nonzero_eig_upper_bound`)**:
  For `cappedL1Reg 1` at $n = 1$, $(X = 1, W = 1)$ is a biconvex KKT point with
  $\lambda_0(W) = \kappa = 1$, $-1 \in \partial g(1)$ (`-1 ≠ 0`), and $\lambda_0(X) = 1 ≠ 0$.
- **Repair (`Papers.arxiv_2006_07702.isGenRelaxKKT_iff_exists_isBiconvexSDPKKT`)**:
  Proposition 1 itself holds under Assumption 1 without assuming $\partial g(\kappa) = \{0\}$ or
  differentiability: at $\lambda_i(W) = \kappa$, complementarity $0 \le \lambda_i(X) \perp (\lambda_i(X) + z_i + y_i)$ with $z_i \in \partial g(\kappa)$ already implies $\kappa \in \partial \rho(\lambda_i(X))$ via Lemma 2. (Likewise, the simultaneous-diagonalization reduction from Lemma 3 holds for every symmetric $X$, without needing $X \succ 0$ as assumed in `manuscript.tex:634`.)

### 7. Table 2: Dual Penalties $G(W)$, Subdifferentials $\partial g(w)$, and $\kappa$ (`manuscript.tex:735-749`, `table:functionsG`)

- **Statement discrepancies**: Relative to $g(w) = \int_w^\kappa q(t)\,dt$ (`manuscript.tex:366`) and
  the zero-anchored regularizers of Table 1:
  1. *Trace Inverse (`manuscript.tex:740`)*: $\partial g(w) = \gamma + w^{-1/2}$ has the opposite sign
     and omits $\sqrt{\gamma}$, and $G(W) = \mathrm{tr}(\gamma W - 2\sqrt{W})$ omits $\sqrt{\gamma}$
     and $+n$ (exact scalar dual: $g(w) = \gamma w - 2\sqrt{\gamma w} + 1$,
     $g'(w) = \gamma - \sqrt{\gamma/w}$ on $(0, 1/\gamma]$).
  2. *Capped $\ell_1$ (`manuscript.tex:741`)*: $G(W) = -\frac{1}{\gamma}\mathrm{tr}(W)$ omits $+n$
     (giving $g(1) = -1 \ne 0$ for $\gamma = 1$), and at $w = \gamma$, $\partial g(\gamma)$ on
     $J = [0, \infty)$ is $(-\infty, 0]$ (or $[-1/\gamma, 0]$ on $[0, \gamma]$) rather than
     $\{-1/\gamma\}$.
  3. *LogDet (`manuscript.tex:742`)*: $G(W) = \gamma \mathrm{tr}(W) - \gamma \log \det(W)$ omits
     $-\gamma n$ needed for $g(1) = 0$.
  4. *Schatten-$p$ (`manuscript.tex:743`)*: $\kappa = \frac{p}{2\gamma}\gamma^{p/2 - 1}$ has a
     spurious factor $1/\gamma$ (correct value: $\frac{p}{2}\gamma^{p/2 - 1}$), and $\partial g(w)$
     and $G(W)$ have mismatched constants/exponents (exact scalar dual:
     $g(w) = (1 - \frac{p}{2})(\frac{2w}{p})^{p/(p-2)} + \gamma w - \gamma^{p/2}$,
     $g'(w) = \gamma - (\frac{2w}{p})^{2/(p-2)}$ on $(0, \kappa]$).
  5. *SCAD (`manuscript.tex:744`)*: $G(W) = \mathrm{tr}(\frac{\alpha-1}{2} W^2 - \alpha\gamma W)$
     omits $+n\frac{\alpha+1}{2}\gamma^2$ needed for $g(\gamma) = 0$.
  6. *Laplace (`manuscript.tex:745`)*: $\partial g(w) = -\frac{1}{\gamma}\log(\frac{w}{\gamma})$ has
     the opposite sign (on $(0, \gamma)$, $g'(w) = \frac{1}{\gamma}\log(\frac{w}{\gamma}) < 0$),
     and $G(W)$ omits $+n$ (exact scalar dual:
     $g(w) = 1 + \frac{w}{\gamma}(\log(\frac{w}{\gamma}) - 1)$).
- **Counterexample and formalization**:
  Verified in `Papers.arxiv_2006_07702.tableTwo_discrepancies` and
  `Papers.arxiv_2006_07702.tableTwo_traceInverse_and_schattenP_counterexamples`, with exact
  closed-form formulas proved across `Papers/arxiv_2006_07702/RegularizerFamilies.lean`.

### 8. Proposition 2: Dual-Matrix Uniqueness under Differentiability (`manuscript.tex:781-797`, Eqs. (17)--(18))

- **Note**: Proposition 2 (`manuscript.tex:781-784`) states that if $(P^*, W_n)$ optimizes
  Eq. (17) (`eqn:BM_Wn`) then $W_n^*$ has the SVD-aligned form
  $\sum_{i=1}^r \lambda_i^W v_i v_i^\top + \kappa \sum_{i=r+1}^n v_i v_i^\top$, and if
  $(P^*, W_r)$ optimizes Eq. (18) (`eqn:BM_Wr`) then $W_r^* = \sum_{i=1}^r \lambda_i^W u_i u_i^\top$.
  Under Assumption 1 alone (`IsConcaveRegularizer ρ`, with implicit $r \le n$ and dual-domain
  $W \in J$ guards), existence of SVD-aligned dual optimizers and full-to-reduced optimizer and
  descent-direction equivalence hold (`svdDual_structure_and_optimality`,
  `isMinOn_bmFullObj_iff_isMinOn_bmReducedObj`, `descent_direction_bmFullObj_iff_bmReducedObj`).
  However, concluding that *every* optimal dual matrix $(W_n, W_r)$ equals the prescribed SVD-aligned
  form requires differentiability of $\rho$ (Assumption 3, `IsDiffConcaveRegularizer ρ`), because
  when $\rho$ is nondifferentiable, $\partial \rho((\sigma_i^P)^2)$ can contain multiple distinct
  supergradients, yielding non-unique optimal dual matrices.
- **Formalization (`Papers.arxiv_2006_07702.eq_svdDual_of_isMinOn_of_isDiffConcaveRegularizer`)**:
  Proves uniqueness of the SVD-aligned optimal dual matrices $W_n^*$ and $W_r^*$ under Assumptions 1
  and 3 (`IsConcaveRegularizer ρ` and `IsDiffConcaveRegularizer ρ`), while proving existence and
  full-to-reduced equivalence under Assumption 1 alone.

### 9. Section 3: Block Gradients, Strong Convexity of $g$, Eq. (27), and Capped-$\ell_1$ Proximal-Linear $W$-Update (`manuscript.tex:1000-1001, 1127, 1130, 1136, 1155, 1164, 1173`)

- **Block gradients (`manuscript.tex:1000-1001, 1127, 1130`)**:
  - *Discrepancy*: Differentiating $\langle P_m^\top P_m + P_n^\top P_n, W \rangle$ for symmetric
    $W$ contributes $2 P_m W$ and $2 P_n W$ (matching the factor $2$ in the exact line-search step
    sizes `manuscript.tex:1109-1110`), whereas `manuscript.tex:1000-1001, 1127, 1130` omit the
    factor $2$.
  - *Counterexample & repair (`Papers.arxiv_2006_07702.unrepaired_gradPm_counterexample`, `Papers.arxiv_2006_07702.gradPm`, `Papers.arxiv_2006_07702.gradPn`)*: At $m = n = r = 1, A = 0, \beta = 0, P_m = 1, P_n = 0, W = 1$, the directional derivative of the objective along $t \mapsto t P_m$ at $t = 1$ equals $2$ rather than $1$.
- **Strong convexity of $g(W)$ (`manuscript.tex:1164`)**:
  - *Discrepancy*: Line 1164 cites Lemma 1 (`lemma:convex`) for strong convexity of $G(W)$ whenever
    $\rho$ is differentiable and satisfies Assumption 1, whereas Lemma 1 / Assumption 3 establish only
    strict convexity of $g$.
  - *Counterexample & repair (`Papers.arxiv_2006_07702.exists_diff_not_strongConvex_dualPenaltyScalar`)*:
    The smooth concave regularizer $\rho(x) = x - \frac{2}{3} x^{3/2}$ on $[0, 1]$ ($1/3$ for
    $x \ge 1$) satisfies Assumptions 1 and 3 with $g(w) = \frac{1}{3}(1 - w)^3$ on $[0, 1]$, which
    is strictly convex but not $\mu$-strongly convex for any $\mu > 0$. The convergence theorems
    `genAltMin_convergence` and `genASD_convergence` assume strong convexity of $g$ on
    $[w_{\min}, \kappa]$ explicitly, and `RegularizerFamilies.lean` verifies this hypothesis for
    Trace Inverse, LogDet, Schatten-$p$ ($0 < p < 2$), SCAD, and Laplace.
- **Proximal update Eq. (27) (`manuscript.tex:1155`, `eqn:prox_update`)**:
  - *Discrepancy*: Prints $\frac{L_i^{k-1}}{2} \|x_i^{k-1} - x_i^{k-2}\|^2$ (a constant
    independent of the optimization variable $x_i$) in place of
    $\frac{L_i^{k-1}}{2} \|x_i - x_i^{k-1}\|^2$.
  - *Counterexample & repair (`Papers.arxiv_2006_07702.unrepaired_prox_update_indep_of_var`, `Papers.arxiv_2006_07702.IsCappedL1ProxSeq`)*:
    When $f \equiv 0$, $x_{\mathrm{prev}} = 1$, $x_{\mathrm{prev2}} = 0$, $L = 2$, the printed
    expression is constant across all $x \in \mathbb{R}$, whereas the true proximal subproblem has
    unique minimizer $x = x_{\mathrm{prev}}$.
- **Capped-$\ell_1$ proximal-linear $W$-update (`manuscript.tex:1173`)**:
  - *Discrepancy*: Prints
    $\mathrm{proj}_{0 \preceq W \preceq I}\!\left(W^k + \frac{1}{L^k}(X^{k+1} + \gamma I) + w^k(W^k - W^{k-1})\right)$,
    whereas minimizing the linearized dual objective
    $F(P_m, P_n, W) = \langle X - \frac{1}{\gamma} I, W \rangle + r + \frac{\beta}{2}\|\mathcal{A}(P_m P_n^\top) - b\|^2$
    over $0 \preceq W \preceq \gamma I$ requires box projection onto $0 \preceq W \preceq \gamma I$
    and gradient descent step
    $\mathrm{proj}_{0 \preceq W \preceq \gamma I}\!\left(\hat{W}^k + \frac{1}{L^k}(\frac{1}{\gamma} I - X^{k+1})\right)$
    where $\hat{W}^k = W^k + w^k(W^k - W^{k-1})$ and $X^{k+1} = (P_m^{k+1})^\top P_m^{k+1} + (P_n^{k+1})^\top P_n^{k+1}$.
  - *Counterexample & repair (`Papers.arxiv_2006_07702.unrepaired_cappedL1_proxLinear_counterexample`, `Papers.arxiv_2006_07702.cappedL1_proxLinearWStep_isMinOn`)*:
    At $m = n = r = 1, \gamma = 2, L^k = 1, w^k = 0, W^k = 0, P_m = 2 I_1, P_n = 0, A = 0$, the
    repaired update produces $W_{\mathrm{repaired}} = 0$ with objective $1$, whereas the printed
    formula returns $W_{\mathrm{printed}} = I_1$, strictly increasing the objective to $9/2 > 1$;
    moreover $2 I_1$ lies in the dual box $0 \preceq W \preceq 2 I_1$ while violating
    $0 \preceq W \preceq I_1$.
- **Proximal $P_m, P_n$ regularization and extrapolation cap in `IsCappedL1ProxSeq` (`manuscript.tex:1155-1174`, `ProximalLyapunov.lean`)**:
  - Under capped $\ell_1$, $W^k \in [0, \gamma I]$ can be singular, so the factor terms
    $\langle P_m^\top P_m, W^k \rangle$ and $\langle P_n^\top P_n, W^k \rangle$ need not be strongly
    convex. Accordingly, `IsCappedL1ProxSeq` adds quadratic proximal regularization
    $\frac{\tau_P}{2}\|P_m - P_m^k\|_F^2$ and $\frac{\tau_P}{2}\|P_n - P_n^k\|_F^2$ ($\tau_P > 0$,
    Eq. (27)) to the $P_m, P_n$ subproblems, and imposes the Xu--Yin extrapolation step-size cap
    $L_{\max} w_{\max}^2 < L_{\min} / 2$ (where $0 < L_{\min} \le L_W^k \le L_{\max}$ and
    $0 \le w_W^k \le w_{\max}$) to obtain a strictly positive Lyapunov descent constant
    $c_{\mathrm{Lyap}} = (L_{\min} + 2 L_{\max} w_{\max}^2)/4$.
- **Post-continuation fixed-$(\beta, \gamma)$ regime in `IsGenAltMinSeq` and `IsGenASDSeq` (`manuscript.tex:1113, 1136`, `AlternatingConvergence.lean`)**:
  - Algorithm 2 (`alg:GenASD`, `manuscript.tex:1136`, and the companion continuation note on
    `manuscript.tex:1113`) updates $\beta^{k+1} = \min(1.2 \beta^k, \beta_{\max})$ and
    $\gamma^{k+1} = \max(0.8 \gamma^k, \gamma_{\min})$, which saturate after finitely many
    iterations. The convergence predicates `IsGenAltMinSeq` and `IsGenASDSeq` formalize the
    post-continuation fixed-$(\beta, \gamma)$ regime once $(\beta^k, \gamma^k)$ has reached
    $(\beta_{\max}, \gamma_{\min})$.

### 10. Formalization and Minor Typographic Notes

- **Cross-references and notation**: Section 1 (`manuscript.tex:127`) references an expected-value
  nuclear-norm bias calculation "in Section 2" that does not appear in compiled Section 2
  (`manuscript.tex:277-863`), and (`manuscript.tex:244`) refers to "Section 5" for the low-rank
  factorization whereas compiled Section 5 (`manuscript.tex:1574`) is *Conclusions* (the low-rank
  factorization appears in Section 2.1, `manuscript.tex:752`); Example 1 writes
  $[-\infty, -3]$ for $(-\infty, -3]$ (`manuscript.tex:476`) and $\{2\}$ in prose
  (`manuscript.tex:487`) for $\{-2\}$ (`manuscript.tex:478`); Lemma 1's proof writes
  $g(\lambda w_1 + (1 - \lambda) w_2)$ for $q(\lambda w_1 + (1 - \lambda) w_2)$
  (`manuscript.tex:508-509`); Proposition 2's proof omits the square on $\sigma_i^P$
  (`manuscript.tex:807`) and writes $P^{*\top} P^* + Z_r$ inside $Z_n$ before adding
  $P^* P^{*\top}$ (`manuscript.tex:810`); Sections 3.1--3.2 (`manuscript.tex:1027-1028, 1134-1135`)
  write ${P^k}^\top P^k$ (Algorithm 1) and $P_n^\top P_n + P_m^\top P_m$ (Algorithm 2, matching
  `P_mᵀ * P_m + P_nᵀ * P_n`) along with ${V^K}^\top$ for ${V^k}^\top$; Section 3.3
  (`manuscript.tex:1167`) refers to "strong concavity in $\rho$" where Assumption 2 (`As:strict`)
  assumes strict concavity, and writes $P_m^\top P_m^\top$ and $P_n^\top P_n^\top$ for
  $P_m^\top P_m$ and $P_n^\top P_n$.
- **Convergence assumptions (`manuscript.tex:1144-1175`)**: Following Xu--Yin (2013) and
  Attouch--Bolte--Svaiter (2013), subsequential cluster-set stationarity of `GenAltMin`, `GenASD`,
  and the capped-$\ell_1$ proximal-linear scheme is proved assuming bounded factor iterates (which
  is proved automatically when $\rho(x) \to \infty$ as $x \to \infty$ in
  `genAltMin_coercive_bounds` and `genASD_coercive_bounds`), strong convexity of $g$ (for
  `GenAltMin` / `GenASD`), and uniform positive definiteness $W^k \succeq w_{\min} I$ for
  `GenAltMin`/`GenASD` (maintained invariantly along iterations from $w_{\min} > \beta$ and
  boundedness); full-sequence convergence with summable path length additionally takes the local
  Kurdyka--Łojasiewicz property (`VariationalAnalysis.HasLocalSubdiffKLAt`) at a cluster point, and
  concrete non-vacuity witnesses (`exists_genAltMin_and_genASD_kl_convergence_witness`,
  `exists_cappedL1Prox_kl_convergence_witness`) verify that all hypotheses hold jointly on
  non-stationary trajectories.

## Source & Attribution

- **Title**: *Low-Rank Factorization for Rank Minimization with Nonconvex Regularizers*
- **Author(s)**: April Sagan, John E. Mitchell
- **Copyright**: Copyright © 2020 April Sagan, John E. Mitchell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.07702 (`arXiv:2006.07702v1`); arXiv math.OC (2020-06-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md`
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX scope (`manuscript.tex`, `\value{verbose} = 0`)**:
  All mathematical definitions, assumptions, examples, regularizer tables, lemmas, propositions,
  algorithms, and convergence theorems in compiled Sections 1--3 (`manuscript.tex:91-1175`) are
  formalized in full, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (with
  paper-independent two-step abstract Kurdyka--Łojasiewicz descent and block sufficient-decrease
  theory hosted in `PaperLib/Optimization/FirstOrder/BlockCoordinateDescentExt.lean`).
- **Compiled Sections 4--5 (`manuscript.tex:1179-1587`)**: Contain solely empirical MATLAB
  experiments (synthetic low-rank recovery, MovieLens100k, MovieLens1m, Jester benchmarks) and
  qualitative conclusions, with no formal mathematical theorems, propositions, lemmas, or
  corollaries.
- **Discrepancies and repairs**: Compiled-source discrepancies identified in Assumption 1(iv),
  Tables 1 and 2, Remark 1, Lemma 2 Eq. (12), Lemma 4, Proposition 1's proof step at the upper box
  boundary, Proposition 2's differentiability guard for dual uniqueness, and Section 3 (block
  gradient factors of `2`, strong convexity of $g$, Eq. (27) proximal term, capped-$\ell_1$
  proximal-linear $W$-update, proximal $P_m, P_n$ regularization / extrapolation cap, and
  post-continuation fixed-$(\beta, \gamma)$ regime) are documented in `## Formalization Notes`, with
  every substantive source discrepancy paired with an explicit Lean counterexample theorem and
  repaired formalization.
- **Non-vacuity witnesses**: Explicit non-stationary trajectories with verified
  Kurdyka--Łojasiewicz (`θ = 1 / 2`) geometry demonstrate joint satisfiability of all convergence
  hypotheses for `GenAltMin`, `GenASD`, and extrapolated capped-$\ell_1$ proximal-linear BCD.

## Module Map

- [Defs.lean](Papers/arxiv_2006_07702/Defs.lean) — sampling projection $P_\Omega$, quadratic losses, Assumptions 1--3
  (`IsConcaveRegularizer`, `IsStrictConcaveRegularizer`, `IsDiffConcaveRegularizer`), inverse-slope
  map $q(t)$, integral dual penalty $g(w)$, spectral functionals, Loewner box `IsBoxPSD`, PSD
  complementarity, spectral subdifferentials, KKT predicates, and Burer--Monteiro / block-dilation
  objectives.
- [ConcaveRegularizers.lean](Papers/arxiv_2006_07702/ConcaveRegularizers.lean) — scalar convex analysis on $[0, \infty)$,
  Assumption 1(iv) characterization and counterexample, Lemma 1 (`lemma:convex`), Lemma 2
  (`lemma:inverse`), and smooth non-strongly-convex counterexample.
- [RegularizerFamilies.lean](Papers/arxiv_2006_07702/RegularizerFamilies.lean) — Example 1 and all six regularizer families
  from Tables 1 and 2 (`traceInverseReg`, `cappedL1Reg`, `logDetReg`, `schattenPReg`, `scadReg`,
  `laplaceReg`), including strong-convexity moduli and Table 1/2 discrepancy checks.
- [SpectralCalculus.lean](Papers/arxiv_2006_07702/SpectralCalculus.lean) — Hoffman--Wielandt / Lemma 3 simultaneous
  diagonalization (`lem:simDiag`), Lemma 4 (`lemma:derivatives`) isolated-cluster eigenvalue
  derivatives and $3 \times 3$ partial-cluster counterexample, $C^k$ spectral sum calculus,
  spectral subgradient lifting, and Chandler Davis strong-convexity lifting.
- [BiconvexEquivalence.lean](Papers/arxiv_2006_07702/BiconvexEquivalence.lean) — matrix Fenchel--Young duality, global
  equivalence of Eq. (1) (`eqn:generalizedRelaxation`) and Eq. (4) (`eqn:linearizedinX`),
  Proposition 1 (`prop:linearizeInX`) full KKT equivalence, Remark 1 (`eqn:SDPCC`,
  `eqn:SDPCC_penalty`) scaling equivalence and counterexample, and Table 2 Trace-Inverse /
  Schatten-$p$ counterexamples.
- [LowRankFactorization.lean](Papers/arxiv_2006_07702/LowRankFactorization.lean) — SVD spectral bridge for $P P^\top$ and
  $P^\top P$, Proposition 2 (`eqn:BM_Wn`, `eqn:BM_Wr`) full-to-reduced Burer--Monteiro equivalence,
  Section 2.2 nonsymmetric block dilation (`exists_blockPSDMatrix_rank_eq`), and nuclear-norm
  characterization (`nuclearNorm_rectFactor_eq`).
- [AlternatingDescent.lean](Papers/arxiv_2006_07702/AlternatingDescent.lean) — Frobenius adjoint $\mathcal{A}^*$, block
  gradients `gradPm` / `gradPn` (and factor-`2` counterexample), Lipschitz bounds, block strong
  convexity, and exact steepest-descent line search `genASDStepLeft` / `genASDStepRight`.
- [SpectralWUpdate.lean](Papers/arxiv_2006_07702/SpectralWUpdate.lean) — exact spectral $W$-update `wUpdateMatrix`,
  box-constrained composite objective `rectNoiseCompositeObj`, coercivity under
  `Tendsto ρ atTop atTop`, and $W$-coordinate composite limiting-subdifferential cancellation.
- [AlternatingConvergence.lean](Papers/arxiv_2006_07702/AlternatingConvergence.lean) — `IsGenAltMinSeq` (`GenAltMin`) and
  `IsGenASDSeq` (`GenASD`) two-step abstract KL descent (`Optimization.IsKLDescentSeq`),
  cluster-set stationarity, coercive auto-boundedness, and full-sequence KL convergence.
- [AlternatingWitness.lean](Papers/arxiv_2006_07702/AlternatingWitness.lean) — joint non-stationary KL convergence witness
  (`exists_genAltMin_and_genASD_kl_convergence_witness`) satisfying both `IsGenAltMinSeq` and
  `IsGenASDSeq` with explicit `TauCeti.lojasiewiczProfile 4 (1 / 2)`.
- [ProximalWUpdate.lean](Papers/arxiv_2006_07702/ProximalWUpdate.lean) — spectral Loewner-box projection `projBoxPSD`,
  capped-$\ell_1$ smooth representation `cappedL1SmoothObj`, exact projected gradient step
  `cappedL1_proxLinearWStep_isMinOn`, and refutations of `manuscript.tex:1155, 1173`.
- [ProximalLyapunov.lean](Papers/arxiv_2006_07702/ProximalLyapunov.lean) — extrapolated capped-$\ell_1$ alternating
  proximal/proximal-linear scheme `IsCappedL1ProxSeq`, augmented Lyapunov objective
  `cappedL1AugCompositeObj`, block proximal descent, and critical-point transfer.
- [ProximalConvergence.lean](Papers/arxiv_2006_07702/ProximalConvergence.lean) — `isKLDescentSeq_cappedL1Prox` and
  `cappedL1Prox_convergence` proving monotone convergence, square-summable steps, cluster-set
  stationarity, and full-sequence KL convergence without differentiability of $\rho$.
- [ProximalUnextrapolated.lean](Papers/arxiv_2006_07702/ProximalUnextrapolated.lean) — direct unaugmented KL descent
  certificate `cappedL1Prox_unextrapolated_isKLDescentSeq` when $w_{\max} = 0$.
- [ProximalWitness.lean](Papers/arxiv_2006_07702/ProximalWitness.lean) — concrete extrapolated non-stationary KL witness
  (`exists_cappedL1Prox_kl_convergence_witness`) with $w_k = 1 / 2$ and explicit
  `HasLocalSubdiffKLAt` verification.
- [`PaperLib/Optimization/FirstOrder/BlockCoordinateDescentExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/BlockCoordinateDescentExt.lean) —
  paper-independent reusable two-step abstract KL descent (`Optimization.IsKLDescentSeq`) and
  Xu--Yin block sufficient-decrease library.

## Source Correspondence Summary

| Compiled Source Item (`manuscript.tex`) | Primary Lean Declarations (`Papers.arxiv_2006_07702`) | Status / Notes |
|:--- |:--- |:--- |
| Sec. 1 (`L93-159`): $P_\Omega$, $\phi$, Eq. (1) (`eqn:generalizedRelaxation`) | `entryProj`, `noisyCompletionLoss`, `quadLoss`, `genRelaxObj` | Faithful (`Defs.lean`) |
| Assumptions 1--3 (`L160-180`, `As:concave`, `As:strict`, `As:differentiable`) | `IsConcaveRegularizer`, `IsStrictConcaveRegularizer`, `IsDiffConcaveRegularizer`, `concaveSubdiffIci_zero_nonempty_iff`, `exists_indicator_pos_counterexample_subdiff_zero_empty` | Amended Assumption 1(iv) (`## Formalization Notes` §1) |
| Table 1 (`L182-206`, `table:functions`), LogDet/Schatten-$p$ (`L218-243`), nuclear norm (`L136-143`) | `traceInverseReg`, `cappedL1Reg`, `logDetReg`, `schattenPReg`, `scadReg`, `laplaceReg`, `tableOne_discrepancies`, `raw_log_shift_not_zero_at_zero`, `nuclearNorm_rectFactor_eq` | Repaired Table 1 discrepancies (`## Formalization Notes` §2) |
| Sec. 2 (`L279-367`): Eq. (4) (`eqn:linearizedinX`), $q(t)$, $g(w)$ | `regInvSlope`, `dualPenaltyScalar`, `biconvexSDPObj` | Faithful (`Defs.lean`, `ConcaveRegularizers.lean`) |
| Remark 1 (`L316-345`, `eqn:SDPCC`, `eqn:SDPCC_penalty`) | `sdpccObj`, `sdpccPenaltyObj`, `sdpccPenaltyObj_eq_biconvexSDPObj_cappedL1`, `sdpccPenaltyObj_scale_counterexample` | Repaired scaling $W = \gamma U$ (`## Formalization Notes` §3) |
| Lemma 1 (`L369-374`, `lemma:convex`) | `antitoneOn_dualPenaltyScalar`, `convexOn_dualPenaltyScalar`, `strictConvexOn_dualPenaltyScalar_of_diff`, `hasDerivAt_dualPenaltyScalar_of_strict`, `contDiffOn_dualPenaltyScalar_of_strict` | Faithful (`ConcaveRegularizers.lean`) |
| Lemma 2 (`L376-390`, `lemma:inverse`) | `convexSubdiffOn_dualPenaltyScalar_eq`, `exists_mem_regSubdiff_neg_mem_convexSubdiffOn`, `deriv_dualPenaltyScalar_derivWithin`, `exists_traceInverse_deriv_inv_counterexample` | Repaired Eq. (12) (`## Formalization Notes` §4) |
| Example 1 (`L439-488`) | `exampleOneReg`, `isConcaveRegularizer_exampleOneReg` | Faithful (`RegularizerFamilies.lean`) |
| Lemma 3 (`L632-658`, `lem:simDiag`) | `simDiag_minimizer_of_isMinOn`, `commute_of_orbital_inner_min`, `exists_simultaneous_diag_of_commute` | Generalizes beyond $X \succ 0$ (`SpectralCalculus.lean`) |
| Lemma 4 (`L662-673`, `lemma:derivatives`) & subdifferentials (`L675-689`) | `hasFDerivAt_sum_eigenvalues₀_cluster`, `hasFDerivAt_eigenvalues₀_of_simple`, `hasFDerivAt_spectralSum_of_contDiffOn`, `not_differentiableAt_partial_cluster_fin3`, `mem_spectralSuperdiff_imp_supergrad`, `mem_spectralConvexSubdiff_imp_subgrad` | Repaired isolated-cluster condition (`## Formalization Notes` §5) |
| Proposition 1 (`L293-313, 679-727`, `prop:linearizeInX`) | `IsGenRelaxKKT`, `IsBiconvexSDPKKT`, `isMinOn_biconvexSDPObj_iff`, `isGenRelaxKKT_iff_exists_isBiconvexSDPKKT`, `exists_cappedL1_kkt_nonzero_eig_upper_bound` | Faithful theorem; proof gap at $\lambda_i(W) = \kappa$ repaired (`## Formalization Notes` §6) |
| Table 2 (`L735-749`, `table:functionsG`) | `isConcaveRegularizer_*`, `dualPenaltyScalar_schattenPReg`, `tableTwo_discrepancies`, `tableTwo_traceInverse_and_schattenP_counterexamples` | Repaired Table 2 entries (`## Formalization Notes` §7) |
| Sec. 2.1 Proposition 2 (`L752-820`, `eqn:BM_Wn`, `eqn:BM_Wr`) | `svdDualFull`, `svdDualReduced`, `svdDual_structure_and_optimality`, `eq_svdDual_of_isMinOn_of_isDiffConcaveRegularizer`, `isMinOn_bmFullObj_iff_isMinOn_bmReducedObj`, `descent_direction_bmFullObj_iff_bmReducedObj` | Faithful; dual uniqueness under Assumption 3 (`## Formalization Notes` §8) |
| Sec. 2.2 (`L822-863`, `eqn:genAltMin`) | `blockPSDMatrix`, `stackedFactor`, `exists_blockPSDMatrix_rank_eq`, `bmReducedObj_stackedFactor_eq_rectFactorObj`, `nuclearNorm_rectFactor_eq` | Faithful (`LowRankFactorization.lean`) |
| Sec. 3.1 `GenAltMin` (`L945-1033`, `eqn:rectnoise`, `eqn:Pm_update`, `Agorthim:NoiseAltMin`) | `rectNoiseObj`, `gradPm`, `gradPn`, `unrepaired_gradPm_counterexample`, `wUpdateMatrix`, `IsGenAltMinSeq` | Repaired gradient factor `2`; fixed-$(\beta, \gamma)$ (`## Formalization Notes` §9) |
| Sec. 3.2 `GenASD` (`L1104-1141`, `alg:GenASD`) | `genASDStepLeft`, `genASDStepRight`, `genASDStepLeft_decrease`, `genASDStepRight_decrease`, `IsGenASDSeq` | Repaired gradient factor `2`; fixed-$(\beta, \gamma)$ (`## Formalization Notes` §9) |
| Sec. 3.3 Convergence (`L1144-1175`, `eqn:prox_update`, `eqn:prox_lin_update`) | `genAltMin_convergence`, `genAltMin_coercive_bounds`, `genASD_convergence`, `genASD_coercive_bounds`, `exists_diff_not_strongConvex_dualPenaltyScalar`, `exists_genAltMin_and_genASD_kl_convergence_witness`, `projBoxPSD`, `cappedL1_proxLinearWStep_isMinOn`, `IsCappedL1ProxSeq`, `cappedL1Prox_convergence`, `cappedL1Prox_unextrapolated_isKLDescentSeq`, `unrepaired_prox_update_indep_of_var`, `unrepaired_cappedL1_proxLinear_counterexample`, `exists_cappedL1Prox_kl_convergence_witness` | Repaired strong-convexity gap, Eq. (27), and capped-$\ell_1$ update (`## Formalization Notes` §9) |
