# Refined Bounds for Randomized Experimental Design (`arXiv:2012.15726`)

Lean 4 formalization of **Geovani Rizk, Igor Colin, Albert Thomas, and Moez Draief**,
*"Refined bounds for randomized experimental design"* (`arXiv:2012.15726`, 2020-12-22).

## Mathematical Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, and counterexamples in this
formalization are proved completely in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axiomatic assumptions.

- **Covered sections and appendices**:
  - **Section 2 & Appendix C (`preliminaries.tex`, `linear-bandits.tex`)**: E- and G-optimal
    experimental design criteria (`f_E`, `f_G`), information matrices `M(μ)`, Kiefer–Wolfowitz
    equivalence between relaxed G-optimality and local D-optimality (`f_{G,n}^* = d / n`), and
    closed-form global optimality of the ridge regression estimator.
  - **Section 3 & Appendix A.2.3 (`convergence.tex`, `concentration.tex`)**: non-asymptotic
    high-probability relative-error convergence bounds for i.i.d. randomized sampling from relaxed
    E- and G-optimal designs (`thm:big-result` and the refined intrinsic-dimension G-optimal
    convergence theorem), together with non-degenerate domain instantiations.
  - **Appendix A.1–A.2 (`concentration.tex`)**: conjugation and transfer rules, trace and
    logarithm monotonicity, Lieb-concavity Master Tail Bound (`thm:master-bound`), Matrix
    Chernoff bounds (`thm:chernoff-matrix`), Matrix Bennett bounds (`lma:bennett`, `thm:bennett`),
    and Matrix Bernstein MGF and tail bounds (`lma:bernstein`, `thm:bernstein`).
  - **Section 3.1 & Appendix B (`convergence.tex`, `intdim.tex`)**: standard intrinsic dimension
    (`intdim`), functional-calculus Markov inequality (`lma:intdim-markov`), convex trace bounds
    (`lma:intdim-cvx`, `lma:updim-cvx`), intrinsic-dimension Matrix Hoeffding (`thm:hoef-intdim`),
    upper and lower intrinsic dimensions (`updim`, `lowdim`), refined intrinsic Matrix Chernoff
    (`thm:chernoff-matrix-int`), and refined intrinsic Matrix Bernstein.
- **Discrepancies and repairs**: Ten mathematical discrepancies and statement adjustments in the
  compiled preprint statements are documented in `## Formalization Notes`, with both
  machine-checked counterexamples to the literal statements and proved adjusted formulations.
- **Non-theorem content**: Section 4 and Appendix D (`experiments.tex`, `experiment_details.tex`)
  report empirical simulation benchmarks without mathematical theorem statements and lie outside
  the formalization scope.

## Module Map

All declarations live inside `namespace Papers.arxiv_2012_15726`:

- [`Papers/arxiv-2012.15726.lean`](Papers/arxiv_2012_15726/): Top-level entry module re-exporting
  all six leaf modules below.
- [`Papers/arxiv-2012.15726/MatrixLemmas.lean`](Papers/arxiv_2012_15726/MatrixLemmas.lean): Appendix A.1–A.2 matrix Loewner
  order rules (`conjugation_rule`, `transfer_rule`), functional-calculus trace and logarithm
  monotonicity (`trace_cfc_mono_of_le`, `log_mono_of_posDef_le`), and Master Tail Bounds
  (`master_bound_lambdaMax`, `master_bound_norm_of_posSemidef`, `master_bound_lambdaMin`,
  `not_master_bound_norm_symm`).
- [`Papers/arxiv-2012.15726/MatrixChernoff.lean`](Papers/arxiv_2012_15726/MatrixChernoff.lean): Appendix A.2.1 positive
  semidefinite matrix MGF bound (`mgf_bound_posSemidef`), Matrix Chernoff inequalities
  (`chernoff_matrix_lambdaMin`, `chernoff_matrix_norm`), exponential-form corollary
  (`chernoff_matrix_lambdaMin_exp`, `chernoff_matrix_lambdaMin_exp_weak`), and canonical-basis
  tightness remark (`canonical_basis_norm_eq_card_mul_mean`).
- [`Papers/arxiv-2012.15726/MatrixBernstein.lean`](Papers/arxiv_2012_15726/MatrixBernstein.lean): Appendix A.2.2 Matrix
  Bennett MGF and tail bounds (`bennett_mgf_bound`, `bennett_mgf_bound_of_norm_le`,
  `bennett_matrix_lambdaMax`, `bennett_matrix_norm`, `not_bennett_matrix_norm_prefactor_one`) and
  Matrix Bernstein MGF and tail bounds (`bernstein_mgf_bound`, `bernstein_mgf_bound_loewner`,
  `not_bernstein_mgf_bound_matrix_var`, `bernstein_matrix_lambdaMax`, `bernstein_matrix_norm`,
  `not_bernstein_matrix_norm_prefactor_one`).
- [`Papers/arxiv-2012.15726/IntrinsicDimension.lean`](Papers/arxiv_2012_15726/IntrinsicDimension.lean): Section 3.1 and
  Appendix B standard intrinsic dimension (`intdim`), functional-calculus Markov inequality
  (`intdim_markov_lambdaMax`, `intdim_markov_norm_of_posSemidef`,
  `not_intdim_markov_norm_hermitian`), convex trace bounds (`intdim_cvx`, `updim_cvx`,
  `updim_cvx_le_intdim_cvx`), intrinsic-dimension Matrix Hoeffding (`hoef_intdim`), upper/lower
  intrinsic dimensions (`updim`, `lowdim`), refined intrinsic Matrix Chernoff
  (`chernoff_matrix_int_lambdaMin`, `chernoff_matrix_int_norm`), and refined intrinsic Matrix
  Bernstein (`bernstein_matrix_int_lambdaMax`, `bernstein_matrix_int_norm`,
  `bernstein_matrix_int_norm_quarter`, `not_bernstein_matrix_int_unscaled`).
- [`Papers/arxiv-2012.15726/OptimalDesign.lean`](Papers/arxiv_2012_15726/OptimalDesign.lean): Section 2, Section 3, and
  Appendix C optimal design criteria (`designInfoMatrix`, `eOptimality`, `gOptimality`,
  `eOptimalSampleValue`, `gOptimalSampleValue`), Kiefer–Wolfowitz equivalence
  (`isGOptimalDesign_iff_isLocallyDOptimal`, `gOptimalSampleValue_eq_card_div`), matrix inverse
  perturbation bounds (`inv_sub_inv_eq`, `norm_inv_le_of_lambdaMin_ge`,
  `gOptimality_inv_le_of_inv_sub`), sampling covariance variance norm bound
  (`norm_designSampleCov_le_half_sigmaSq`), and ridge regression closed-form optimality
  (`ridgeDesignMatrix_mulVec_ridgeEstimator`, `isMinOn_ridgeObjective_ridgeEstimator_half`,
  `ridgeEstimator_isMinOn_two_mul`).
- [`Papers/arxiv-2012.15726/Convergence.lean`](Papers/arxiv_2012_15726/Convergence.lean): Section 3 and Appendix A.2.3
  high-probability convergence bounds for randomized E- and G-optimal experimental design
  (`thm:big-result` and the refined intrinsic-dimension G-optimal convergence theorem) together
  with non-degenerate domain witnesses.
- `## Formalization Notes`: Detailed account of the ten compiled
  statement discrepancies and adjustments in `arXiv:2012.15726` alongside their Lean 4
  counterexamples and amended theorems.

## Formalization Notes

The notes below record ten mathematical statement discrepancies and adjustments identified in the
compiled LaTeX source of Geovani Rizk, Igor Colin, Albert Thomas, and Moez Draief, *"Refined bounds
for randomized experimental design"* (`arXiv:2012.15726`, 2020-12-22), together with their
machine-checked counterexamples and amended theorems in `Papers/arxiv_2012_15726/`.

---

### 1. Master Tail Bound: Operator Norm vs. Maximum Eigenvalue (`thm:master-bound`)

- **Source location**: `concentration.tex:121-131`
  (`thm:master-bound`).
- **Note**: For general i.i.d. symmetric matrices $\mathbf{X}_1, \dots, \mathbf{X}_n$, the
  first inequality is stated for the spectral norm $\|\sum_{i=1}^n \mathbf{X}_i\| \geq t$,
  whereas the proof bounds $\exp(\eta \|\sum \mathbf{X}_i\|) \leq \trace \exp(\eta \sum \mathbf{X}_i)$,
  which holds for $\eta \lambda_{\mathrm{max}}(\sum \mathbf{X}_i)$ rather than $\eta \|\sum \mathbf{X}_i\|$
  when $\sum \mathbf{X}_i$ has negative eigenvalues.
- **Counterexample (`MatrixLemmas.lean`, `not_master_bound_norm_symm`)**: Take $d = 1$, $n = 1$,
  deterministic $\mathbf{X}_1 = (-1)$, and $t = 1$. Then $\mathbb{P}(\|\mathbf{X}_1\| \geq 1) = 1$,
  whereas $\inf_{\eta > 0} e^{-\eta} \trace \exp(\log \mathbb{E} \exp(\eta \mathbf{X}_1)) = \inf_{\eta > 0} e^{-2\eta} = 0$.
- **Repair (`MatrixLemmas.lean`)**:
  - `master_bound_lambdaMax`: replaces $\|\sum_{i=1}^n \mathbf{X}_i\|$ with
    $\lambda_{\mathrm{max}}(\sum_{i=1}^n \mathbf{X}_i)$ for general symmetric random matrices.
  - `master_bound_norm_of_posSemidef`: retains $\|\sum_{i=1}^n \mathbf{X}_i\|$ when each
    $\mathbf{X}_i$ is positive semidefinite (so $\|\sum \mathbf{X}_i\| = \lambda_{\mathrm{max}}(\sum \mathbf{X}_i)$).

---

### 2. Exponential Matrix Chernoff Corollary: Missing Sample-Size Factor $n$

- **Source location**: `concentration.tex:184-190`
  (Corollary following `thm:chernoff-matrix`).
- **Note**: Theorem `thm:chernoff-matrix` (`concentration.tex:172-173`) has exponent
  $n \lambda_{\mathrm{min}}(\mathbb{E}\mathbf{X}_1) / L$, while the exponential corollary on line 188
  omits the factor $n$ and writes $d \exp(-\varepsilon^2 \lambda_{\mathrm{min}}(\mathbb{E}\mathbf{X}_1) / (2L))$.
  (Since $n \geq 1$, the printed bound remains algebraically valid as a weaker inequality,
  though it does not decay exponentially in $n$.)
- **Formalization (`MatrixChernoff.lean`)**:
  - `chernoff_matrix_lambdaMin_exp`: proves the sharp bound with the factor $n$ in the exponent,
    $d \exp(-n \varepsilon^2 \lambda_{\mathrm{min}}(\mathbb{E}\mathbf{X}_1) / (2L))$.
  - `chernoff_matrix_lambdaMin_exp_weak`: also proves the literal printed inequality for $n \geq 1$.

---

### 3. Matrix Bennett Inequality: Two-Sided Operator Norm Prefactor $d$ vs. $2d$ (`thm:bennett`)

- **Source location**: `concentration.tex:291-298`
  (`thm:bennett`).
- **Note**: Under the two-sided assumption $\|\mathbf{X}_1\| \leq L$, the two-sided tail
  bound for $\|\sum_{i=1}^n \mathbf{X}_i\|$ is stated with prefactor $d$ rather than $2d$. Applying
  the one-sided upper-tail bound to both $+\mathbf{X}_i$ and $-\mathbf{X}_i$ via a union bound
  produces prefactor $2d$.
- **Counterexample (`MatrixBernstein.lean`, `not_bennett_matrix_norm_prefactor_one`)**:
  Take $d = 1$, $n = 1$, Rademacher $\mathbf{X}_1 \in \{-1, +1\}$ with probability $1/2$ each,
  $L = 1$, $\sigma^2 = 1$, and $t = 1$. Then $\mathbb{P}(\|\mathbf{X}_1\| \geq 1) = 1$, whereas
  $d \exp(-n \sigma^2 h(Lt / (n \sigma^2)) / L^2) = 1 \cdot \exp(-(2 \log 2 - 1)) = e / 4 < 1$.
- **Repair (`MatrixBernstein.lean`)**:
  - `bennett_matrix_lambdaMax`: one-sided bound on $\lambda_{\mathrm{max}}(\sum_{i=1}^n \mathbf{X}_i)$
    with prefactor $d$ under $\mathbf{X}_i \preceq L \mathbf{I}$.
  - `bennett_matrix_norm`: two-sided bound on $\|\sum_{i=1}^n \mathbf{X}_i\|$ with prefactor $2d$
    under $\|\mathbf{X}_i\| \leq L$.

---

### 4. Matrix Bernstein MGF Lemma (`lma:bernstein`) and Tail Bound (`thm:bernstein`)

- **Source location**: `concentration.tex:368-393`
  (`thm:bernstein` and `lma:bernstein`).
- **Discrepancies**:
  1. **MGF matrix-variance exponent (`lma:bernstein`, lines 385–391)**: Assuming only operator-norm
     bounds $\|\mathbb{E}[\mathbf{X}^2]\| \leq \sigma^2$ and
     $\|\mathbb{E}[(\mathbf{X})_+^q]\| \leq \frac{q!}{2} \sigma^2 c^{q-2}$ does not imply the
     matrix-order MGF bound $\mathbb{E} \exp(t \mathbf{X}) \preceq \exp(\frac{t^2/2}{1 - ct} \mathbb{E}[\mathbf{X}^2])$,
     because higher moments in a small-variance coordinate can exceed $\mathbb{E}[\mathbf{X}^2]$ in
     the Loewner order even when their operator norms are bounded by $\sigma^2$.
  2. **Two-sided norm prefactor and linear term (`thm:bernstein`, line 377)**: The two-sided tail
     bound for $\|\sum_{i=1}^n \mathbf{X}_i\|$ is stated with prefactor $d$ and threshold
     $\sqrt{2 n \sigma^2 t} + c t$ instead of prefactor $2d$ and threshold
     $\sqrt{2 n \sigma^2 t} + 2 c t$ (from solving $u^2 / (2(n \sigma^2 + c u)) \geq t$ and taking
     a union bound over $\pm \mathbf{X}_i$).
- **Counterexamples (`MatrixBernstein.lean`)**:
  - `not_bernstein_mgf_bound_matrix_var`: On $2 \times 2$ diagonal matrices with $p = 10^{-6}$,
    $\mathbf{X} = \mathrm{diag}(10, 0)$ with probability $p$ and
    $\mathbf{X} = \mathrm{diag}(-10p/(1-p), \pm 1)$ with probability $(1-p)/2$ each, we have
    $\mathbb{E}\mathbf{X} = \mathbf{0}$, $\|\mathbb{E}[\mathbf{X}^2]\| = 1 - p \leq 1$, and
    $\|\mathbb{E}[(\mathbf{X})_+^q]\| \leq \frac{q!}{2} \cdot 1 \cdot 1^{q-2}$ for all $q \geq 3$,
    yet at $t = 1/2 \in (0, 1)$, the $(0,0)$ entry of $\mathbb{E}\exp(t\mathbf{X})$ strictly
    exceeds that of $\exp(\frac{t^2/2}{1 - ct} \mathbb{E}[\mathbf{X}^2])$.
  - `not_bernstein_matrix_norm_prefactor_one`: For $d = 1$, $n = 1$, Rademacher
    $\mathbf{X}_1 \in \{-1, +1\}$, $\sigma^2 = 1$, $c = 1$, and $t = 1/10$,
    $\mathbb{P}(\|\mathbf{X}_1\| \geq \sqrt{2/10} + 1/10) = 1 > e^{-1/10} = d e^{-t}$.
- **Repairs (`MatrixBernstein.lean`)**:
  - `bernstein_mgf_bound`: proves $\mathbb{E}\exp(t\mathbf{X}) \preceq \exp(\frac{t^2/2}{1 - ct} \sigma^2 \mathbf{I})$
    under the operator-norm moment hypotheses.
  - `bernstein_mgf_bound_loewner`: proves $\mathbb{E}\exp(t\mathbf{X}) \preceq \exp(\frac{t^2/2}{1 - ct} \mathbb{E}[\mathbf{X}^2])$
    under the Loewner moment hypothesis $\mathbb{E}[(\mathbf{X})_+^q] \preceq \frac{q!}{2} c^{q-2} \mathbb{E}[\mathbf{X}^2]$.
  - `bernstein_matrix_lambdaMax` and `bernstein_matrix_norm`: prove the one-sided bound (prefactor
    $d$) and two-sided bound (prefactor $2d$) with threshold $\sqrt{2 n \sigma^2 t} + 2 c t$.
    Both theorems explicitly require a uniform operator-norm bound $\|\mathbf{X}_i\| \leq B$
    almost surely to guarantee Bochner integrability of $\mathbf{X}_i$, $\mathbf{X}_i^2$,
    $(\mathbf{X}_i)_+^q$, and $\exp(t\mathbf{X}_i)$, and `bernstein_matrix_norm` additionally
    requires the negative-part moment bound
    $\|\mathbb{E}[(-\mathbf{X}_i)_+^q]\| \leq \frac{q!}{2} \sigma^2 c^{q-2}$ for $q \geq 3$
    to apply the one-sided tail bound to $-\mathbf{X}_i$.

---

### 5. Functional-Calculus Markov Inequality (`lma:intdim-markov`)

- **Source location**: `intdim.tex:37-50`
  (`lma:intdim-markov`).
- **Note**: For a general Hermitian matrix $\mathbf{Z}$ and non-decreasing $\psi \geq 0$,
  the lemma states $\mathbb{P}(\|\mathbf{Z}\| \geq t) \leq \psi(t)^{-1} \mathbb{E} \trace(\psi(\mathbf{Z}))$,
  and the proof asserts $\|\psi(\mathbf{Z})\| \geq \psi(\|\mathbf{Z}\|)$. When $\mathbf{Z}$ has
  negative eigenvalues, $\|\mathbf{Z}\| = \max(\lambda_{\mathrm{max}}(\mathbf{Z}), -\lambda_{\mathrm{min}}(\mathbf{Z}))$
  can exceed $\lambda_{\mathrm{max}}(\mathbf{Z})$, so $\|\psi(\mathbf{Z})\| = \psi(\lambda_{\mathrm{max}}(\mathbf{Z}))$
  can be strictly smaller than $\psi(\|\mathbf{Z}\|)$.
- **Counterexample (`IntrinsicDimension.lean`, `not_intdim_markov_norm_hermitian`)**: Take $d = 1$,
  deterministic $\mathbf{Z} = (-1)$, $\psi(x) = \max(x, 0)$, and $t = 1$. Then
  $\mathbb{P}(\|\mathbf{Z}\| \geq 1) = 1$, while $\psi(1)^{-1} \mathbb{E}\trace(\psi(\mathbf{Z})) = 0$.
- **Repairs (`IntrinsicDimension.lean`)**:
  - `intdim_markov_lambdaMax`: bounds $\mathbb{P}(\lambda_{\mathrm{max}}(\mathbf{Z}) \geq t)$
    for general Hermitian $\mathbf{Z}$.
  - `intdim_markov_norm_of_posSemidef`: bounds $\mathbb{P}(\|\mathbf{Z}\| \geq t)$ when
    $\mathbf{Z}$ is almost surely positive semidefinite (so $\|\mathbf{Z}\| = \lambda_{\mathrm{max}}(\mathbf{Z})$).

---

### 6. Intrinsic-Dimension Matrix Hoeffding (`thm:hoef-intdim`)

- **Source location**: `intdim.tex:80-87`
  (`thm:hoef-intdim`).
- **Note**: Line 85 writes $\intdim(\mathbf{Z})$ in the prefactor of the right-hand side,
  where $\mathbf{Z}$ is an unbound symbol; the proof (`intdim.tex:108-112`) evaluates $\intdim$ at
  the deterministic expectation $\mathbb{E}\mathbf{S}_n$ (and tacitly assumes $\mathbb{E}\mathbf{S}_n \neq \mathbf{0}$
  so that $1 \leq \intdim(\mathbb{E}\mathbf{S}_n)$).
- **Repair (`IntrinsicDimension.lean`, `hoef_intdim`)**: Replaces $\intdim(\mathbf{Z})$ with
  $\intdim(\mathbb{E}\mathbf{S}_n)$ under $\mathbb{E}\mathbf{S}_n \neq \mathbf{0}$.

---

### 7. Refined Intrinsic-Dimension Matrix Bernstein (`intdim.tex:233-264`)

- **Source location**: `intdim.tex:233-264`
  (Theorem and Proof at the end of Appendix B).
- **Discrepancies**:
  1. **Deviation scaling**: Line 241 writes $\mathbb{P}(\|\mathbf{S}_n\| \geq \sqrt{t})$ instead of
     $\mathbb{P}(\|\mathbf{S}_n\| \geq \sqrt{n}\, t)$ (which appears in the proof on lines 251 and 259).
  2. **Variance norm exponent**: Lines 236 and 241 write $\|\mathbf{V}\|^2$ in place of $\|\mathbf{V}\|$
     (whereas the proof uses $\sigma^2 = \|\mathbf{V}\|$ on lines 251–262, matching
     `convergence.tex:115`).
  3. **Upper interval endpoint**: Line 236 writes $t < 3 n \|\mathbf{V}\| / L$ instead of
     $t \leq 3 \sqrt{n} \|\mathbf{V}\| / L$ (arising from writing $Lt / (3n)$ in place of
     $Lt / (3\sqrt{n})$ on line 251 when bounding $\sigma^2 + Lt / (3\sqrt{n}) \leq 2\sigma^2$).
  4. **Two-sided prefactor**: Line 241 writes $\tilde{d}$ instead of $2\tilde{d}$ for the
     two-sided spectral norm $\|\mathbf{S}_n\|$.
  5. **Condition $\|\mathbf{V}\| \geq 1/4$ in $\tilde{d}$**: From $t > \sqrt{n}\|\mathbf{V}\|$,
     one has $t^2 / (4\|\mathbf{V}\|) > n \|\mathbf{V}\| / 4$, which bounds $n / 16$ only when
     $\|\mathbf{V}\| \geq 1/4$.
- **Counterexamples (`IntrinsicDimension.lean`, `not_bernstein_matrix_int_unscaled`)**:
  - Part (a) exhibits $d = 2$, $n = 100$, $L = 1$, $\mathbf{V} = \mathrm{diag}(1, 1/2)$, and
    $t = 20$ (satisfying $\sqrt{n}\|\mathbf{V}\| + L/(3\sqrt{n}) < t \leq 3\sqrt{n}\|\mathbf{V}\|/L$),
    where $\mathbb{P}(\|\mathbf{S}_{100}\| \geq \sqrt{20}) \geq 2^{-100} > 4 e^{-100} \geq 2\tilde{d} e^{-t^2/(4\|\mathbf{V}\|)}$.
  - Part (b) exhibits $n = 16$ and $\mathbf{V} = \mathrm{diag}(1/16, 1/32)$ ($\|\mathbf{V}\| = 1/16 < 1/4$),
    showing $\exp(-n(1 - \kappa^{-1})/16) < \exp(-n\|\mathbf{V}\|(1 - \kappa^{-1})/4)$.
- **Repairs (`IntrinsicDimension.lean`)**:
  - `bernstein_matrix_int_lambdaMax` and `bernstein_matrix_int_norm`: prove the one-sided
    (prefactor $\tilde{d}$) and two-sided (prefactor $2\tilde{d}$) bounds for
    $\|\mathbf{S}_n\| \geq \sqrt{n}\, t$ on $\sqrt{n}\|\mathbf{V}\| + L/(3\sqrt{n}) < t \leq 3\sqrt{n}\|\mathbf{V}\|/L$
    with $\tilde{d} = \updim(\mathbf{V}) + \lowdim(\mathbf{V}) \exp(-n\|\mathbf{V}\|(1 - \kappa^{-1})/4)$.
  - `bernstein_matrix_int_norm_quarter`: specializes to the simplified $\exp(-n(1 - \kappa^{-1})/16)$
    form under the explicit hypothesis $1/4 \leq \|\mathbf{V}\|$.

---

### 8. Ridge Regression Penalty Scaling (`linear-bandits.tex:28-34`)

- **Source location**: `linear-bandits.tex:28-34`.
- **Note**: Line 28 defines the ridge estimator $\hat{\theta}_t(\lambda)$ as minimizing
  $\sum_{s=1}^t (\theta^\top \mathbf{x}_s - r_s)^2 + \frac{\lambda}{2} \|\theta\|^2$, while lines
  32–34 write the closed-form solution $\hat{\theta}_t(\lambda) = (\mathbf{X}_t^\top \mathbf{X}_t + \lambda \mathbf{I}_d)^{-1} \mathbf{X}_t^\top \mathbf{r}_t$.
  Differentiating $\sum_{s=1}^t (\theta^\top \mathbf{x}_s - r_s)^2 + \frac{\lambda}{2} \|\theta\|^2$
  yields the normal matrix $\mathbf{X}_t^\top \mathbf{X}_t + \frac{\lambda}{2} \mathbf{I}_d$, whereas
  $\mathbf{X}_t^\top \mathbf{X}_t + \lambda \mathbf{I}_d$ corresponds to penalty $\lambda \|\theta\|^2$.
- **Formalization (`OptimalDesign.lean`)**:
  - `isMinOn_ridgeObjective_ridgeEstimator_half`: proves that $\hat{\theta}_t(\lambda / 2) = (\mathbf{X}_t^\top \mathbf{X}_t + (\lambda/2)\mathbf{I}_d)^{-1} \mathbf{X}_t^\top \mathbf{r}_t$
    globally minimizes $\theta \mapsto \sum_{s=1}^t (\theta^\top \mathbf{x}_s - r_s)^2 + \frac{\lambda}{2} \|\theta\|^2$.
  - `ridgeEstimator_isMinOn_two_mul`: proves that $\hat{\theta}_t(\lambda) = (\mathbf{X}_t^\top \mathbf{X}_t + \lambda\mathbf{I}_d)^{-1} \mathbf{X}_t^\top \mathbf{r}_t$
    globally minimizes $\theta \mapsto \sum_{s=1}^t (\theta^\top \mathbf{x}_s - r_s)^2 + \lambda \|\theta\|^2$.

---

### 9. Randomized E- and G-Optimal Convergence (`thm:big-result`)

- **Source location**: `convergence.tex:46-64` (`thm:big-result`) and `concentration.tex:400-432`.
- **Adjustments (`Convergence.lean`)**:
  - **Non-degenerate confidence and sample-size conditions**: In `convergence.tex:48-50`,
    $\delta = 0$ makes $\log(d / \delta)$ undefined/infinite, and equality
    $n = 2 L \|\mathbf{M}(\mu_E^\star)^{-1}\| \log(d / \delta)$ yields denominator
    $\sqrt{1} - 1 = 0$ in the E-optimal bound. Both `eOptimal_randomized_convergence` and
    `gOptimal_randomized_convergence_explicit` therefore require $0 < \delta$,
    $0 < \log(d / \delta)$, and strict inequality $2 L \|\mathbf{M}(\mu^\star)^{-1}\| \log(d / \delta) < n$.
  - **Logarithmic factor in the G-optimal leading term**: In `convergence.tex:61`, the
    leading term is written with $\log(d / \delta)$, whereas the two-sided Matrix Bennett
    bound (`bennett_matrix_norm`, prefactor $2d$) produces $\log(2 d / \delta)$ in both
    `gOptimal_randomized_convergence_explicit` and `gOptimal_randomized_convergence_isLittleO`.

---

### 10. Refined Intrinsic-Dimension G-Optimal Convergence (`convergence.tex:110-123`)

- **Source location**: `convergence.tex:110-123`.
- **Adjustments (`Convergence.lean`)**:
  - **Chernoff, spectral-gap, and Bernstein window hypotheses**: Both
    `gOptimal_refined_intdim_convergence` and `gOptimal_refined_intdim_convergence_quarter` add
    $0 < \delta$, $0 < \log(d / \delta)$, the Chernoff lower-tail condition
    $2 L \|\mathbf{M}(\mu_G^\star)^{-1}\| \log(d / \delta) < n$, and the spectral-gap
    assumption $0 < \lambda_{\mathrm{min}}(\mathbf{V}) < \|\mathbf{V}\|$ on
    $\mathbf{V} = \text{designSampleCov } x\, \mu^\star$, together with the Appendix B
    Bernstein window conditions `ht_lo`
    ($\sqrt{n} \|\mathbf{V}\| + L / (3 \sqrt{n}) < \sqrt{4 \|\mathbf{V}\| \log(2 \tilde{d} / \delta)}$)
    and `ht_hi` ($\sqrt{4 \|\mathbf{V}\| \log(2 \tilde{d} / \delta)} \leq 3 \sqrt{n} \|\mathbf{V}\| / L$).
    Note that `ht_lo` upper-bounds $n$ for fixed $\delta$.
  - **Two-sided log factor and finite-$n$ denominator**: Both theorems replace
    $\log(\tilde{d} / \delta)$ with $\log(2 \tilde{d}_{\mathrm{exact}} / \delta)$ (respectively
    $\log(2 \tilde{d} / \delta)$) from the two-sided Matrix Bernstein prefactor, and drop
    $+ o(1 / \sqrt{n})$ in favor of the explicit finite-$n$ factor $(1 - \varepsilon_h)^{-1}$.
  - **Condition $1/4 \leq \|\mathbf{V}\|$**: `gOptimal_refined_intdim_convergence` retains the
    exact decay exponent $-n \|\mathbf{V}\| (1 - \kappa^{-1}) / 4$ in
    $\tilde{d}_{\mathrm{exact}}$, while `gOptimal_refined_intdim_convergence_quarter` recovers
    the paper's $-n (1 - \kappa^{-1}) / 16$ in $\tilde{d}$ under the explicit hypothesis
    $1 / 4 \leq \|\mathbf{V}\|$.

## Source & Attribution

- **Title**: *Refined bounds for randomized experimental design*
- **Author(s)**: Geovani Rizk, Igor Colin, Albert Thomas, Moez Draief
- **Copyright**: Copyright © 2020 Geovani Rizk, Igor Colin, Albert Thomas, Moez Draief
- **Source**: <https://arxiv.org/abs/2012.15726> (`arXiv:2012.15726`, version 1, 2020-12-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 5 of the Creative Commons Attribution 4.0
  International Public License (<https://creativecommons.org/licenses/by/4.0/legalcode#s5>), the
  licensed material is offered as-is and as-available, and no representations or warranties of any
  kind are made concerning the licensed material, whether express, implied, statutory, or
  otherwise.
- **Modifications / Adaptation Notice**: This repository directory contains an AI-generated Lean 4
  formalization adapted from the source preprint (`arXiv:2012.15726`), translating the mathematical
  definitions, statements, and proofs into machine-checked Lean 4 modules and accompanying
  documentation (`Papers/arxiv-2012.15726.lean`, `Papers/arxiv-2012.15726/*.lean`,
  `Papers/arxiv-2012.15726/README.md`). No endorsement of
  this adaptation by the original authors or licensors is implied.
