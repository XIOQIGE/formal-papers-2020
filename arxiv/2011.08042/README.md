# Mixing ADAM and SGD: a Combined Optimization Method (`arXiv:2011.08042v1`)

Lean 4 formalization of the mathematical definitions, optimization algorithms, convergence
theorems, geometric analysis, analytical toy surfaces, and formalization notes counterexamples from Nicola
Landro, Ignazio Gallo, and Riccardo La Grassa, *Mixing ADAM and SGD: a Combined Optimization
Method* (`arXiv:2011.08042v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source of Nicola Landro, Ignazio Gallo, and Riccardo
La Grassa, *Mixing ADAM and SGD: a Combined Optimization Method* (`arXiv:2011.08042v1`).
Machine-checked Lean 4 witnesses for every item below are proved in
`ErrataCounterexamples.lean`, alongside the corresponding repaired and generalized theorems in
`Algorithms.lean`, `Convergence.lean`, and `GeometryAndToyExamples.lean`.

### 1. ADAM Denominator Placement and Constant Bias Factors in Algorithm 2 (lines 280–285)

- **Source statement**: In Algorithm 2 (lines 280 and 285), the pseudocode writes
  $$\mathrm{denom} = \frac{\sqrt{\widehat{v}_k}}{\sqrt{1 - \beta_2} + \epsilon}, \qquad d_k = \frac{m_k}{\mathrm{denom}} = \frac{(\sqrt{1 - \beta_2} + \epsilon) \cdot m_k}{\sqrt{\widehat{v}_k}},$$
  whereas all four display equations in the paper — Eq. (13) (line 320), Eq. (15) (line 345),
  Eq. (16) (line 385), and Eq. (20) (line 442) — write
  $$d_k = \frac{\sqrt{1 - \beta_2} \cdot m_k}{\sqrt{\widehat{v}_k} + \epsilon}.$$
  (Note also that throughout `arXiv:2011.08042v1`, the factors $1 - \beta_1$ and $\sqrt{1 - \beta_2}$
  are step-independent constants rather than Kingma–Ba's $1 - \beta_1^t$ and $\sqrt{1 - \beta_2^t}$;
  `paperAdamStep_init_weights_eq_adamStep` proves agreement at step $1$ with
  `PaperLib.Optimization.FirstOrder.Adam` under rescaled $\epsilon / \sqrt{1 - \beta_2}$.)
- **Note**: Placing $\epsilon$ inside the denominator of $\mathrm{denom}$ leaves
  $\sqrt{\widehat{v}_k}$ alone in the denominator of $d_k$, causing division by zero whenever
  $\widehat{v}_k = 0$ and scaling the numerator by $\sqrt{1 - \beta_2} + \epsilon$ rather than
  $\sqrt{1 - \beta_2}$.
- **Formalization resolution & witness**: `paperAdamDirection` in `Algorithms.lean` follows the
  consistent display-equation formula (Eqs. (13), (15), (16), (20)), ensuring a strictly positive
  denominator whenever $\epsilon > 0$ (`paperAdamDenom_pos`). The discrepancy between the two
  formulas is witnessed by `alg2_pseudocode_zero_at_zero_second_moment` and
  `alg2_pseudocode_ne_display_eq` in `ErrataCounterexamples.lean`.

### 2. Parameter Symbol, Zero-Momentum Branch, and Nesterov Buffer in Algorithm 1 (lines 153–165)

- **Source statement**: Algorithm 1 declares momentum parameter $\mu$ in
  $\Delta_{\mathrm{SGD}}(w_k, \nabla, \gamma, \mu, d, \text{nesterov})$ (line 153) and uses $\mu$ in
  lines 159 and 162, while writing `if m \neq 0` in line 155 and $m$ in Eqs. (7)–(9). When $\mu = 0$,
  the `if` block in lines 155–164 is skipped before `return v_k` (returning $v_0 = 0$ at $k = 0$
  instead of $\widehat{\nabla}$), and when `nesterov = True`, line 162 reuses the variable name $v_k$
  for the returned lookahead vector rather than distinguishing $v_{d_k}$ and $v_{n_k}$ as in
  Eqs. (7)–(9).
- **Formalization resolution & witness**: `sgdDirection` and `sgdStep` in `Algorithms.lean` identify
  $m$ with $\mu$, store the dampened momentum buffer $v_{d_k}$ (`sgdVelocityNext`) while returning
  $v_{n_k}$ (`sgdDirection_nesterov`), and return the weight-decayed gradient
  $\widehat{\nabla} = \nabla + \gamma w_k$ when $\mu = 0$ in agreement with Eqs. (3)–(4)
  (`sgdDirection_momentum_zero`). The literal $\mu = 0$ pseudocode discrepancy is witnessed by
  `alg1_pseudocode_momentum_zero_ne_weightDecayGrad` in `ErrataCounterexamples.lean`.

### 3. Coupled Series Hypotheses and Step-Size Schedules in Theorem 4.1 (lines 482–516)

- **Source statement**: Theorem 4.1 (lines 482–485) states in prose that
  *"If ADAM and SGD are two optimizers whose convergence is guaranteed then the Cauchy necessary
  convergence condition is true also for MAS"*, and its proof (lines 490–516) translates this
  hypothesis into convergence of $\sum_{k=0}^p \eta \cdot v_{n_k}$ and
  $\sum_{k=0}^p \eta_a \cdot d_k$ along the direction sequences $(v_{n_k})$ and $(d_k)$ appearing in
  MAS, deducing $\lim_{p \to \infty} v_{n_p} = \lim_{p \to \infty} d_p = 0$ (Eq. (22), lines 499–505)
  from $\lim_{p \to \infty} \eta v_{n_p} = \lim_{p \to \infty} \eta_a d_p = 0$ and
  $\sum_{k=0}^\infty \eta = \sum_{k=0}^\infty \eta_a = \infty$.
- **Discrepancies**:
  1. **Standalone vs. coupled trajectories**: If SGD (`sgdRollout`) and ADAM (`paperAdamRollout`)
     are run as separate standalone optimizers on $\mathcal{L}(w) = \frac{1}{2} w^2$ from $w_0 = 1$,
     both can converge to the global minimizer $0$ under an admissible configuration while coupled
     MAS (`masRollout`) overshoots via the bilinear step-size amplification and violates the Cauchy
     necessary condition (`standalone_sgd_and_adam_converge_mas_diverges`). Thus the series
     hypotheses must hold along the coupled trajectory, as written in the paper's proof.
  2. **Time-varying step-size schedules**: For constant $\eta \neq 0$ and $\eta_a \neq 0$,
     $\eta v_{n_p} \to 0$ immediately implies $v_{n_p} \to 0$. For a diminishing schedule
     $\eta_k = 1 / (k + 1)$ with $\sum \eta_k = \infty$, $\sum \eta_k v_k$ converges for
     $v_k = (-1)^k$ while $v_k \not\to 0$ (`alternating_harmonic_partial_sums_converge` and
     `not_tendsto_neg_one_pow_zero`), and for uncoupled schedules $\eta_k, \eta_{a,k}$ the MAS step
     terms need not vanish (`uncoupled_schedule_mas_cauchy_counterexample`).
- **Formalization resolution**: `mas_cauchy_necessary_condition`,
  `mas_cauchy_necessary_condition_vec`, and `masRollout_cauchy_necessary_condition` prove Theorem 4.1
  along the coupled sequence for nonzero constant step sizes (including Eq. (22)), while
  `mas_cauchy_necessary_condition_schedule` proves Theorem 4.1's conclusion for arbitrary
  proportional schedules $\eta_k$ and $\eta_{a,k} = \eta_k / (1 - \beta_1)$ ($\beta_1 \neq 1$)
  without requiring $v_{n_p} \to 0$.

### 4. Step-Size Coupling in Theorem 4.2 and Toy Surface Exponents (lines 521, 613, 624)

- **Theorem 4.2 (`lines 519–547`)**: When $\eta$ and $\eta_a$ are treated as independent scalars,
  $\eta \neq 0$ and $\eta_a \neq 0$ are necessary so that $\sum_{k=0}^p \eta v_{n_k} \to \eta m_1$
  uniquely determines $m_1$ (`theorem42_boundary_eta_zero_nonuniqueness`, `mas_convergence_tendsto`).
  When $\eta_a = \eta / (1 - \beta_1)$ with $\beta_1 \neq 1$ (Eq. (17)), Theorem 4.2
  holds unconditionally for all $\eta \in \mathbb{R}$ (`mas_convergence_coupled_lr`) and for
  arbitrary proportional schedules (`mas_convergence_schedule`).
- **Toy surfaces (Eq. (28), line 613; Eq. (29), line 624)**: Line 613 typesets
  $\mathcal{L}(w_1, w_2) = \sum_{i=0}^1 (p_i - y_i^2)$ rather than $\sum_{i=0}^1 (p_i - y_i)^2$, and
  line 624 writes the Rosenbrock surface as $z = (a - y)^2 + b(y - x^2)^2$ rather than
  $(a - x)^2 + b(y - x^2)^2$ (giving two minimizers $(\pm 1, 1)$ at $a = 1, b = 100$;
  `rosenbrockObj_two_minimizers`). Both formulas are formalized verbatim in
  `GeometryAndToyExamples.lean`.

## Source & Attribution

- **Title**: *Mixing ADAM and SGD: a Combined Optimization Method*
- **Author(s)**: Nicola Landro, Ignazio Gallo, Riccardo La Grassa
- **Copyright**: Copyright © 2020 Nicola Landro, Ignazio Gallo, Riccardo La Grassa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.08042 (`arXiv:2011.08042v1`); arXiv cs.LG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable mathematical results in `arXiv:2011.08042v1` (Sections 3–4) are formalized and
machine-checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Algorithms and algebraic identities (`Algorithms.lean`)**:
  - L2 weight-decayed gradient `weightDecayGrad` (Eq. (3)).
  - Stochastic Gradient Descent with momentum, dampening, and Nesterov acceleration
    (`SgdHyperparameters`, `SgdIterate`, `sgdDirection`, `sgdStep`, `sgdRollout`; Algorithm 1,
    Eqs. (2)–(10)), together with explicit specializations for plain SGD, weight-decayed SGD,
    classical momentum, dampened momentum, and Nesterov momentum.
  - Adaptive Moment Estimation with optional AMSGrad second-moment maximum
    (`PaperAdamHyperparameters`, `PaperAdamIterate`, `paperAdamDirection`, `paperAdamStep`,
    `paperAdamRollout`; Algorithm 2, Eqs. (11)–(18)), moment nonnegativity and denominator
    positivity invariants (`paperAdamDenom_pos`), non-AMSGrad and AMSGrad update laws, and a bridge
    theorem (`paperAdamStep_init_weights_eq_adamStep`) relating its first step to
    `PaperLib.Optimization.FirstOrder.Adam`.
  - Mixing ADAM and SGD (`MasHyperparameters`, `MasIterate`, `masStep`, `masRollout`; Algorithm 3,
    Eqs. (19)–(20)), equivalence with the expanded formula Eq. (20) (`masStep_weights_eq_extensive`),
    single-step and multi-step rollout specializations for pure SGD (`λ_s = 1, λ_a = 0`) and pure
    ADAM (`λ_s = 0, λ_a = 1`), and the exact bilinear step-increment decomposition
    (`masStepIncrement_bilinear`).
- **Convergence theorems (`Convergence.lean`)**:
  - **Theorem 4.1 (MAS Cauchy necessary convergence condition)**: proved both via unscaled
    direction vanishing (`direction_tendsto_zero_of_scaled`, `mas_cauchy_necessary_condition`,
    Eq. (22)) for nonzero constant step sizes and in a schedule-independent form
    (`mas_cauchy_necessary_condition_schedule`) for arbitrary time-varying learning rates `η_k` with
    `η_{a,k} = η_k / (1 - β₁)` (`β₁ ≠ 1`), plus a general normed vector-space version
    (`mas_cauchy_necessary_condition_vec`) and `masRollout` trajectory specialization
    (`masRollout_cauchy_necessary_condition`).
  - **Theorem 4.2 (MAS convergence)**: proved in finite partial-sum form (`masPartialSum_eq`),
    scalar partial-sum limit form (`mas_convergence_tendsto`), coupled-learning-rate form without
    `η ≠ 0` (`mas_convergence_coupled_lr`), time-varying schedule form (`mas_convergence_schedule`),
    infinite-series `HasSum` form (`mas_convergence_hasSum`), normed vector-space form
    (`mas_convergence_vec_tendsto`), `masRollout` parameter-trajectory convergence
    (`masRollout_weights_tendsto`), and a concrete joint hypothesis non-vacuity witness
    (`exists_masRollout_convergence_witness`).
- **Geometric analysis and analytical toy surfaces (`GeometryAndToyExamples.lean`)**:
  - Exact inner-product characterizations and sufficient conditions for directional amplification
    (`norm_add_gt_max_iff`, `norm_add_gt_max_of_inner_pos`,
    `norm_smul_add_smul_gt_max_of_inner_pos`, Fig. 2(a)) and directional damping
    (`norm_add_lt_max_iff`, `norm_add_lt_max_of_inner_lt`, Fig. 2(b)), plus strict convex
    learning-rate interpolation (`eta_lt_masLearningRate_lt_etaAdam`, Section 4.4).
  - Exact definitions, Fréchet derivatives, global minimizers, and concrete `masRollout`
    evaluations for the three analytical toy surfaces in Section 4.5 (`toyBilinearObj`,
    `rosenbrockObj`, and `nonsmoothL1Obj`).
- **Formalization notes counterexamples (`ErrataCounterexamples.lean`)**:
  - Machine-checked witnesses documenting typographical and boundary discrepancies in the source
    preprint (see `## Formalization Notes`).

Empirical deep-learning training benchmarks on CIFAR-10, CIFAR-100, CoLA, and AG's News
(Sections 5–6) are experimental evaluations rather than mathematical theorems and are not part of
this formalization.

## TeX-to-Lean Mapping

| TeX Item (`main.tex`) | Lean Module | Lean Declarations |
|---|---|---|
| Eq. (2), Eq. (4) | `Algorithms.lean` | `sgdStep_weights_plain_sgd`, `sgdStep_weights_momentum_zero` |
| Eq. (3) | `Algorithms.lean` | `weightDecayGrad`, `weightDecayGrad_zero_decay` |
| Alg. 1, Eqs. (5)–(10) | `Algorithms.lean` | `SgdHyperparameters`, `SgdIterate`, `sgdVelocityNext`, `sgdDirection`, `sgdDirection_classical_momentum`, `sgdDirection_dampened_momentum`, `sgdDirection_nesterov`, `sgdStep`, `sgdRollout` |
| Alg. 2, Eqs. (11)–(18) | `Algorithms.lean` | `PaperAdamHyperparameters`, `PaperAdamIterate`, `paperAdamLearningRate`, `paperAdamFirstMomentNext`, `paperAdamSecondMomentNext`, `paperAdamMaxSecondMomentNext`, `paperAdamDenom_pos`, `paperAdamDirection`, `paperAdamStep`, `paperAdamStep_weights_non_amsgrad`, `paperAdamStep_weights_amsgrad`, `paperAdamStep_init_weights_eq_adamStep`, `paperAdamRollout` |
| Alg. 3, Eqs. (19)–(20) | `Algorithms.lean` | `MasHyperparameters`, `MasIterate`, `masLearningRate`, `masMergedDirection`, `masStepIncrement`, `masStep`, `masStep_weights_eq_extensive`, `masStepIncrement_bilinear`, `masRollout`, `masRollout_weights_sub_init`, `masRollout_toSgd_of_sgd_only`, `masRollout_toAdam_of_adam_only` |
| Theorem 4.1, Eqs. (21)–(23) | `Convergence.lean` | `cauchy_term_tendsto_zero`, `direction_tendsto_zero_of_scaled`, `mas_cauchy_necessary_condition`, `mas_cauchy_necessary_condition_schedule`, `mas_cauchy_necessary_condition_vec`, `masRollout_cauchy_necessary_condition` |
| Theorem 4.2 (MAS convergence), Eqs. (24)–(25) | `Convergence.lean` | `masPartialSum_eq`, `masPartialSum_vec_eq`, `mas_convergence_tendsto`, `mas_convergence_coupled_lr`, `mas_convergence_schedule`, `mas_convergence_hasSum`, `mas_convergence_vec_tendsto`, `masRollout_weights_tendsto`, `exists_masRollout_convergence_witness` |
| Fig. 2, Section 4.4 geometric analysis | `GeometryAndToyExamples.lean` | `norm_add_gt_max_iff`, `norm_add_gt_max_of_inner_pos`, `norm_smul_add_smul_gt_max_of_inner_pos`, `norm_add_lt_max_iff`, `norm_add_lt_max_of_inner_lt`, `eta_lt_masLearningRate_lt_etaAdam` |
| Eqs. (26)–(28), Toy Example 1 | `GeometryAndToyExamples.lean` | `toyBilinearObj`, `toyBilinearObj_eq`, `hasFDerivAt_toyBilinearObj`, `toyBilinearMasParams_isAdmissible`, `toyBilinear_masRollout_step1` |
| Eq. (29), Toy Example 2 (Rosenbrock) | `GeometryAndToyExamples.lean` | `rosenbrockObj`, `rosenbrockObj_nonneg`, `rosenbrockObj_eq_zero_iff`, `hasFDerivAt_rosenbrockObj`, `rosenbrockGrad_paper_init` |
| Section 4.5, Toy Example 3 (`\|x\|/10 + \|y\|`) | `GeometryAndToyExamples.lean` | `nonsmoothL1Obj`, `nonsmoothL1Obj_nonneg`, `nonsmoothL1Obj_eq_zero_iff`, `nonsmoothL1Obj_eq_first_quadrant`, `hasFDerivAt_nonsmoothL1Obj_first_quadrant` |
| Formalization notes & boundary witnesses (`## Formalization Notes`) | `ErrataCounterexamples.lean` | `alg2_pseudocode_zero_at_zero_second_moment`, `alg2_pseudocode_ne_display_eq`, `alg1_pseudocode_momentum_zero_ne_weightDecayGrad`, `alternating_harmonic_partial_sums_converge`, `not_tendsto_neg_one_pow_zero`, `uncoupled_schedule_mas_cauchy_counterexample`, `standalone_sgd_and_adam_converge_mas_diverges`, `theorem42_boundary_eta_zero_nonuniqueness`, `rosenbrockObj_two_minimizers` |

## Module Structure

All modules below live under `namespace Papers.arxiv_2011_08042` (`Papers.arxiv_2011_08042.*`):

- `Algorithms.lean`: SGD, ADAM/AMSGrad, and MAS definitions and algebraic identities.
- `Convergence.lean`: Theorem 4.1 (MAS Cauchy necessary convergence condition) and Theorem 4.2.
- `GeometryAndToyExamples.lean`: inner-product geometric properties and Section 4.5 toy functions.
- `ErrataCounterexamples.lean`: formal counterexamples for `## Formalization Notes`.
