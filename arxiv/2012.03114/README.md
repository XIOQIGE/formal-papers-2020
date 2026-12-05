# Optimal Polymer Slugs Injection Profiles (`arXiv:2012.03114v3`)

Formalization in Lean 4 of the one-dimensional graded viscosity banks (GVB) polymer flooding optimization theory from:

> F. Bakharev, A. Enin, K. Kalinin, Yu. Petrova, N. Rastegaev, and S. Tikhomirov,
> *Optimal polymer slugs injection profiles*,
> *Journal of Computational and Applied Mathematics* **425** (2023), 115042,
> `doi:10.1016/j.cam.2022.115042`, `arXiv:2012.03114v3`.

## Formalization Notes

The notes below record two statement discrepancies identified while formalizing the compiled LaTeX source (`main.tex`, `arXiv:2012.03114v3`, submitted `2020-12-05`, updated `2022-12-21`) for:

> F. Bakharev, A. Enin, K. Kalinin, Yu. Petrova, N. Rastegaev, and S. Tikhomirov,
> *Optimal polymer slugs injection profiles*,
> *J. Comput. Appl. Math.* **425** (2023), 115042.

All counterexamples and repairs below are formalized under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2012_03114/Errata.lean) and [`GenKoval.lean`](Papers/arxiv_2012_03114/GenKoval.lean).

### 1. Inequality Reversal in Condition `(D)`

- **Source location**: `main.tex`, Section 2, line 307 (condition `(D)`), compared against `main.tex`, Section 3, line 438.
- **Note**: Condition `(A)` (`main.tex`, line 304) defines $M = m(c_{\min}) / m(c_{\max}) > 1$ and requires $f \in C^1([1, M])$, while the paper's standing assumptions (`main.tex`, line 197) take the viscosity $\mu$ to be positive and strictly increasing, so the Darcy mobility $m = k / \mu$ is strictly decreasing. Condition `(D)` (`main.tex`, line 307) states:
  > $f(m(c') / m(c))$ is a convex function of $c$ for any $c' \in [c_{\min}, c_{\max}]$, $c < c'$.

  However, whenever $c < c'$, strict antitone monotonicity of $m$ gives $m(c') / m(c) < 1$, which lies outside $[1, M]$. Furthermore, on the benchmark exponential viscosity $\mu(c) = \exp(c \ln 10)$ (`main.tex`, line 649) with the standard Koval velocity function $f_K(x) = (0.22\, x^{1/4} + 0.78)^{-4}$ on $[0, 1]$, the function $c \mapsto f_K(m(1) / m(c))$ fails to be convex on $[0, 1]$. By contrast, the proof of the refinement gain step (`main.tex`, line 438) applies convexity at $c' = c_{k+1} < \tilde{c} < c_k$, i.e., for $c \in [c', c_{\max}]$, where $c \ge c'$ and $m(c') / m(c) \in [1, M]$.
- **Lean verification**:
  - `Papers.arxiv_2012_03114.erratum_conditionD_ratio_lt_one` (`Errata.lean`): proves that for any positive strictly antitone $m$ on $[c_{\min}, c_{\max}]$ and $c < c'$, $m(c') / m(c) < 1$ and $m(c') / m(c) \notin [1, m(c_{\min}) / m(c_{\max})]$.
  - `Papers.arxiv_2012_03114.erratum_conditionD_koval_exp_not_convex` (`Errata.lean`): proves that $\mu(c) = \exp(c \ln 10)$ is positive, strictly increasing, and $C^1$ on $[0, 1]$, yet $c \mapsto f_K(m(1) / m(c))$ fails midpoint convexity on $[0, 1]$.
- **Formalized statement**: `Papers.arxiv_2012_03114.IsGenKovalPair.hconv_right` (`GenKoval.lean`) requires convexity of $c \mapsto f(m(c') / m(c))$ on $[c', c_{\max}]$ for every $c' \in [c_{\min}, c_{\max}]$. `Papers.arxiv_2012_03114.erratum_conditionD_koval_exp_isGenKovalPair` (`Errata.lean`) verifies that $(f_K, m)$ with $\mu(c) = \exp(c \ln 10)$ satisfies `IsGenKovalPair 0 1 f_K m`, restoring all convergence theorems.

### 2. Missing Strictness Hypothesis in the Generalized Koval Conditions

- **Source location**: `main.tex`, Section 2, lines 303–308 (conditions `(A)–(D)`) and lines 321–331 (Theorem 1); `main.tex`, Section 3, lines 347–356 (Lemma 1), line 438, and lines 487–491 (Lemma 2).
- **Note**: In `main.tex` (lines 304–307), condition `(C)` allows weak submultiplicativity $f(ab) \le f(a)f(b)$, and both the stated condition `(D)` and the corrected convexity condition on $[c', c_{\max}]$ allow weak convexity. In `main.tex` (line 438), the strict inequality $\widetilde{\Delta}_k > 0$ requires at least one strict step in the chain of inequalities (lines 436–442): either strict convexity at $c' = c_{k+1} < \tilde{c} < c_k$ or strict submultiplicativity on $(1, M]$. Without strictness, equality can persist throughout, preventing strict volume reduction, mesh decay, and convergence to $\mathcal{T}^\infty$.
- **Counterexample on genuine carriers (`Errata.lean`)**: On $[c_{\min}, c_{\max}] = [0, 1]$ with permeability $k = 1$, consider the reciprocal-affine viscosity `affineInvViscosity c = (2 - c)⁻¹` (`m c = 2 - c`) and velocity law `f x = x⁻¹`.
  - `Papers.arxiv_2012_03114.erratum_affine_standing`: verifies every standing assumption on $\mu$ ($\mu > 0$, strictly increasing, and $C^1$ on $[0, 1]$) and on $m$.
  - `Papers.arxiv_2012_03114.erratum_affine_satisfies_ABCD`: verifies conditions `(A)–(C)`, convexity of $c \mapsto f(m(c')/m(c))$ on both $[0, c']$ and $[c', 1]$ for all $c' \in [0, 1]$, and $-2 f'(1) = 2$.
  - `Papers.arxiv_2012_03114.erratum_affine_boundaryVolume_eq_half`: proves that for every $n \ge 1$ and every $n$-partition $p$, the boundary-equality configuration is admissible with constant polymer volume $1 / 2$, and every no-breakthrough $n$-configuration has polymer volume $\ge 1 / 2$.
  - `Papers.arxiv_2012_03114.erratumAffineConfig` / `Papers.arxiv_2012_03114.erratum_affine_all_optimal`: constructs an optimal $n$-configuration for every $n \ge 1$ with fixed first break $c_1 = 1 / 2$ (for $n \ge 2$).
  - `Papers.arxiv_2012_03114.erratum_affine_refutes_lm2`: proves that no no-breakthrough $(n + 1)$-configuration improves the volume of `erratumAffineConfig n hn`.
  - `Papers.arxiv_2012_03114.erratum_affine_refutes_lm3`: proves that the partition meshes of `erratumAffineConfig (n + 1)` remain bounded below by $1 / 2$ and do not tend to `0`.
  - `Papers.arxiv_2012_03114.erratum_affine_refutes_main_theorem`: proves that `(erratumAffineConfig (n + 1) _).injectionProfile (3 / 4) = 1 / 3` for every $n \ge 1$, whereas $\mathcal{T}^\infty(3 / 4) = 1 - (\mu(3 / 4) / \mu(1))^2 = 9 / 25 \ne 1 / 3$, so the sequence does not converge to the predicted limiting profile.
- **Formalized statement**: `Papers.arxiv_2012_03114.IsGenKovalPair.hstrict` (`GenKoval.lean`) requires either strict submultiplicativity $f(ab) < f(a)f(b)$ for $a, b \in (1, M]$ with $ab \le M$ (verified for the Koval model) or strict convexity of $c \mapsto f(m(c')/m(c))$ on $[c', c_{\max}]$ for every $c' \in [c_{\min}, c_{\max})$ (verified for the Todd–Longstaff and naive Koval models under strict convexity of $m^\omega$). `Papers.arxiv_2012_03114.erratum_affine_not_isGenKovalPair` confirms sharpness of `hstrict`, and `GenKoval.lean` proves all existence, gain, mesh-decay, and limiting-profile theorems under `IsGenKovalPair`.

## Source & Attribution

- **Title**: *Optimal polymer slugs injection profiles*
- **Author(s)**: F. Bakharev, A. Enin, K. Kalinin, Yu. Petrova, N. Rastegaev, S. Tikhomirov
- **Copyright**: Copyright © 2020 F. Bakharev, A. Enin, K. Kalinin, Yu. Petrova, N. Rastegaev, S. Tikhomirov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03114 (`arXiv:2012.03114v3`, submitted `2020-12-05`, updated `2022-12-21`); DOI: https://doi.org/10.1016/j.cam.2022.115042; J. Comput. Appl. Math. 425:115042, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiomatic basis**: All modules are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **0 `sorry`s** and zero custom or external axioms. Only the compiled TeX content in `main.tex` (`arXiv:2012.03114v3`, submitted `2020-12-05`, updated `2022-12-21`) before `\end{document}` (Sections 1–5) is in scope; commented-out blocks in `main.tex` are excluded.
- **Formalized mathematics**:
  - The full one-dimensional GVB optimization framework (Sections 2–3): concentration partitions, $n$-configurations, boundary injection profiles $\mathcal{C}(t)$, inverse injection profiles $\mathcal{T}(c)$, injected polymer volume identities $V(\mathbf{c}, \mathbf{t})$, no-breakthrough inequalities, boundary-equality reduction, and limiting injection profiles $\mathcal{T}^\infty(c)$.
  - Existence of optimal $n$-configurations for all $n \ge 1$, uniform refinement step gain, and partition mesh convergence $\delta(\mathbf{c}^n) \to 0$ for both the transverse flow equilibrium (TFE) model and the generalized Koval model.
  - Pointwise convergence on all of $[c_{\min}, c_{\max}]$ (including the right endpoint $c_{\max}$) to $\mathcal{T}^\infty(c) = 1 - (\mu(c) / \mu(c_{\max}))^\beta$ with $\beta = 1$ (TFE) and $\beta = -2 f'(1)$ (generalized Koval), together with convergence of optimal polymer volumes $V_n \to V^\infty$ and relative polymer mass gains $\eta_n \to \eta_\infty$.
  - Empirical velocity-law specializations for Koval ($\beta = 2\alpha$, recovering Claridge's value $\beta = 0.44$ at $\alpha = 0.22$), Todd–Longstaff ($\beta = 2\omega$), and naive Koval ($\beta = 2$), intended-domain witnesses on the Section 4 linear and exponential viscosity benchmarks ($\mu(c) = 1 + 9c$ and $\mu(c) = \exp(c \ln 10)$), and the nonconvex Todd–Longstaff counterexample $\mu(c) = (1 + c^3)^{3/2}$ ($\omega = 2/3$) proving nonexistence of an optimal $2$-configuration.
  - Explicit counterexamples and amended hypotheses for two statement discrepancies in the compiled source (documented in `## Formalization Notes`).
- **Outside scope**:
  - The derivation of the constant mixing-zone edge velocities $v_j^f, v_j^b$ from the two-dimensional Peaceman miscible flow PDE system (`main.tex`, lines 190–197) is treated as the modeling premise of the 1D optimization problem rather than solved as a 2D PDE.
  - The conjugate-gradient numerical experiments, plots (Figures 4–5), and approximate numerical tables (Tables 1–2) of Section 4 (`main.tex`, lines 616–685) are not numerically reproduced by an iterative finite-dimensional optimizer; instead, the exact analytic formulas for $V_n$, $\eta_n$, $V^\infty$, and $\eta_\infty$, their limit theorems, and the Section 4 viscosity instantiations are formalized.

## Module and Source Map

All declarations live in the `Papers.arxiv_2012_03114` namespace and are re-exported by the umbrella module [`Papers.arxiv_2012_03114`](Papers/arxiv_2012_03114/).

| Lean module | Source correspondence (`main.tex`) | Key declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2012_03114/Basic.lean) | Section 2 (`lines 190–268, 321–331`) | `mobility`, `SlugPartition`, `SlugConfig`, `injectionProfile`, `polymerVolume`, `NoBreakthrough`, `IsOptimalConfig`, `equalityCumulTime`, `boundaryVolume`, `isBoundaryEquality_of_isOptimalConfig`, `limitingProfile` |
| [`Compactness.lean`](Papers/arxiv_2012_03114/Compactness.lean) | Section 2 (`lines 246–258`), Section 3 (`lines 347–365, 408–417, 487–526`), Section 4 (`lines 620–628`) | `orderedPairSet`, `antitonePartitionSet`, `tupleBoundaryVolume`, `exists_isOptimalConfig_of_step_gain`, `gapMinGain`, `partitionMesh_tendsto_zero_of_gain`, `polymerGain`, `limitingPolymerVolume`, `limitingPolymerGain`, `tendsto_polymerVolume_of_tendsto` |
| [`TFE.lean`](Papers/arxiv_2012_03114/TFE.lean) | Section 2 (`lines 278–292, 321–331`), Section 3 (`lines 357–417, 487–543`), Section 4 (`lines 620–628`) | `meanMobility`, `tfeFrontVel`, `tfeBackVel`, `tfe_equalityCumulTime_succ`, `tfeStepGain`, `tfe_exists_isOptimalConfig`, `tfe_exists_gain_succ`, `tfe_partitionMesh_tendsto_zero`, `tfe_tendsto_limitingProfile`, `tfe_tendsto_polymerVolume`, `tfe_tendsto_polymerGain` |
| [`GenKoval.lean`](Papers/arxiv_2012_03114/GenKoval.lean) | Section 2 (`lines 294–308, 321–331`), Section 3 (`lines 418–462, 487–526, 544–609`), Section 4 (`lines 620–628`) | `genKovalFrontVel`, `genKovalBackVel`, `IsGenKovalPair`, `genKovalTailProd`, `genKoval_equalityCumulTime_succ`, `genKovalPairGain`, `genKoval_exists_isOptimalConfig`, `genKoval_exists_gain_succ`, `genKoval_partitionMesh_tendsto_zero`, `genKovalResidue_uniform_littleO`, `genKoval_tendsto_limitingProfile`, `genKoval_tendsto_polymerGain` |
| [`Models.lean`](Papers/arxiv_2012_03114/Models.lean) | Section 2 (`lines 309–331`), Section 3 (`lines 466–485`), Section 4 (`lines 640, 649`) | `kovalFn`, `koval_isGenKovalPair`, `koval_claridge_exponent_eq`, `koval_tendsto_limitingProfile`, `toddLongstaffFn`, `toddLongstaff_isGenKovalPair`, `toddLongstaff_tendsto_limitingProfile`, `naiveKovalFn`, `naiveKoval_tendsto_limitingProfile`, `nonconvexTLViscosity`, `nonconvexTL_not_exists_isOptimalConfig`, `koval_toddLongstaff_linearViscosity_witness` |
| [`Errata.lean`](Papers/arxiv_2012_03114/Errata.lean) | Section 2 (`lines 301–331`), Section 3 (`lines 418–609`) | `erratum_conditionD_ratio_lt_one`, `erratum_conditionD_koval_exp_not_convex`, `erratum_conditionD_koval_exp_isGenKovalPair`, `affineInvViscosity`, `erratum_affine_satisfies_ABCD`, `erratum_affine_all_optimal`, `erratum_affine_refutes_lm2`, `erratum_affine_refutes_lm3`, `erratum_affine_refutes_main_theorem`, `erratum_affine_not_isGenKovalPair` |

## Routine Formalization Notes

Two statement discrepancies in the compiled generalized Koval formulation (`main.tex`, lines 303–308) are analyzed with explicit counterexamples and amended hypotheses in [`Errata.lean`](Papers/arxiv_2012_03114/Errata.lean) and detailed in `## Formalization Notes`:

1. **Convexity interval in condition `(D)`**: the stated condition writes $c < c'$, which evaluates $f$ below $1$ outside $[1, M]$ and fails for the Koval–exponential benchmark $\mu(c) = \exp(c \ln 10)$; the proof uses convexity on $[c', c_{\max}]$ ($c \ge c'$), captured by `IsGenKovalPair.hconv_right`.
2. **Strictness requirement excluding affine equality families**: without strictness in either `(C)` or `(D')`, the reciprocal-affine viscosity $\mu(c) = (2 - c)^{-1}$ with $f(x) = x^{-1}$ produces constant optimal polymer volume $1/2$ and a sequence of optimal configurations whose meshes remain $\ge 1/2$ and fail to converge to $\mathcal{T}^\infty$. Adding `IsGenKovalPair.hstrict` excludes this family.

Routine notational conventions handled silently inside the formalization include:
- `injectionProfile` assigns $T_{j+1}$ on the half-open interval $[c_{j+1}, c_j)$ and $T_1$ at $c_{\max}$ so partition breakpoints are not double-counted (`main.tex`, line 223).
- `polymerVolume_eq_integral_add` keeps the general additive term $c_{\min}$, matching $\int_0^{c_{\max}} \mathcal{T}(c)\,dc$ when $c_{\min} = 0$ (`polymerVolume_eq_integral_of_zero`, `main.tex`, line 230).
- `meanMobility` integrates $s \mapsto m((1 - s)a + sb)$ on $[0, 1]$, extending $(b - a)^{-1} \int_a^b m(c)\,dc$ continuously to the diagonal $a = b$ (`main.tex`, line 286).
- In `genKoval_exists_tailProd_lower_bound`, the Lipschitz bound on $g_k(\mathbf{c})$ retains the interval-length factor $(c_{\max} - c_{\min})$ in $\exp(-2K(c_{\max} - c_{\min}))$ (`main.tex`, line 454).
- In the nonconvex Todd–Longstaff counterexample (`main.tex`, line 473), the partition order $c_{\max} = c_0 > c_1 = 0$ puts intermediate concentrations in $(0, 1)$, and `nonconvexTL_not_exists_isOptimalConfig` sharpens the remark by proving no optimal $2$-configuration exists (every feasible $2$-configuration has volume strictly exceeding $1/2$ while infimizing toward $1/2$).

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2012_03114
```
