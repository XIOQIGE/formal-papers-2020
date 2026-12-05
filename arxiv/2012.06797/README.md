# A General Approach to Nonautonomous Shadowing for Nonlinear Dynamics

- **Authors**: Lucas Backes, Davor Dragičević
- **Source**: `arXiv:2012.06797v1` (submitted 2020-12-12; published in *Bulletin des Sciences Mathématiques*, DOI `10.1016/j.bulsci.2021.102996`)
- **Namespace / Module Root**: `Papers.arxiv_2012_06797` ([`Papers/arxiv_2012_06797.lean`](Papers/arxiv_2012_06797/))
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s

## Scope

This formalization covers all formalizable mathematical content in Sections 2–6 of `main.tex` (Section 1 is introductory prose):

- **Continuous-time quasi-shadowing and shadowing (Sections 2–3)**: Half-line ODE propagators, strictly increasing differentiable growth rates `μ`, three-way `(μ, ν)`-trichotomies on Banach spaces, adapted Lyapunov norms, the norm comparison lemma (Lemma 2.1), the continuous-time quasi-shadowing theorem (Theorem 3.1: `continuous_quasiShadowing`), and the `P₃ = 0` nonlinear and linear shadowing corollaries (Corollary 3.3: `continuous_shadowing`; Corollary 3.4: `continuous_linear_shadowing`). Theorem 3.1 is proved directly under the paper's exact regularity (`DifferentiableOn ℝ y (Ici 0)` without `C¹`, `IsHalfLineMuRate μ` without requiring `μ'(t) > 0` everywhere, and arbitrary `ν ≥ 1` without measurability).
- **Specializations and concrete systems (Section 4)**: Exponential (Subsection 4.1), partial exponential (Subsection 4.2), tempered exponential (Subsection 4.3), nonuniform polynomial (Subsection 4.4), and general `(μ, ν)` dichotomies (Subsection 4.5), together with concrete instantiations on `EuclideanSpace ℝ (Fin 3)` (Example 4.1), `ℝ` (Example 4.2), and `EuclideanSpace ℝ (Fin 2)` (Example 4.3).
- **Second-order differential equations (Section 5)**: Reduction of `x'' = A(t)x' + B(t)x + f(t, x', x)` to a first-order companion system on `WithLp 1 (X × X)` equipped with the exact `L¹` product norm `‖(x₁, x₂)‖ = ‖x₁‖ + ‖x₂‖`, and the second-order shadowing corollaries (Corollary 5.1: `secondOrder_shadowing_of_small`, `secondOrder_shadowing`, `secondOrder_shadowing_of_sup_pseudo`).
- **Discrete-time quasi-shadowing and shadowing (Section 6)**: Discrete growth rates `μ`, backward evolution operators on `Im P₂(n)` (`discreteTrichotomyBack`), three-way discrete trichotomies (`HasDiscreteTrichotomyWith`), adapted discrete Lyapunov norms, the discrete comparison lemma (Lemma 6.1), and the repaired discrete quasi-shadowing and shadowing theorems (Theorem 6.2 and Remark 6.5: `discrete_quasiShadowing`, `discrete_quasiShadowing_of_bounded_nu_ratio`, `discrete_shadowing`, `discrete_linear_shadowing`).
- **Discrepancies and repairs**: Three statement adjustments relative to the source text (Example 4.2, Example 4.3, and Theorem 6.2) are documented in `## Formalization Notes` and accompanied by compiling counterexamples on `ℝ` and `EuclideanSpace ℝ (Fin 2)`.

## Section-to-Module Mapping

| Source Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (L225–322) | Linear ODE propagators, `μ`-rates, trichotomy, adapted norm, Lemma 2.1 | [`ContinuousPrelims.lean`](Papers/arxiv_2012_06797/ContinuousPrelims.lean) | `IsHalfLineODEEvol`, `IsHalfLineMuRate`, `HasHalfLineTrichotomyWith`, `adaptedTrichotomyNorm`, `norm_le_adaptedTrichotomyNorm_of_mem_range`, `adaptedTrichotomyNorm_fwd_proj_le`, `adaptedTrichotomyNorm_bwd_proj_le` |
| Section 3 (L326–610) | Theorem 3.1, Corollary 3.3, Corollary 3.4 | [`ContinuousShadowing.lean`](Papers/arxiv_2012_06797/ContinuousShadowing.lean) | `continuousShadowingConst`, `continuous_quasiShadowing_with_const`, `continuous_quasiShadowing`, `continuous_shadowing`, `continuous_linear_shadowing` |
| Section 4 (L612–730) | Subsections 4.1–4.5 & Examples 4.1–4.3 | [`Examples.lean`](Papers/arxiv_2012_06797/Examples.lean) | `expDichotomy_shadowing`, `partialExpDichotomy_quasiShadowing`, `example1_quasiShadowing`, `IsTemperedRate`, `temperedExpDichotomy_shadowing`, `example2_shadowing`, `polyDichotomy_shadowing`, `example3_shadowing`, `muNuDichotomy_shadowing` |
| Section 5 (L731–802) | Companion system on `WithLp 1 (X × X)`, Corollary 5.1 | [`HigherOrder.lean`](Papers/arxiv_2012_06797/HigherOrder.lean) | `companionOp`, `secondOrderNonlinLift`, `hasDerivWithinAt_statePair`, `snd_solves_secondOrder_of_companion`, `secondOrder_shadowing_of_small`, `secondOrder_shadowing`, `secondOrder_shadowing_of_sup_pseudo` |
| Section 6 (L804–1179) | Discrete trichotomy, Lemma 6.1, amended Theorem 6.2, Remark 6.5 (`P₃ = 0` corollaries) | [`DiscreteShadowing.lean`](Papers/arxiv_2012_06797/DiscreteShadowing.lean) | `IsDiscreteMuRate`, `IsRangeEquiv`, `discreteTrichotomyBack`, `HasDiscreteTrichotomyWith`, `adaptedDiscreteTrichotomyNorm`, `norm_le_adaptedDiscreteTrichotomyNorm_of_mem_range`, `discrete_quasiShadowing`, `discrete_quasiShadowing_of_bounded_nu_ratio`, `discrete_shadowing`, `discrete_linear_shadowing` |
| Counterexamples (Examples 4.2–4.3, Theorem 6.2) | Counterexamples on `ℝ` and `EuclideanSpace ℝ (Fin 2)` | [`ErrataCounterexamples.lean`](Papers/arxiv_2012_06797/ErrataCounterexamples.lean) | `example2_uncorrected_pointwise_fails`, `example3_b_zero_min_eq_zero`, `example3_b_zero_no_dichotomy_of_gt`, `discrete_thm2_nu_shift_counterexample`, `discrete_thm2_P3_index_counterexample` |

## Formalization Notes

All references below are to the compiled text of `main.tex` (`arXiv:2012.06797v1`, submitted 2020-12-12). Every substantive adjustment is accompanied by compiling Lean counterexamples on canonical Banach spaces satisfying all standing assumptions of the paper, together with the amended theorem under standard Lean axioms.

---

### 1. Example 4.2: Missing `1 / 2` Coefficient in `A(t)`

- **Source location**: Section 4.3, Example 4.2, `main.tex` lines 658 and 662.
- **Note**: Line 658 defines the scalar coefficient
  $$A(t) = -1 + \frac{\cos t}{\sqrt{1 + t}} - \sqrt{1 + t}\sin t, \quad t \ge 0,$$
  and line 662 states that the associated evolution family of $x' = A(t)x$ is
  $$T(t, s) = e^{-(t - s) + \sqrt{1 + t}\cos t - \sqrt{1 + s}\cos s}, \quad t, s \ge 0.$$
  Differentiating $\sqrt{1 + t}\cos t$ gives $\frac{\cos t}{2\sqrt{1 + t}} - \sqrt{1 + t}\sin t$, which carries a factor of $1/2$ in the $\cos t / \sqrt{1 + t}$ term. At $t = s = 0$, $\partial_t T(t, 0)\big|_{t=0} = -1/2 \ne 0 = A(0)$, so $T(t, s)$ on line 662 is not the propagator for $A(t)$ on line 658.
- **Counterexamples**:
  - `Papers.arxiv_2012_06797.example2_uncorrected_not_isHalfLineODEEvol` ([`Examples.lean`](Papers/arxiv_2012_06797/Examples.lean))
  - `Papers.arxiv_2012_06797.example2_uncorrected_pointwise_fails` ([`ErrataCounterexamples.lean`](Papers/arxiv_2012_06797/ErrataCounterexamples.lean))
- **Formalization**: Using the corrected generator $A(t) = -1 + \frac{\cos t}{2\sqrt{1 + t}} - \sqrt{1 + t}\sin t$ in `Papers.arxiv_2012_06797.example2Op`, `example2Evol` is its exact half-line ODE propagator (`isHalfLineODEEvol_example2`), satisfies the tempered dichotomy (`hasHalfLineTrichotomyWith_example2`), and satisfies shadowing (`example2_shadowing`).

### 2. Example 4.3: Parameter Range `a < 0 ≤ b` Permits `b = 0`

- **Source location**: Section 4.4, Example 4.3, `main.tex` lines 699 and 714.
- **Note**: Line 699 assumes $d > 0$ and $a < 0 \le b$, while line 714 asserts that the dichotomy bounds hold with $\lambda = \min\{-a, b\} > 0$. When $b = 0$ (which is permitted by $a < 0 \le b$), $\lambda = \min\{-a, 0\} = 0$, violating the standing requirement $\lambda > 0$ (line 258). Moreover, for $b = 0$ and any $\lambda > d$, the lower-right component of the propagator fails the backward decay bound as $s = 2\pi(k + 1) \to \infty$ at $t = \pi$.
- **Counterexamples**:
  - `Papers.arxiv_2012_06797.example3_not_hasHalfLineTrichotomyWith_of_b_eq_zero` ([`Examples.lean`](Papers/arxiv_2012_06797/Examples.lean))
  - `Papers.arxiv_2012_06797.example3_b_zero_min_eq_zero` and `Papers.arxiv_2012_06797.example3_b_zero_no_dichotomy_of_gt` ([`ErrataCounterexamples.lean`](Papers/arxiv_2012_06797/ErrataCounterexamples.lean))
- **Formalization**: Requiring $a < 0 < b$ alongside $0 < d$ ensures $\lambda = \min\{-a, b\} > 0$ and yields the claimed nonuniform polynomial dichotomy and shadowing result (`hasHalfLineTrichotomyWith_example3`, `example3_shadowing`).

### 3. Section 6, Theorem 6.2: Weight Index Shift and `Im P^3_n` Index

- **Source location**: Section 6, equation (6.6) (line 891), Theorem 6.2 (lines 897–916), and proof lines 934–1156.
- **Adjustments**:
  1. **Weight index (`ν_n^d` vs. `ν_{n+1}^d`)**: Equations (6.6) and (6.8) divide by $\nu_n^d$ whereas the discrete dichotomy bounds (6.1) and (6.2) bound $\mathcal{A}(n, m + 1) P^i_{m+1}$ with weight $\nu_{m+1}^d$. For an arbitrary sequence $\nu_n \ge 1$ (line 815), no uniform shadowing constant $C > 0$ can exist in general under the $\nu_n^d$-weighted hypothesis, even when $X = \mathbb{R}$, every $A_n$ is invertible, $P^2_n = P^3_n = 0$, and $f_n = 0$.
  2. **Central projection index (`Im P^3_n` vs. `Im P^3_{n+1}`) and `n = 0` boundary**: Line 910 asserts $x_{n+1} - A_n x_n - f_n(x_n) \in \mathrm{Im}\,P^3_n$ instead of $\mathrm{Im}\,P^3_{n+1}$. In the proof, line 934 sets $(\mathcal{T}\mathbf{z})_0 = 0$ (omitting the unstable series $-\sum_{m=0}^\infty \mathcal{A}(0, m+1) P^2_{m+1} \cdots$ at $n = 0$), lines 938–939 write $\mathcal{A}(n, m) P^i_m$ instead of $\mathcal{A}(n, m+1) P^i_{m+1}$, and line 1107 drops a factor of $A_n$ when telescoping $\bar{z}_{n+1} - A_n \bar{z}_n$. When $P^3_n$ varies with $n$, the condition $x_{n+1} - A_n x_n - f_n(x_n) \in \mathrm{Im}\,P^3_n$ can fail at $n = 0$ regardless of any norm bound.
- **Counterexamples**:
  - `Papers.arxiv_2012_06797.discrete_thm2_nu_shift_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2012_06797/ErrataCounterexamples.lean)): constructs invertible linear operators $A_n$ on $\mathbb{R}$ ($A_{2k} = (4(k+1))^{-1}$, $A_{2k+1} = k+1$), $\mu_n = 2^n$, $\nu_{2k} = 1$, $\nu_{2k+1} = 2(k+1)$, $P^1_n = \mathrm{id}$, $P^2_n = P^3_n = 0$, $D = \lambda = d = 1$, $f_n = 0$, and shows that for every $C > 0$ there is a $\nu_n$-weighted $1$-pseudo-trajectory not within $C$ of any exact orbit.
  - `Papers.arxiv_2012_06797.discrete_thm2_P3_index_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2012_06797/ErrataCounterexamples.lean)): constructs a discrete trichotomy on `EuclideanSpace ℝ (Fin 2)` with $P^1_n = 0$, $\mu_n = 2^n$, $\nu_n = 1$, $D = \lambda = 1$, $d = 0$, $f_n = 0$, and a $1$-pseudo-trajectory for which no sequence $\mathbf{x}$ satisfies both $P^3_n(x_n - y_n) = 0$ and $x_{n+1} - A_n x_n \in \mathrm{Im}\,P^3_n$ for all $n$.
- **Repairs**:
  - `Papers.arxiv_2012_06797.discrete_quasiShadowing` and `discrete_quasiShadowing_nu` ([`DiscreteShadowing.lean`](Papers/arxiv_2012_06797/DiscreteShadowing.lean)) prove the discrete quasi-shadowing theorem with $\nu_{n+1}^d$ in the Lipschitz and pseudo-trajectory bounds, the corrected Green operator $\sum_{m=0}^{n-1} \mathcal{A}(n, m+1) P^1_{m+1} g_m - \sum_{m=n}^\infty \mathcal{A}(n, m+1) P^2_{m+1} g_m$ for all $n \in \mathbb{N}$, central residual in $\mathrm{Im}\,P^3_{n+1}$, and the sharp residual bound $C\delta(2D+1)$ (hence also bounded by $C\delta(2D+1)\nu_n^d$ and $C\delta(2D+1)\nu_{n+1}^d$).
  - `Papers.arxiv_2012_06797.discrete_quasiShadowing_of_bounded_nu_ratio` ([`DiscreteShadowing.lean`](Papers/arxiv_2012_06797/DiscreteShadowing.lean)) recovers the $\nu_n^d$-weighted hypotheses whenever $\nu_{n+1} \le K\nu_n$ ($1 \le K$), covering constant and polynomial weights such as $\nu_n = 1$ and $\nu_n = 1 + n$.

---

### Additional Conventions & Clarifications

- **Points where $\mu'(t) = 0$ and non-$C^1$ pseudo-trajectories (Sections 2–3)**: Line 244 only assumes $\mu$ is strictly increasing and differentiable on $[0, \infty)$ (allowing isolated zeros of $\mu'$, e.g. $\mu(t) = 1 + t^3$ at $t = 0$) and line 334 only assumes $y$ is differentiable (not $C^1$). The paper's proof divides by $\mu'(t)$ in $|x|_t = \frac{\mu(t)}{\mu'(t)}|x|$ on $E^c(t)$ and implicitly requires continuity of $P^3(t)(\dots - y'(t))$ in $\mathcal{Y}$. In `ContinuousShadowing.lean`, Theorem 3.1 is proved unconditionally without `C¹` or `0 < μ'` assumptions by iterating only on the hyperbolic subspace (`P₃(t) w(t) = 0`) and differentiating $P_3(t)y(t)$ and $(P_1(t)+P_2(t))y(t) + w(t)$ separately.
- **Unit direction vectors in Examples 4.1 and 4.3 (Section 4)**: Lines 644 and 720 write scalar multiples of $\sin |x|$ for nonlinearities valued in $\mathbb{R}^3$ and $\mathbb{R}^2$. `Examples.lean` parameterizes `example1Nonlin` and `example3Nonlin` by any unit vector $v_0$ with $\|v_0\| = 1$.
- **Global `sup` notation in equation (5.5) (Section 5)**: Line 758 displays $\sup_{t \ge 0} |\dots| \le \frac{\delta \mu'(t)}{\mu(t)\nu(t)^d}$ as a carryover from the exponential case (while lines 780–784 invoke Corollary 3.3 using the pointwise bound). `HigherOrder.lean` formalizes the pointwise version in `secondOrder_shadowing_of_small` / `secondOrder_shadowing` alongside the literal `sSup` version in `secondOrder_shadowing_of_sup_pseudo`.

## Source & Attribution

- **Original Work**: Lucas Backes and Davor Dragičević, *"A general approach to nonautonomous shadowing for nonlinear dynamics"*, [`arXiv:2012.06797v1`](https://arxiv.org/abs/2012.06797v1) (submitted 2020-12-12; published in *Bulletin des Sciences Mathématiques*, DOI `10.1016/j.bulsci.2021.102996`).
- **Source License**: The staged arXiv preprint is dedicated to the public domain under the Creative Commons Zero 1.0 Universal (CC0 1.0) Public Domain Dedication ([summary](https://creativecommons.org/publicdomain/zero/1.0/), [legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode)). In accordance with Section 4(b) of the CC0 1.0 legal code, the source work is provided as-is without warranties of any kind to the extent permitted by applicable law.
- **Formalization & Non-Endorsement Notice**: This Lean 4 formalization is an independent AI-assisted adaptation created by Google DeepMind and released under the Apache-2.0 license. The original authors were not contacted and have not reviewed or endorsed this formalization.
