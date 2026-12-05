# Non-uniqueness for the `ab`-family of equations in Periodic case (`arXiv:2003.09250v1`)

Lean 4 formalization of Rajan Puri, *"Non-uniqueness for the ab-family of equations in Periodic case"* (`arXiv:2003.09250v1`, `periodic_case.tex`).

## Formalization Notes

The notes below record the five statement discrepancies identified between the compiled LaTeX source of Rajan Puri, *"Non-uniqueness for the ab-family of equations in Periodic case"* (`arXiv:2003.09250v1`, `periodic_case.tex`), and the mathematical statements verified in Lean 4. Every discrepancy below is accompanied by compiling counterexamples and sharp repaired characterizations in [`Errata.lean`](Papers/arxiv_2003_09250/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Spatial Sobolev domain, Eq. (2) (`periodic_case.tex`, line 114)

- **Compiled text**: Line 114 writes "$u_0(x) \in H^s(\mathbb{R})$, for $s < 3/2$ and $t \in \mathbb{R}$, $x \in \frac{\mathbb{R}}{2\pi\mathbb{Z}}$".
- **Note**: Although $x$ lies on the circle $\mathbb{T} = \mathbb{R}/(2\pi\mathbb{Z})$, the initial datum space is written as $H^s(\mathbb{R})$ instead of $H^s(\mathbb{T})$. Any nonzero $2\pi$-periodic peakon profile $x \mapsto c \cosh([x - q]_p - \pi)$ satisfies $|c \cosh([x - q]_p - \pi)| \ge |c| > 0$ globally on $\mathbb{R}$, so it does not belong to $L^1(\mathbb{R})$ or $L^p(\mathbb{R})$ for any finite nonzero $p$ (in particular $L^2(\mathbb{R})$, hence not $H^s(\mathbb{R})$).
- **Lean verification and repair**:
  - Counterexamples: `erratum_periodic_peakon_not_integrable_on_real` and `erratum_periodic_peakon_not_memLp_on_real` in `Errata.lean`.
  - Adjusted formulation: `Defs.lean`, `SobolevLimit.lean`, and `NonUniqueness.lean` state the Cauchy problem on `TauCeti.CircleSobolev s ℂ` over `AddCircle (2 * Real.pi)`, where a nonzero periodic peakon lies in $H^s(\mathbb{T})$ if and only if $s < 3/2$ (`erratum_periodic_peakon_mem_circleSobolev_iff`, `memℓp_peakonFourierCoeff_iff`).

### 2. Domain of the normalized periodic one-peakon formula (`periodic_case.tex`, line 130)

- **Compiled text**: Under the standing assumption $a \neq 0$, line 130 presents the periodic one-peakon traveling wave as
  $$u(x,t) = \pm \sqrt{c}\bigl(1 + (1 - a)\sinh^2\pi\bigr)^{-1/2}\cosh([x - ct]_p - \pi), \qquad c > 0.$$
- **Note**: The real-valued square root $(1 + (1 - a)\sinh^2\pi)^{-1/2}$ with wave speed $c > 0$ is only defined when $1 + (1 - a)\sinh^2\pi > 0$, i.e. $a < 1 + \sinh^{-2}\pi$. Whenever $a \ge 1 + \sinh^{-2}\pi$ (in particular for $a = 2$), $1 + (1 - a)\sinh^2\pi \le 0$ and no real periodic peakon amplitude yields a positive wave speed $c = (p^*)^2(1 + (1 - a)\sinh^2\pi) > 0$ (nor is $u$ real-valued for $a = 2$).
- **Lean verification and repair**:
  - Counterexamples: `erratum_onePeakonWave_denom_neg` ($1 + (1 - 2)\sinh^2\pi < 0$) and `erratum_onePeakonWave_no_positive_speed_at_two` in `Errata.lean`.
  - Adjusted formulation: `erratum_onePeakonWave_pos_denom_iff` characterizes the exact range $a < 1 + \sinh^{-2}\pi$ for `onePeakonWave`, while `travelingPeakon` in `PeakonSystem.lean` and `travelingPeakon_isABWeakSolution` in `PeakonODE.lean` formalize the unnormalized one-peakon wave
    $$u(t,x) = p^* \cosh\bigl([x - (q^* + (p^*)^2(1 + (1 - a)\sinh^2\pi)t)]_p - \pi\bigr),$$
    which yields a global periodic weak solution for all $a, b, p^*, q^* \in \mathbb{R}$ (traveling leftward when $a \ge 1 + \sinh^{-2}\pi$ and $p^* \neq 0$), and is the exact post-collision branch used in `NonUniqueness.lean`.

### 3. Non-degeneracy hypotheses in the converse of Lemma 2.1 (`periodic_case.tex`, lines 148–162)

- **Compiled text**: Lemma 2.1 states that the periodic two-peakon function Eq. (4) solves the periodic `ab`-equation if and only if $(q_1, q_2, p_1, p_2)$ satisfies the $4 \times 4$ ODE system Eq. (5).
- **Note**: Without non-degeneracy and $C^1$ hypotheses ($p_1(t) \neq 0$, $p_2(t) \neq 0$, and $q_2(t) - q_1(t) \notin 2\pi\mathbb{Z}$), the "only if" direction admits counterexamples:
  1. If $p_1 \equiv 0$, $q_1$ contributes nothing to $u$, while the ODE right-hand side for $q_1'$ contains $p_2^2[1 + (1 - 3a)\sinh^2([q_1 - q_2]_p - \pi)] \neq 0$.
  2. If $q_1 = q_2 \equiv 0$, colliding peakons with $p_1 = p_2 \equiv 1$ form a stationary one-peakon weak solution at $a_0 = 1 + \sinh^{-2}\pi$, whereas the ODE right-hand side for $p_1'$ is nonzero; likewise, $p_1 \equiv 1$, $p_2 \equiv -1$, $q_1 = q_2 \equiv 0$ gives the identically zero weak solution with $p_1, p_2 \neq 0$ for every $a \neq 0$ and $b \in \mathbb{R}$, yet the ODE right-hand side for $q_1'$ equals $-4a\sinh^2\pi \neq 0$.
- **Lean verification and repair**:
  - Counterexamples: `erratum_lemma2_1_zero_momentum_counterexample`, `erratum_lemma2_1_coincident_positions_counterexample`, and `erratum_lemma2_1_canceling_coincident_weakSolution_not_ode` in `Errata.lean`.
  - Adjusted formulation: `twoPeakon_isABWeakSolution_of_ode`, `twoPeakon_ode_of_isABWeakSolution`, and `twoPeakon_isABWeakSolution_iff_ode` in `PeakonODE.lean` establish the equivalence on open time intervals under $q_1, q_2, p_1, p_2 \in C^1(I)$, $p_1(t) \neq 0$, $p_2(t) \neq 0$, and $q_2(t) - q_1(t) \notin 2\pi\mathbb{Z}$.

### 4. Omitted $\sinh^2\pi$ factor in $L_a(\mu)$, $L_a(0)$, and nonvanishing domain of $L_a$ (`periodic_case.tex`, lines 202–211, 242, 356–361, 397–405)

- **Compiled text**: Lines 202–206 choose $\mu = \mu(a) \in (0, 2\pi)$ so that $L_a(\mu) = (1-a)\sinh^2\pi + (3a-1)\sinh^2([\mu]_p - \pi) = ca$ with $1 < c < 2$. Line 208 prints $\lim_{q \to 0} L_a(q) = 2a\sinh^2\pi$, then asserts that "$L_a(\mu)$ can never take the value $0$ when $a \neq 0$ on the domain $\mu \ge 0$", and Proposition 2.2 (lines 209–211) states that $h(t)$, $w(t)$, and $z(t)$ remain bounded for all $q(t) \ge 0$. Later, lines 356–361 and 397–405 (including Eq. (16)) omit the $\sinh^2\pi$ factor, writing $\lim_{q \to 0} L_a(q) = 2a$ and the bounds $ca \le L_a(q) \le 2a$ and $2a < L_a(q) < ca$. (Separately, Eq. (11) at line 242 writes the power $(2-b)/(2(1-3a))$ in Proposition 2.2 without splitting out $a = 1/3$, and line 416 prints $q(0) = q_1(0) - q_2(0)$ instead of $q_2(0) - q_1(0)$.)
- **Note**:
  1. At $q = 0$, $\sinh^2([0]_p - \pi) = \sinh^2\pi$, so $L_a(0) = 2a\sinh^2\pi \neq 2a$ for all $a \neq 0$ (matching line 208, whereas lines 206, 356–361, and 397–405 omit $\sinh^2\pi$). The consistent target scaling in the definition of $\mu(a)$ and the Theorem 2.3 $L_a$ bounds is $ca\sinh^2\pi$ and $2a\sinh^2\pi$ rather than $ca$ and $2a$. For instance, at $a = 1/2$ and any $c \in (1, 2)$, $L_{1/2}(\mu) \ge \frac{1}{2}\sinh^2\pi > 2 > c/2$, so $L_{1/2}(\mu) = c/2$ has no solution.
  2. $L_a(\mu) \neq 0$ for all $\mu \ge 0$ holds if and only if $a \in (0, 1)$; when $a < 0$ or $a \ge 1$, $L_a(\mu)$ changes sign or vanishes inside $[0, \pi]$ (for example, $L_1(\pi) = 0$). Consequently, Proposition 2.2's literal boundedness assertion for all $q(t) \ge 0$ requires avoiding zeros of $L_a$ whenever $a \notin (0, 1)$; uniform $(h, w, z)$ bounds hold on all of $[0, 2\pi)$ for $a \in (0, 1)$ and on every compact subinterval $[q_{\min}, q_{\max}] \subseteq [0, 2\pi)$ on which $L_a \neq 0$, in particular on the collision regime $[0, \mu(a)]$ used in Theorem 2.3 and Theorem 1.1.
- **Lean verification and repair**:
  - Counterexamples: `erratum_kernelFactor_zero_ne_two_mul`, `erratum_literal_mu_formula_inconsistent`, and `erratum_kernelFactor_forall_ne_zero_nonneg_iff` in `Errata.lean`.
  - Adjusted formulation: `initialSeparation` in `CollisionTime.lean` selects $\mu(a) \in (0, \pi)$ (setting $\mu(a) = \pi/2$ for $a \in [0, 1]$ and $\mu(a) = \pi - \operatorname{arsinh}(\sqrt{(2a-1)/(3a-1)}\sinh\pi)$ otherwise), proving that $L_a$ keeps constant sign with the restored $\sinh^2\pi$ bounds on $[0, \mu(a)]$ (`abKernelFactor_pos_bounds_of_pos`, `abKernelFactor_neg_bounds_of_neg`), while `QHWZSystem.lean` establishes uniform $(h, w, z)$ bounds on compact $q$-intervals where $L_a \neq 0$ (and on all of $[0, 2\pi)$ when $a \in (0, 1)$) and supplies the smooth exponential formula `qhwzZRatio` at $a = 1/3$.

### 5. Collision limit profile, Eq. (17) (`periodic_case.tex`, line 430)

- **Compiled text**: Eq. (17) (line 430) writes $C(x) = p^*\cosh([q^*]_p - \pi)$.
- **Note**: The formula omits $x - $ inside the periodic wrapper $[\cdot]_p$, making the literal right-hand side constant in $x$ rather than a periodic peakon centered at $q^*$. Line 443 immediately computes its Fourier transform as $\widehat{C}(\xi) = \sinh\pi \cdot \frac{2p^* e^{-i\xi q^*}}{1+\xi^2}$, confirming that the intended profile is $C(x) = p^*\cosh([x - q^*]_p - \pi)$.
- **Lean verification and repair**:
  - Counterexamples: `erratum_eq18_literal_constant_vs_peakon` (comparing values at $0$ and $\pi$ in `AddCircle (2 * Real.pi)`) and `erratum_eq18_fourierCoeff_literal_vs_peakon` (comparing nonzero Fourier modes) in `Errata.lean`.
  - Adjusted formulation: `SobolevLimit.lean` and `NonUniqueness.lean` define the collision limit as `circlePeakonSobolev s hs p_star q_star`, proving $H^s(\mathbb{T})$ convergence `tendsto_twoPeakonSobolev_collision` for both position collisions ($T = T^c$) and momentum vanishing ($T = T^p$).

## Source & Attribution

- **Title**: *Non-uniqueness for the ab family of equations in periodic case*
- **Author(s)**: Rajan Puri
- **Copyright**: Copyright © 2020 Rajan Puri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.09250v1 (`arXiv:2003.09250v1`); arXiv math.AP (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Canonical spaces**: The periodic spatial domain $\mathbb{T} = \mathbb{R}/(2\pi\mathbb{Z})$ is modeled by `AddCircle (2 * Real.pi)` with normalized Haar measure `AddCircle.haarAddCircle`, and $H^s(\mathbb{T})$ is modeled by `TauCeti.CircleSobolev s ℂ` (for Fourier uniqueness and Helmholtz duality, importing `TauCeti.Analysis.Fourier.Uniqueness`, `TauCeti.Analysis.Sobolev.Circle`, and `TauCeti.Analysis.Calculus.PeriodicDeriv`). Finite-time maximal ODE existence in the $(q, h, w, z)$ coordinates uses `ODE.IsForwardODESolIco` from `PaperLib.Analysis.ODE.CompactExit`.
- **Fourier normalization convention**: In Section 2.1 of `periodic_case.tex`, the periodic Fourier coefficients are written using the unnormalized integral $\int_0^{2\pi} e^{-inx} u(x)\,dx$, carrying a factor $2\sinh\pi$. Under Mathlib's probability-normalized Haar measure `AddCircle.haarAddCircle`, the corresponding coefficient `peakonFourierCoeff c q n` carries the factor $\sinh\pi / \pi$.
- **Statement discrepancies and repairs**: Five compiled statements in `arXiv:2003.09250v1` omit domain hypotheses or contain minor typographical slips as written literally; the main formalization proves the sharp, amended formulations, and [`Errata.lean`](Papers/arxiv_2003_09250/Errata.lean) proves compiling counterexamples for the literal readings. See `## Formalization Notes` for details.

## Statement Correspondence

| Source Reference (`periodic_case.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Eqs. (1)–(3) (L109–126) | `abSpatialOp`, `IsABWeakSolution`, `IsABCauchySolution` | $H^{-1}(\mathbb{T})$ pairing formulation on $L^3(\mathbb{T}) \cap W^{1,3}_{\text{per}}(\mathbb{T})$; repairs $H^s(\mathbb{R})$ typo to $H^s(\mathbb{T})$ |
| Periodic 1-peakon (L129–135) | `onePeakonWave`, `travelingPeakon`, `onePeakonWave_isABWeakSolution`, `travelingPeakon_isABWeakSolution` | Normalized formula requires $1 + (1 - a)\sinh^2\pi > 0$; `travelingPeakon` holds for all $a \in \mathbb{R}$ |
| FORQ & Novikov equations (L137–138) | `abSpatialOp_forq`, `abSpatialOp_novikov`, `exists_distinct_forqCauchySolutions` | Exact operator identities and FORQ ($a = 1/3, b = 2$) non-uniqueness |
| Overtaking solitons (L138) | `exists_overtaking_twoPeakon_collision`, `exists_distinct_overtaking_abCauchySolutions` | Taller positive peakon behind shorter positive peakon for $a > 0, b < 2$ |
| Theorem 1.1 (L139–140) | `exists_distinct_abCauchySolutions`, `not_unique_abCauchySolution` | Non-uniqueness in `TauCeti.CircleSobolev s ℂ` for $s < 3/2$ and all $a \neq 0, b \in \mathbb{R}$ |
| Lemma 2.1, Eqs. (4)–(5) (L148–162) | `twoPeakon_isABWeakSolution_of_ode`, `twoPeakon_ode_of_isABWeakSolution`, `twoPeakon_isABWeakSolution_iff_ode` | "Only if" adds $C^1$ regularity, $p_1, p_2 \neq 0$, and $q_2 - q_1 \notin 2\pi\mathbb{Z}$ |
| `(q, h, w, z)` system Eq. (6) & Proposition 2.2 (L164–288) | `IsQHWZSol`, `isQHWZSol_of_isTwoPeakonODESol`, `qhwz_z_eq`, `qhwz_h_sq_eq`, `qhwz_w_sq_eq`, `qhwz_uniform_bounds_of_mem_Icc`, `exists_global_or_q_exit_isQHWZSol` | Includes $a = 1/3$ exponential branch and compact $L_a \neq 0$ domain bounds |
| Theorem 2.3 (L290–426) | `exists_twoPeakon_collision_case1`–`case4`, `exists_finite_time_twoPeakon_collision` | All $(a \neq 0, b \in \mathbb{R})$ regimes with restored $\sinh^2\pi$ scaling and $T_c \le (q_{20} - q_{10})/\varepsilon$ |
| Collision profile Eq. (17) & Lemma 2.4 (L428–453) | `circlePeakonSobolev`, `tendsto_twoPeakonSobolev_collision`, `tendsto_norm_sub_twoPeakonSobolev_collision_nhdsLT` | Sharp $s < 3/2$ regularity and DCT convergence to the single-peakon / zero limit |
| Reflection & gluing proof of Theorem 1.1 (L427–453) | `isTwoPeakonODESol_reflect`, `circleReflectAt`, `isABWeakSolution_reflect`, `isABWeakSolution_glue_Ioo`, `isABCauchySolution_of_glue_Ioo` | Space-time reflected two-peakon branch vs post-collision single-peakon branch |

## Module Overview

All declarations live strictly in `namespace Papers.arxiv_2003_09250`:

- [`CircleKernel.lean`](Papers/arxiv_2003_09250/CircleKernel.lean): periodic wrapper `periodicWrap`, kernels `peakonKernel` / `peakonDerivKernel`, and circle single-/two-peakon profiles on `AddCircle (2 * π)`.
- [`SobolevOps.lean`](Papers/arxiv_2003_09250/SobolevOps.lean): `L¹(𝕋) ↪ CircleSobolev (-1) ℂ`, Helmholtz operator `1 - ∂_x²` and inverse `D⁻²`, and Parseval/duality identities for `circlePairing`.
- [`Defs.lean`](Papers/arxiv_2003_09250/Defs.lean): `HasPeriodicWeakDeriv`, cubic $L^1$ integrability bounds, `abSpatialOp` (including FORQ/Novikov specializations), `IsABWeakSolution`, and `IsABCauchySolution`.
- [`PeakonSystem.lean`](Papers/arxiv_2003_09250/PeakonSystem.lean): `onePeakonWave`, `travelingPeakon`, the `4 × 4` two-peakon ODE system `IsTwoPeakonODESol`, kernel factor `abKernelFactor`, and algebraic reduction to `IsQHWZSol`.
- [`PeakonPairing.lean`](Papers/arxiv_2003_09250/PeakonPairing.lean): $L^3(\mathbb{T})$ bounds, `HasPeriodicWeakDeriv` proofs, exact peakon Fourier coefficients, and exact `(1 - ∂_x²) ψ` pairings for single- and two-peakon profiles.
- [`SobolevLimit.lean`](Papers/arxiv_2003_09250/SobolevLimit.lean): sharp $s < 3/2$ `TauCeti.CircleSobolev` membership threshold, `circlePeakonSobolev`, dominated-convergence collision limit `tendsto_twoPeakonSobolev_collision`, and two-peakon vs one-peakon distinctness.
- [`QHWZSystem.lean`](Papers/arxiv_2003_09250/QHWZSystem.lean): smooth ODE well-posedness on `EuclideanSpace ℝ (Fin 4)`, exact first integrals (`z`, `h²`, `w²`) including $a = 1/3$, uniform bounds on $L_a$-nonvanishing slabs, exit dichotomy, and collision limits.
- [`CollisionTime.lean`](Papers/arxiv_2003_09250/CollisionTime.lean): `initialSeparation` $\mu(a) \in (0, \pi)$, sharp `abKernelFactor` bounds on $[0, \mu(a)]$, monotonicity of $p(t) = h(t)w(t)$, and finite-time collision (`exists_finite_time_twoPeakon_collision`, `exists_overtaking_twoPeakon_collision`).
- [`PeakonODE.lean`](Papers/arxiv_2003_09250/PeakonODE.lean): almost-everywhere uniqueness of periodic weak derivatives, sharp Lemma 2.1 equivalence `twoPeakon_isABWeakSolution_iff_ode`, and traveling single-peakon weak solutions.
- [`SpaceTimeReflect.lean`](Papers/arxiv_2003_09250/SpaceTimeReflect.lean): space-time reflection invariance `(t, x) ↦ (2T - t, 2q* - x)` for non-colliding ODE solutions, `TauCeti.CircleSobolev s ℂ` (`circleReflectAt`), and `IsABWeakSolution`.
- [`CollisionGluing.lean`](Papers/arxiv_2003_09250/CollisionGluing.lean): $H^{-1}(\mathbb{T})$ bounds for `abSpatialOp` in terms of $L^3(\mathbb{T})$ norms, smooth cutoff gluing across $t = T$ (`isABWeakSolution_glue_Ioo`), and lifting to `IsABCauchySolution`.
- [`NonUniqueness.lean`](Papers/arxiv_2003_09250/NonUniqueness.lean): main non-uniqueness theorems (`exists_distinct_abCauchySolutions`, `not_unique_abCauchySolution`), FORQ specialization, and overtaking-soliton specialization.
- [`Errata.lean`](Papers/arxiv_2003_09250/Errata.lean): compiling counterexamples and adjusted formulations for the five compiled discrepancies documented in `## Formalization Notes`.

## Building

```bash
lake build Papers_arxiv_2003_09250
```
