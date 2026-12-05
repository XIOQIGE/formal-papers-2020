# Formalization of *Approximate controllability of semi-linear heat equation with Non-instantaneous impulses, memory and delay* (`arXiv:2008.02094v3`)

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization (verified under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, lemmas, remarks, and controllability theorems from `Semilinear_heat_equation_with_NII.tex` (compiled PDF `Semilinear_heat_equation_with_NII.pdf`, `arXiv:2008.02094v3`, submitted `2020-08-04`, revised `2022-08-18`), by Hugo Leiva, Walid Zouhair, Mozhgan entekhabi Entekhabi, and Euro Lucena Delgado.

### Module Architecture

| Module | Source sections | Mathematical content & key declarations |
| :--- | :--- | :--- |
| [`HeatSemigroup.lean`](Papers/arxiv_2008_02094/HeatSemigroup.lean) | Sections 1–3 | State space `HeatState` ($L^2(0, \pi)$), isometric box identification `lpIooEquivBox`, orthonormal Dirichlet sine basis `sineBasis` / `sineBasis_ae_eq`, Dirichlet heat semigroup `heatSemigroup` with spectral series `hasSum_heatSemigroup` / `heatSemigroup_apply_eq_tsum`, self-adjointness `heatSemigroup_adjoint`, decay bound `norm_heatSemigroup_le`, control region `IsControlRegion`, and interior control operator `controlOp` / `controlOp_sineBasis_ne_zero`. |
| [`LinearControllability.lean`](Papers/arxiv_2008_02094/LinearControllability.lean) | Section 3 (`(3.1)`, Def. 3.1, Lemma 3.1, Remark 3.1, abstract Lemma 3.2) | Bounded-operator Gramian `gramian`, Tikhonov controls/errors `tikhonovControlOp` / `errorApprox`, `gramian_tfae`, Bochner control map `abstractControlMap` on $L^2((t_0, T]; U)$, `abstractControlMap_adjoint_ae`, `abstractGramian`, linear mild solutions `linearMildSolution`, `IsApproxControllableLinearOn`, `linearSystem_approxControllable_tfae` ($0 \le t_0 < T$), `linearSystem_approxControllable_tfae_of_le` ($0 \le t_0 \le T$), Tikhonov steering convergence `tendsto_linearMildSolution_linearSteeringControl`, and endpoint counterexample `not_approxControllable_at_endpoint_real_id`. |
| [`ImpulsiveSemilinear.lean`](Papers/arxiv_2008_02094/ImpulsiveSemilinear.lean) | Sections 1–2 (`(2.1)`–`(2.3)`, Def. 2.1), Section 4 (Theorem 4.1, Remark 4.1) | Impulsive partitions `ImpulsivePartition`, piecewise continuous histories `IsPiecewiseHistory` and trajectories `IsImpulsiveTrajectory`, Duhamel continuity `continuousOn_duhamel_integral`, forcing `memoryDelayForcing`, mild solutions `IsImpulsiveMildSolution`, well-posedness `HasUniqueImpulsiveMildSolution`, pullback identity `IsImpulsiveMildSolution.eq_add_integral_of_sLast_lt`, main abstract pullback theorems `isApproxControllableImpulsive_of_pointDelay` / `isApproxControllableImpulsive_of_bounded_memory`, and power growth envelope `continuousOn_pow_add_const`. |
| [`SemilinearControllability.lean`](Papers/arxiv_2008_02094/SemilinearControllability.lean) | Sections 2–4 (Lemma 3.2, Theorem 4.1, Remark 4.1, PDE `(1.1)`–`(2.1)`) | Heat controllability `heatLinear_approxControllableOn`, Tikhonov steering `tendsto_heatLinear_steering`, heat endpoint counterexample `not_heatLinear_approxControllableOn_zero`, abstract heat controllability `heatImpulsive_approxControllable` / `heatImpulsive_approxControllable_of_pow_add_const`, $L^2(0, \pi)$ Nemytskii liftings (`nemytskiiG`, `nemytskiiF`, `nemytskiiImpulse`), Krasnosel'skii continuity (`continuous_nemytskiiG`, `continuousOn_nemytskiiF`), PDE Theorem 4.1 `heatPDE_approxControllable`, concrete Lemma 3.2 witnesses (`exampleLinear_approxControllable`, `exampleLinear_tendsto_steering`, `exampleLinear_steering_at_alpha`), and intended-domain witnesses (`heatWitnessSol_zero_isImpulsiveMildSolution`, `exists_heatPDE_approxControllable_witness`). |

### Paper-to-Lean Correspondence

All line references below correspond to the `v3` LaTeX source `Semilinear_heat_equation_with_NII.tex`.

| Paper item | Source lines (`Semilinear_heat_equation_with_NII.tex`) | Primary Lean declarations |
| :--- | :--- | :--- |
| Section 1–2 PDE `(1.1)`, Dirichlet semigroup $S(t)$, decay $\|S(t)\| \le e^{-t}$, $B_\theta$ | L358–406 | `HeatState`, `sineBasis`, `sineBasis_ae_eq`, `heatSemigroup`, `hasSum_heatSemigroup`, `heatSemigroup_apply_eq_tsum`, `heatSemigroup_adjoint`, `norm_heatSemigroup_le`, `IsControlRegion`, `controlOp`, `controlOp_adjoint`, `controlOp_sineBasis_ne_zero` |
| Section 2 Nemytskii liftings `(2.1)`–`(2.2)`, spaces $\mathcal{PW}$ & $\mathcal{PC}$ | L397–441 | `ImpulsivePartition`, `IsPiecewiseHistory`, `historyNorm`, `IsImpulsiveTrajectory`, `memoryDelayForcing`, `nemytskiiG`, `nemytskiiF`, `nemytskiiImpulse`, `continuous_nemytskiiG`, `continuousOn_nemytskiiF` |
| Definition 2.1 (`Eq. (2.3)`) & standing uniqueness assumption | L443–461 | `IsImpulsiveMildSolution`, `HasUniqueImpulsiveMildSolution`, `heatWitnessSol_zero_isImpulsiveMildSolution`, `exists_heatPDE_approxControllable_witness` |
| Section 3 System `(3.1)` & linear approximate controllability | L464–478 | `linearMildSolution`, `IsApproxControllableLinearOn`, `isApproxControllableLinearOn_iff_denseRange` |
| Definition 3.1 (Controllability map $G_{Tl}$, adjoint $G_{Tl}^*$, Gramian $Q_{Tl}$) | L479–498 | `ControlL2`, `abstractControlMap`, `abstractControlMap_adjoint_eq_toLp`, `abstractControlMap_adjoint_ae`, `abstractGramian`, `abstractGramian_apply_eq_integral`, `inner_abstractGramian_self_eq_integral` |
| Lemma 3.1 (Controllability equivalence `(a)`–`(d)`) | L500–507 | `gramian_tfae`, `linearSystem_approxControllable_tfae`, `linearSystem_approxControllable_tfae_of_le`, `not_approxControllable_at_endpoint_real_id`, `not_heatLinear_approxControllableOn_zero` |
| Remark 3.1 (Tikhonov operators $\Gamma_{\alpha T l}$ and error $E_{Tl}$) | L508–527 | `tikhonovControlOp`, `controlApprox`, `tikhonovErrorOp`, `errorApprox`, `apply_tikhonovControlOp`, `tendsto_apply_tikhonovControlOp_of_denseRange` |
| Lemma 3.2 (Linear heat controllability & Tikhonov steering) | L528–578 | `heatLinear_approxControllableOn`, `heatSteeringControl`, `heatSteeringControlExt`, `heatLinear_steering_eq`, `tendsto_heatLinear_steering`, `tendsto_heatLinear_steeringExt` |
| Theorem 4.1 (`Eq. (4.1)`, Impulsive semilinear heat controllability) | L582–671 | `IsApproxControllableImpulsive`, `IsImpulsiveMildSolution.eq_add_integral_of_sLast_lt`, `isApproxControllableImpulsive_of_pointDelay`, `isApproxControllableImpulsive_of_bounded_memory`, `heatImpulsive_approxControllable`, `heatPDE_approxControllable` |
| Remark 4.1 (Power-plus-constant growth envelope $\rho(\xi) = e\xi^\beta + \eta$) | L673–675 | `continuousOn_pow_add_const`, `heatImpulsive_approxControllable_of_pow_add_const` |
| Concrete Lemma 3.2 witnesses (pre-`v3` numerical example removed in `v3`) | — | `exampleTheta_isControlRegion`, `exampleTarget_ae_eq`, `exampleLinear_approxControllable`, `exampleLinear_tendsto_steering`, `exampleLinear_steering_at_alpha` |

*(Subsections 4.1–4.3 sketch open problems on non-autonomous ODEs, beam equations, and strongly damped wave equations for future work and make no proved claims.)*

## Formalization Notes

This section records mathematical statement discrepancies and modeling clarifications found while formalizing `Semilinear_heat_equation_with_NII.tex` (`arXiv:2008.02094v3`, revised `2022-08-18`).

### 1. Closed-Interval Observability at the Degenerate Endpoint $l = 0$ (Section 3, Definition 3.1 & Lemmas 3.1–3.2)

- **Source location**: `Semilinear_heat_equation_with_NII.tex` (`arXiv:2008.02094v3`), Section 3 introductory prose (line 463), Definition 3.1 (lines 479–498, formerly Definition 3.2 in earlier revisions), Lemma 3.1 (lines 500–507), and Lemma 3.2 (lines 528–546).
- **Discrepancy**: In `v3`, the Section 3 introductory prose (line 463) added $l > 0$ when describing the linear heat equation result (Lemma 3.2). However, Definition 3.1 (line 480) still introduces the controllability map $G_{Tl} : L^2(T-l, T; \mathcal{U}) \to \mathcal{X}$ and the Gramian $Q_{Tl} = G_{Tl} G_{Tl}^*$ for **$l \in [0, T)$**, and Lemma 3.1 still asserts without restricting $l > 0$ that the linear system `(3.1)` is approximately controllable on $[T - l, T]$ if and only if:
  - (a) $\overline{\mathrm{Rang}(G_{Tl})} = \mathcal{X}$,
  - (b) $B_\theta^* S^*(T - t)x = 0$ for all $t \in [T - l, T]$ implies $x = 0$,
  - (c) $\langle Q_{Tl} x, x \rangle > 0$ for all $x \neq 0$,
  - (d) $\lim_{\alpha \to 0^+} \alpha (\alpha I + Q_{Tl})^{-1} x = 0$ for all $x \in \mathcal{X}$.

  Likewise, the theorem box of Lemma 3.2 (lines 528–546) omits explicit bounds $0 < l \le T$ (and Definition 3.1 excludes $l = T$).

  When $l = 0$, the closed interval $[T - l, T] = [T, T] = \{T\}$ is a singleton whereas $(T, T]$ has Lebesgue measure zero, so $G_{T,0} = 0$ and $Q_{T,0} = 0$. Condition (b) on $[T, T]$ reduces to injectivity of $B_\theta^*$ ($B_\theta^* x = 0 \Rightarrow x = 0$), which holds whenever $B_\theta^*$ is injective (for instance, for $B_\theta = \mathrm{id}$ with $\theta = (0, \pi)$ on $L^2(0, \pi)$, or $B = \mathrm{id}$ on $\mathbb{R}$), whereas approximate controllability on $[T, T]$ and conditions (a), (c), and (d) fail on any nontrivial Hilbert space $\mathcal{X}$.

- **Formalized counterexamples**:
  - `Papers.arxiv_2008_02094.not_heatLinear_approxControllableOn_zero` (`SemilinearControllability.lean`): constructs the counterexample directly on the paper's state space `HeatState = L²(0, π)` with `heatSemigroup`, control region $\theta = (0, \pi)$ (`IsControlRegion θ`), $T = 1$, and $l = 0$, proving that closed-interval adjoint observability on $[1, 1]$ holds while approximate controllability fails.
  - `Papers.arxiv_2008_02094.not_approxControllable_at_endpoint_real_id` (`LinearControllability.lean`): establishes the same failure on $\mathbb{R}$ with $S = \mathrm{id}$ and $B = \mathrm{id}$ at $t_0 = T \ge 0$.

- **Sharp repairs**:
  - `Papers.arxiv_2008_02094.linearSystem_approxControllable_tfae` (`LinearControllability.lean`): proves the full closed-interval equivalence on $[t_0, T]$ under the sharp hypothesis $0 \le t_0 < T$ (equivalently $0 < l \le T$).
  - `Papers.arxiv_2008_02094.linearSystem_approxControllable_tfae_of_le` (`LinearControllability.lean`): proves the equivalence for all $0 \le t_0 \le T$ (including $t_0 = T$, i.e., $l = 0$) by formulating adjoint observability over the half-open interval $(t_0, T]$.
  - `Papers.arxiv_2008_02094.heatLinear_approxControllableOn` (`SemilinearControllability.lean`): establishes approximate controllability of the linear heat equation on $[T - l, T]$ for all $0 < l \le T$.

### 2. Memory Kernel Domain, Strictly Positive Delay, Impulse Intervals, and `v3` Revisions

- **Memory kernel domain in Section 2**: In `Semilinear_heat_equation_with_NII.tex` (Section 2, line 461), the memory kernel assumption is written $M \in L^\infty([0, T] \times [0, \pi])$, whereas in `(1.1)`, `(2.1)`, and the proof of Theorem 4.1 (lines 359, 399, 430, 619–659) $M(t, s)$ is integrated with respect to time over $0 \le s \le t \le T$. Following the integral equations in `(1.1)`–`(2.2)`, `integrableOn_memory_of_bounded`, `heatImpulsive_approxControllable`, and `heatPDE_approxControllable` model $M$ as measurable and essentially bounded on $(0, T] \times (0, T]$.
- **Strict delay positivity and point-delay evaluation**: In Theorem 4.1 (`Semilinear_heat_equation_with_NII.tex`, lines 591–671), the pullback argument selects $0 < l < \min\{T - s_N, r\}$ so that $s - r < T - l$ for all $s \in [T - l, T]$ (lines 605, 651), and evaluates $f^1$ at the point-delayed state $\omega_s(-r) = \omega(s - r) \in \mathcal{X}$ (lines 406, 648, 659). Accordingly `isApproxControllableImpulsive_of_pointDelay`, `heatImpulsive_approxControllable`, and `heatPDE_approxControllable` make the strict positivity hypothesis `0 < r` explicit and formulate the growth bound on $f^1(t, \omega(t - r), u(t))$ in terms of $\|\omega(t - r)\|_{\mathcal{X}}$.
- **Impulse interval labels in `111.png` prose vs. equations**: In `Semilinear_heat_equation_with_NII.tex` line 378, the prose commentary on figure `111.png` writes that the green bands represent the impulsive interval from $s_k$ to $t_k$; in `111.png` itself, the green intervals cover $[s_i, t_{i+1}]$ and the hatched intervals cover $[t_i, s_i]$, matching equations `(1.1)`, `(2.1)`, `(2.2)`, and `(2.3)` (Definition 2.1), which place the PDE evolution on $\bigcup_{i=0}^N (s_i, t_{i+1}]$ and impulses on $\bigcup_{i=0}^N (t_i, s_i]$. `IsImpulsiveMildSolution` follows equations `(1.1)`–`(2.3)` consistently. Also, `G_i^1` is written with domain $(t_i, s_i]$ at line 406 (and `G_i` at line 369) while `(2.3)` evaluates $G_i^1(s_i, \dots)$; `nemytskiiImpulse` models $G_i^1$ on $[t_i, s_i]$ so evaluation at $s_i$ remains defined even if $t_i = s_i$.
- **Revisions in `arXiv:2008.02094v3`**: Compared to the earlier pre-revision draft, `v3` (`Semilinear_heat_equation_with_NII.tex`) adds fourth coauthor E. L. Delgado to the LaTeX header, removes the standalone numbered definitions of linear/semilinear approximate controllability (renumbering $G_{Tl}, Q_{Tl}$ as Definition 3.1), adds $l > 0$ in Section 3 prose (line 463), and removes Section 5 (numerical example, its displayed example equation, and Mathematica figure `numerical`). The concrete Lemma 3.2 instantiation lemmas `exampleTheta_isControlRegion`, `exampleTarget_ae_eq`, `exampleLinear_approxControllable`, `exampleLinear_tendsto_steering`, and `exampleLinear_steering_at_alpha` are retained in `SemilinearControllability.lean` as verified `HeatState` witnesses of Lemma 3.2.

## Source & Attribution

- **Title**: *Approximate controllability of semi-linear heat equation with Non-instantaneous impulses, memory and delay*
- **Author(s)**: Hugo Leiva, Walid Zouhair, Mozhgan entekhabi Entekhabi, Euro Lucena Delgado (LaTeX source header: H. Leiva, W. Zouhair, M. N. Entekhabi, and E. L. Delgado)
- **Copyright**: Copyright © 2020 Hugo Leiva, Walid Zouhair, Mozhgan entekhabi Entekhabi, Euro Lucena Delgado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2008.02094 (`arXiv:2008.02094v3`, submitted `2020-08-04`, revised `2022-08-18`); arXiv math.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
