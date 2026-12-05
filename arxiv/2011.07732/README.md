# Formalization of Kanno (2020), *Exploiting Lagrange duality for topology optimization with frictionless unilateral contact*

- **Author**: Yoshihiro Kanno
- **Journal**: *Japan Journal of Industrial and Applied Mathematics*, Vol. 37, pp. 25–48 (2020)
- **Source**: `arXiv:2011.07732v1` (2020-11-16; staged source in `main.tex`)

## Formalization Notes

All line numbers below refer to the compiled LaTeX source `main.tex` (`arXiv:2011.07732v1`, 2020-11-16).

### 1. Missing nonnegativity constraint `w_e ≥ 0` in the truss dual compliance and SOCP problems

- **Source location**: `main.tex`, Theorem 1 (lines 528–556), proof step Eq. (11) (lines 653–677), and the SOCP Problem (12) (lines 685–709).
- **Note**: Theorem 1 states that for any $x \in \mathbb{R}_+^m$, the compliance $\pi(x)$ equals the minimum of $\sum_{e=1}^m w_e - 2 g^\top r$ over $w \in \mathbb{R}^m$, $q \in \mathbb{R}^m$, and $r \in \mathbb{R}^c$ subject to $w_e x_e \ge \frac{l_e}{E} q_e^2$, $\sum_{e=1}^m q_e b_e = f + C_{\mathrm{n}}^\top r$, and $r \le 0$. In the proof (Eq. (11)), the step rewriting
  $$\min_{w_e \in \mathbb{R}} \left\{ w_e \;\middle|\; w_e x_e \ge \frac{E}{l_e} x_e^2 c_e^2,\ q_e = \frac{E}{l_e} x_e c_e \right\} = \min_{w_e \in \mathbb{R}} \left\{ w_e \;\middle|\; w_e x_e \ge \frac{l_e}{E} q_e^2 \right\}$$
  is valid when $x_e > 0$, but fails when $x_e = 0$ and $q_e = 0$: on the left-hand side, $w_e \ge \frac{E}{l_e} x_e c_e^2 = 0$ forces $w_e \ge 0$, whereas on the right-hand side $w_e \cdot 0 \ge 0$ holds for every $w_e \in \mathbb{R}$, sending the infimum over $w_e$ to $-\infty$ whenever some member vanishes ($x_e = 0$) and a force-balanced pair $(q, r)$ has $q_e = 0$. The same omission propagates into Problem (12) (lines 685–709), although the paper's subsequent rotated-cone rewrite $(\sqrt{l_e/E}\, q_e, w_e, x_e) \in \mathcal{K}^3$ (lines 710–720) implicitly restores $w_e \ge 0$.
- **Counterexample (`Papers.arxiv_2011_07732.ErrataAndWitnesses`)**:
  `Papers.arxiv_2011_07732.trussErratumWitness` is a two-bar, two-DOF truss (`E = 1`, `l = ![1, 1]`, `b_0 = ![1, 0]`, `b_1 = ![0, 1]`, unit obstacle normal `(0, 1)`, initial gap `g = ![1]`, load `f = ![1, 0]`, volume bound `v = 1`) satisfying all standing hypotheses (`trussErratumWitness_standing`, including positive definiteness of `K(1)`). At the optimal design `x = ![1, 0]`, the true compliance and optimal design value equal `1` (`trussErratumWitness_compliance_eq_one`, `trussErratumWitness_designPrimalVal_eq_one`), whereas the unguarded problems `trussDualValUnguarded ![1, 0]` and `trussSOCPValUnguarded 1` evaluate to `⊥` (`-∞`) via `w = ![1, M - 1]`, `q = ![1, 0]`, `r = ![0]` for arbitrary `M : ℝ` (`trussErratumWitness_unguardedDual_eq_bot`, `trussErratumWitness_unguardedSOCP_eq_bot`).
- **Formalization**: Adding `0 ≤ w e` for all `e` (`Papers.arxiv_2011_07732.ContactTruss.TrussDualFeasible` and `Papers.arxiv_2011_07732.ContactTruss.TrussSOCPFeasible`) restores equality with the rotated-cone constraint $\mathcal{K}^3$ and yields strong duality `compliance_eq_trussDualVal` and `designPrimalVal_eq_trussSOCPVal` for all `x ≥ 0`.

### 2. Missing nonnegativity constraint `w_e ≥ 0` in the continuum dual compliance and topology optimization problems

- **Source location**: `main.tex`, Theorem 2 (lines 1373–1397), Problem (30) (lines 1377–1394), and Problem (33) (lines 1469–1492).
- **Note**: By analogy with Theorem 1, Theorem 2 omits `w_e ≥ 0` in Problem (30) ($w_e \rho_e^p \ge s_e^\top \kappa^{-1} s_e$), and Problem (33) omits `w_e ≥ 0` while explicitly permitting void elements $\rho_e = 0$ (lines 1497–1499). Whenever any element has $\rho_e = 0$ and a feasible generalized stress state satisfies $s_e = 0$, the inequality $w_e \cdot 0^p \ge 0$ places no lower bound on $w_e$, driving both problems to $-\infty$. As in Section 2, the sequential SOCP rewrite into $\mathcal{K}^7$ (lines 1519–1527) implicitly includes $w_e \ge 0$.
- **Counterexample (`Papers.arxiv_2011_07732.ErrataAndWitnesses`)**:
  `Papers.arxiv_2011_07732.continuumErratumBody` is a two-element, 6-DOF SIMP body ($\kappa = \mathrm{diag}(2, 1, 1, 1, 1)$, `p = 3`, unit obstacle normal on DOF `5`, `g = ![1]`, `f = ![0, 2, 0, 0, 0, 0]`, identity density filter `continuumIdFilter`, volume bound `v = 1`) satisfying all standing hypotheses (`continuumErratumBody_standing`). At `ρ = ![1, 0]`, primal compliance equals `2` (`continuumErratumBody_compliance_eq_two`) and `0 ≤ topologyPrimalVal continuumIdFilter 1 ≤ 2`, whereas `continuumDualValUnguarded ![1, 0] = ⊥` and `contactTopologyValUnguarded continuumIdFilter 1 = ⊥` via `w = ![2, M - 2]`, `s_0 = ![2, 0, 0, 0, 0]`, `s_1 = 0`, `t = 0`, `r = 0` (`continuumErratumBody_unguardedDual_eq_bot`, `continuumErratumBody_unguardedTopology_eq_bot`).
- **Formalization**: Adding `0 ≤ w e` (`Papers.arxiv_2011_07732.ContinuumBody.ContinuumDualFeasible` and `Papers.arxiv_2011_07732.ContinuumBody.ContactTopologyFeasible`) restores strong duality `compliance_eq_continuumDualVal` and filtered topology equivalence `topologyPrimalVal_eq_contactTopologyVal` for all nonnegative densities $\rho \ge 0$.

## Source & Attribution

- **Title**: *Exploiting Lagrange duality for topology optimization with frictionless unilateral contact*
- **Author(s)**: Yoshihiro Kanno
- **Copyright**: Copyright © 2020 Yoshihiro Kanno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.07732v1 (`arXiv:2011.07732v1`); DOI: https://doi.org/10.1007/s13160-019-00375-1; Japan Journal of Industrial and Applied Mathematics, Vol. 37, pp. 25–48 (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, reformulations, and theorems in Sections 1–3 of the paper:

- **Covered**:
  - Rotated second-order cones $\mathcal{K}^n$ and exact equivalences with Lorentz second-order cones (Section 1).
  - Elastic truss unilateral contact compliance, complementary compliance, Lagrangian saddle evaluations, amended Theorem 1 (with `0 ≤ w e`), volume-constrained rotated SOCP reformulation, and Remark 3 nonconvex equilibrium and $K(x)^{-1}$ formulations (Section 2.1–2.2).
  - Perturbation functional $\Phi_x$, Fenchel–Moreau biconjugate and Fenchel conjugate identities, noncompact–compact Sion minimax exchange, LP/vertex evaluation over the design polytope, epigraph LP/conic and symmetric box QP reductions, and the displacement-only $\psi$-dual (Section 2.3).
  - Continuum SIMP compliance with positive definite $5 \times 5$ constitutive tensor $\kappa$, density filter $\rho = H x$, amended Theorem 2 (with `0 ≤ w e`), filtered topology optimization equivalence, and tangent minorization / conservative inner-approximation properties of the sequential $\mathcal{K}^7$ SOCP subproblem (Section 3).
  - Compiling Lean counterexamples for the unguarded dual/SOCP/topology formulations and non-degenerate active-contact structural witnesses.
- **Out of scope**:
  - Section 4 consists of empirical MATLAB/CPLEX/SeDuMi numerical experiments on $10 \times 5$ truss grids and $80 \times 32$ Q4 meshes and is not formalized as computational output; instead, small concrete active-contact instances satisfying all standing hypotheses are verified symbolically in Lean.

## Module Structure

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2011_07732.Defs` | Sections 1, 2, 3 | `isRotatedSOC`, `rotatedCone`, `ContactTruss`, `ContinuumBody`, `DensityFilter`, primal/dual/SOCP/LP/QP/linearized definitions and APIs |
| `Papers.arxiv_2011_07732.QuadraticLagrange` | Sections 2.2, 3 | General Slater-free strong Lagrange duality for finite-dimensional PSD quadratic compliance via Frank–Wolfe attainment and polyhedral KKT necessity |
| `Papers.arxiv_2011_07732.TrussDuality` | Sections 2.1–2.2 | Complementary compliance, Lagrangian evaluations, amended Theorem 1, truss SOCP equivalence, Remark 3 `hatLagrangian` / `notRecommendedVal` / `invStiffnessVal` |
| `Papers.arxiv_2011_07732.TrussPerturbation` | Section 2.3 | Perturbation convexity/closedness, Fenchel–Moreau & conjugate identities, Sion minimax, strain-energy LP evaluation, `lpFormVal`, `qpBetaFormVal`, `psiDual` |
| `Papers.arxiv_2011_07732.ContinuumDuality` | Section 3 | Continuum complementary compliance, amended Theorem 2, filtered topology duality, `invSqrt` identities, SIMP linearization minorization & sequential SOCP feasibility |
| `Papers.arxiv_2011_07732.ErrataAndWitnesses` | Formalization notes & Section 4 witnesses | Counterexamples to unguarded dual/SOCP/topology statements (`trussErratumWitness_*`, `continuumErratumBody_*`) and active-contact witnesses (`activeContactTruss_*`, `activeContactBody_*`) |
