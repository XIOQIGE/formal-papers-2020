# Open-Loop Potential Difference Games with Inequality Constraints (`arXiv:2011.01674v2`)

Lean 4 formalization of Aathira Prasad and Puduru Viswanadha Reddy,
*Open-loop potential difference games with inequality constraints* (`arXiv:2011.01674v2`).

## Source & Attribution

- **Title**: *Open-loop potential difference games with inequality constraints*
- **Author(s)**: Aathira Prasad, Puduru Viswanadha Reddy
- **Copyright**: Copyright © 2020 Aathira Prasad, Puduru Viswanadha Reddy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.01674v2 (`arXiv:2011.01674v2`; DOI: `10.48550/arXiv.2011.01674`; submitted 2020-11-03, revised 2021-03-05); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

Every compiled mathematical definition, assumption, lemma, theorem, and remark across Sections 2–5
of `OLPDG.tex` (`arXiv:2011.01674v2`) is formalized and proved with zero `sorry`s under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and zero custom axioms.

- Two repairable discrepancies in the literal statements of Theorem 3.2 (discrete-time global
  `argmin` without convexity and insufficient constraint qualification in Assumption 2.1(2)) and
  Theorem 3.3 (first-order `v`-complementarity vs. global attainment of the minimized Lagrangian)
  are documented in [Formalization Notes](#formalization-notes) with formal counterexamples and sharp repaired theorems
  in `Papers/arxiv_2011_01674/OptimalControl.lean`.
- Section 5 formalizes the full parametric $N$-user, $S$-resource smart-grid model with battery
  storage, its exact reduction to the linear-quadratic game `NZDG1`, verification of Theorem 4.2's
  potential conditions, and the explicit assembled `OCP1` matrices. The numerical PATH solver plots
  (Figures 2–3) and prose Conclusions (Section 6) are empirical/discussion sections with no
  additional theorem claims.

## Module Map

All declarations live inside `namespace Papers.arxiv_2011_01674` under `Papers/arxiv_2011_01674/`:

| Module | Paper Sections / Results | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | Sec. 2–3: `NZDG`, Assumption 2.1, Def. 2.2 (NE), `OCP`, Def. 3.1 (OLPDG), eqs. (1)–(7) | `NZDG`, `NZDG.IsOpenLoopNashEquilibrium`, `NZDG.Assumption21`, `NZDG.PotentialCosts`, `NZDG.IsOCPOptimal`, `NZDG.IsOLPDGWith`, `NZDG.IsOLPDG`, `NZDG.instLagrangian`, `NZDG.termLagrangian`, `NZDG.SatisfiesOCPKKT`, `NZDG.SatisfiesOCPMinCond` |
| `OptimalControl.lean` | Sec. 3: Theorems 3.2 and 3.3 (counterexamples & sharp repairs) | `NZDG.HasStageMFCQ`, `theorem_3_2_counterexample_global_argmin`, `theorem_3_2_counterexample_no_kkt`, `theorem_3_2_kkt_necessary`, `theorem_3_2_argmin_necessary`, `theorem_3_2_exists_argmin_of_convex`, `theorem_3_3_counterexample`, `theorem_3_3_arrow_sufficient`, `theorem_3_3_arrow_sufficient_of_convex_v` |
| `PotentialStructure.lean` | Sec. 3.1–3.2: Assumption 3.5, Lemma 3.6, Theorem 3.8, Remark 3.10, Lemma 3.11, Theorem 3.13, Remark 3.14 | `NZDG.Assumption35`, `NZDG.lemma_3_6_difference_condition`, `NZDG.remark_3_10_common_multiplier_kkt`, `NZDG.theorem_3_8_verification`, `IsSymmetricJacobianOn`, `lineIntegralPotential`, `lemma_3_11_conservative_iff_symmetric`, `lemma_3_11_path_integral`, `lemma_3_11_piecewise_path_integral`, `NZDG.SatisfiesPotentialSymmetry`, `NZDG.theorem_3_13_construction`, `NZDG.remark_3_14_const_shift` |
| `LQGame.lean` | Sec. 4–4.1: `NZDG1`, `OCP1`, Assumption 4.1, Theorem 4.2, Remark 4.4, transition matrices, `pLCP(x₀)` & `LCP(x₀)` | `LQGameData`, `LQOCPData`, `LQGameData.Assumption41`, `LQGameData.SatisfiesPotentialCond`, `theorem_4_2_line_integral_stage`, `theorem_4_2_line_integral_term`, `theorem_4_2_lq_restrictions`, `SatisfiesLQTPBVP`, `SatisfiesLQKKT`, `satisfiesLQKKT_iff_satisfiesOCPKKT`, `AffineRiccatiData`, `remark_4_4_tpbvp_solution`, `remark_4_4_tpbvp_unique`, `betaSeq_eq_sum_psi`, `affineStateTraj_eq_sum_phi`, `lcp_and_plcp0_iff_lq_kkt` |
| `LQSufficiency.lean` | Sec. 4.1: Value-function completion of square, Lemma 4.6, Lemma 4.7, Theorem 4.8, joint non-vacuity witness | `SymmetricRiccatiData`, `value_function_completion_of_square`, `lemma_4_6_nc_to_sc`, `hessianMat`, `lq_obj_eq_quadratic_hessian`, `lemma_4_7_strictConvex_of_posDef`, `theorem_4_8_ocp_optimal`, `theorem_4_8_lcp_olne`, `theorem_4_8_nonvacuity_witness` |
| `SmartGrid.lean` | Sec. 5: Parametric smart-grid system with energy storage, reduction to `NZDG1`, `OCP1` | `SmartGridData`, `SmartGridData.toLQGameData`, `SmartGridData.sg_stateTraj_equiv`, `SmartGridData.sg_admissible_iff`, `SmartGridData.sg_playerObj_eq`, `SmartGridData.sg_satisfiesPotentialCond`, `SmartGridData.sg_is_olpdg`, `SmartGridData.potentialOCPData_R_posDef` |

## Upstream Libraries Used

- `Mathlib`: `EuclideanSpace`, `Matrix` (symmetry, nonsingular inverse, positive definiteness),
  Fréchet derivatives, gradients, `ContDiff`, convexity, interval integration.
- `TauCeti.Analysis.Calculus.DifferentialForm.Poincare`: Poincaré homotopy (`TauCeti.poincareHomotopy`,
  `StarConvex.extDeriv_poincareHomotopy`) for Lemma 3.11 (conservative vector fields).
- `PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker`: `Optimization.NonlinearProgram`
  and Farkas duality (`exists_nonneg_sum_smul_eq_of_forall_nonneg`) for Theorem 3.2.
- `PaperLib.Optimization.Complementarity.Basic`: `Complementarity.IsLCPSolution` for
  `pLCP(x₀)` and `LCP(x₀)` in Section 4.1.

## Formalization Notes

Source: Aathira Prasad and Puduru Viswanadha Reddy, *Open-loop potential difference games with
inequality constraints*, `arXiv:2011.01674v2` (`OLPDG.tex`).

All counterexample and repaired theorems below are proved in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 3.2 (`th:Necessary Cond`, `OLPDG.tex:220-237`)

The compiled statement of Theorem 3.2 asserts that under Assumption 2.1 (`OLPDG.tex:165-178`),
every optimal admissible pair $(\tilde{\mathbf{u}}^*, \tilde{\mathbf{v}}^*)$ of `OCP` admits
co-states $\{\lambda_k^*\}$ and multipliers $\{\mu_k^*\}$ satisfying conditions (7a)–(7f),
including the global minimization condition
$\mathbf{u}_k^* = \arg\min_{\mathbf{u}_k \in \mathbf{U}_k} \mathcal{L}_k(x_k^*, \mathbf{u}_k, \mathbf{v}_k^*, \lambda_{k+1}^*, \mu_k^*)$
in (7a) (`OLPDG.tex:226`) and the complementarity conditions (7e)–(7f) (`OLPDG.tex:230-231`).
Two separate hypotheses are missing from the literal statement:

1. **Discrete-time global $\arg\min$ failure without convexity in $\mathbf{u}_k$**:
   In discrete time, the global minimization condition (7a) can fail even for a smooth,
   separable, linearly-driven one-stage problem satisfying all four parts of Assumption 2.1 when
   the instantaneous Lagrangian $\mathcal{L}_k$ is nonconvex in $\mathbf{u}_k$.
   - Counterexample: `Papers.arxiv_2011_01674.theorem_3_2_counterexample_global_argmin`
     ($N = K = n = r = m_0 = s_0 = 1$, $x_1 = u_0$, $h_k(x, v) = 1 - v$,
     $P_0(x, u, v) = -u^2 + u^4$, $P_1(x, v) = 2x^2$, where $(u^*, v^*) = (0, 0)$ is globally
     optimal for `OCP` since $J(u, v) = u^2 + u^4 \ge 0$, yet $\lambda_1^* = 0$ forces
     $\mathcal{L}_0(0, \tfrac{1}{2}, 0, 0, \mu_0) < \mathcal{L}_0(0, 0, 0, 0, \mu_0)$).

2. **Insufficient constraint qualification in Assumption 2.1(2)**:
   Full row rank of $\partial h_k / \partial v_k^i$ (`OLPDG.tex:170`) does not guarantee joint
   constraint qualification with the active nonnegativity constraints $\mathbf{v}_k \ge 0$, so
   KKT multipliers $(\lambda^*, \mu^*)$ satisfying (7b)–(7f) need not exist.
   - Counterexample: `Papers.arxiv_2011_01674.theorem_3_2_counterexample_no_kkt`
     ($N = K = n = r = m_0 = 1$, $s_0 = 2$, $f_0 = 0$, $h_k(x, (v_1, v_2)) = -v_1 - v_2^2$,
     $P_0 = P_1 = -v_2$, where $\partial h_k / \partial v_k$ is surjective everywhere and
     $V_k^0 = \{(0, 0)\}$ is nonempty, convex, and bounded, yet
     $\nabla_v \mathcal{L}_k(0) = (\mu_k, -1)$ violates (7f) for every $\mu_k \in \mathbb{R}$).

**Sharp repairs formalized**:
- `Papers.arxiv_2011_01674.theorem_3_2_kkt_necessary`: proves first-order KKT necessity
  (`NZDG.SatisfiesOCPKKT`, eqs. (7b)–(7f) with $\nabla_{\mathbf{u}_k} \mathcal{L}_k = 0$) under
  Assumption 2.1, interiority $\mathbf{u}_k^* \in \operatorname{int}(\mathbf{U}_k)$, and
  stagewise Mangasarian–Fromovitz constraint qualification (`NZDG.HasStageMFCQ`) on
  $(h_k(x_k^*, \cdot) \ge 0, \mathbf{v}_k \ge 0)$ at $\mathbf{v}_k^*$.
- `Papers.arxiv_2011_01674.theorem_3_2_argmin_necessary` and
  `Papers.arxiv_2011_01674.theorem_3_2_exists_argmin_of_convex`: recover the global $\arg\min$
  condition (7a) (`NZDG.SatisfiesOCPMinCond`) when $\mathbf{u}_k \mapsto \mathcal{L}_k$ is convex
  on convex $\mathbf{U}_k$.

All downstream results in Sections 3.1, 3.2, 4, and 5 remain completely valid (Theorem 3.8 follows
directly from Lemma 3.6, and the LQ necessity-to-sufficiency chain in Section 4.1 uses the
first-order KKT equations (35)).

### 2. Theorem 3.3 (`thm:suff1`, `OLPDG.tex:240-283`)

The compiled statement of Theorem 3.3 assumes that $(\tilde{\mathbf{u}}^*, \tilde{\mathbf{v}}^*)$
satisfies (7a)–(7f), that $\mathcal{L}_k$ and $\mathcal{L}_K$ admit minima $\mathcal{L}_k^*$ and
$\mathcal{L}_K^*$, and that $\mathcal{L}_k^*$ and $\mathcal{L}_K^*$ are convex in the state
variable. However, step (8) of the proof (`OLPDG.tex:255`) replaces
$\mathcal{L}_k(x_k^*, \mathbf{u}_k^*, \mathbf{v}_k^*, \lambda_{k+1}^*, \mu_k^*)$ by
$\mathcal{L}_k^*(x_k^*, \lambda_{k+1}^*, \mu_k^*)$, which requires $(\mathbf{u}_k^*, \mathbf{v}_k^*)$
to globally attain the minimum in both $\mathbf{u}_k$ and $\mathbf{v}_k$; the first-order
complementarity condition (7f) in $\mathbf{v}_k$ does not guarantee global minimization in
$\mathbf{v}_k$.

- Counterexample: `Papers.arxiv_2011_01674.theorem_3_3_counterexample`
  ($N = K = n = r = m_0 = s_0 = 1$, $f_0 = 0$, $h_k(x, v) = 2 - v$,
  $P_0(x, u, v) = v - 3v^2 + v^3$, $P_1 = 0$, where $(u^*, v^*) = (0, 0)$ and
  $(\lambda^*, \mu^*) = (0, 0)$ satisfy Assumption 2.1, eqs. (7a)–(7f), and existence/convexity
  of minimized Lagrangians $\mathcal{L}_k^*, \mathcal{L}_K^*$, yet $v_0 = 2$ is admissible with
  strictly lower cost $J = -2 < 0$).

**Sharp repairs formalized**:
- `Papers.arxiv_2011_01674.theorem_3_3_arrow_sufficient`: proves global optimality of
  $(\tilde{\mathbf{u}}^*, \tilde{\mathbf{v}}^*)$ for `OCP` when $(\mathbf{u}_k^*, \mathbf{v}_k^*)$
  attains the convex minimized Lagrangian $\mathcal{L}_k^*(x_k^*, \lambda_{k+1}^*, \mu_k^*)$ over
  $\mathbf{U}_k \times \mathbb{R}_{\ge 0}^s$ and $\mathbf{v}_K^*$ attains the convex minimized
  terminal Lagrangian $\mathcal{L}_K^*(x_K^*, \mu_K^*)$ over $\mathbb{R}_{\ge 0}^s$ (without
  requiring differentiability of $\mathcal{L}_k^*$ or $\mathcal{L}_K^*$).
- `Papers.arxiv_2011_01674.theorem_3_3_arrow_sufficient_of_convex_v`: derives this attainment
  and global optimality directly from eqs. (7a)–(7f) whenever $P_k$ is separable in
  $(\mathbf{u}_k, \mathbf{v}_k)$ at $x_k^*$ and $\mathcal{L}_k, \mathcal{L}_K$ are convex in
  $\mathbf{v}$ on $\mathbb{R}_{\ge 0}^s$.

### 3. Control Admissibility Guard in Theorem 4.8 (`thm:LCPOLNE`, `OLPDG.tex:980-1023`)

In `Papers.arxiv_2011_01674.theorem_4_8_ocp_optimal` and
`Papers.arxiv_2011_01674.theorem_4_8_lcp_olne` (`LQSufficiency.lean`), we include the explicit
control-admissibility hypothesis
`huStar_adm : ∀ k : Fin K, affineControl D vStar muStar k ∈ G.toNZDG.jointU k`
(alongside the standing `SatisfiesPotentialCond` from Theorem 4.2 and `SymmetricRiccatiData` used
to define the Hessian $\mathbf{H}$ in Section 4.1).

The complementarity systems $\mathrm{pLCP}(x_0)$ and $\mathrm{LCP}(x_0)$ encode the unconstrained
first-order stationarity equation $R_k \mathbf{u}_k^* + \mathbf{B}_k' \lambda_{k+1}^* = 0$
(eq. (35a)) together with the $\mathbf{v}_k$ and inequality constraints, without enforcing
membership in $\mathbf{U}_k = \prod_i U_k^i$. When $U_k^i = \mathbb{R}^{m_i}$, `huStar_adm` holds
automatically; when $U_k^i$ is a bounded subset of $\mathbb{R}^{m_i}$ (as in Assumption 4.1 and
`OLPDG.tex:989`), the induced affine control
$\mathbf{u}_k^* = -R_k^{-1} \mathbf{B}_k' (H_{k+1} x_{k+1}^* + \beta_{k+1})$ can lie outside
$\mathbf{U}_k$ and thus fail to be admissible for `OCP1` or `NZDG1`. Adding `huStar_adm` makes
the admissibility of the induced equilibrium explicit and exact.

### 4. Minor Formula Typos in Section 4.1 (`OLPDG.tex:854, 872, 930, 936, 950, 1001`)

During formalization of Section 4.1, minor notational typos in intermediate formulas were
corrected to make the stated identities and dimensions exact:
- `OLPDG.tex:854` (eq. (45)): the factor $\tfrac{1}{2}$ applies only to $x_k' Q_k x_k$, not to
  the linear term $(p_k + L_k \mathbf{v}_k^* - M_k' \mu_k^*)' x_k$.
- `OLPDG.tex:872` (eq. (46c)): the constant recursion for $w_k$ requires the factor $\tfrac{1}{2}$
  in $w_k = w_{k+1} - \tfrac{1}{2} e_{k+1}' \mathbf{B}_k T_k^{-1} \mathbf{B}_k' e_{k+1}$ for the
  value-function completion-of-square identity (47) (`value_function_completion_of_square`) to hold.
- `OLPDG.tex:930` (eq. (49)): $\Upsilon_k^\tau = \mathbf{B}_\tau' E_{\tau+1} A_\tau \cdots A_{k+1}$
  requires the transpose on $\mathbf{B}_\tau$ for matrix dimensions to match
  $(\Upsilon_k^\tau)' T_\tau^{-1} \Upsilon_k^\tau$.
- `OLPDG.tex:936` (eq. (50)): with $\mathbf{C}$ of dimension $Km \times (K+1)s$ as defined in
  `OLPDG.tex:942-946`, the symmetric block Hessian is
  $\mathbf{H} = \begin{bmatrix} \mathbf{Y} & \mathbf{C} \\ \mathbf{C}' & \mathbf{D} \end{bmatrix}$.
- `OLPDG.tex:950, 965`: the lower-block index label $[Y]_{lk}$ corresponds to the $(k, l)$ block
  for $l < k$ (harmless by symmetry $[Y]_{kl} = [Y]_{lk}'$).
- `OLPDG.tex:1001` (eq. (52a)): the final sum over $M_{\tau+1}'(\mu_{\tau+1} - \mu_{\tau+1}^*)$
  omits the leading factor $(A_\tau A_{\tau-1} \cdots A_{k+1} \mathbf{B}_k)'$ (avoided in
  `theorem_4_8_ocp_optimal`, which proves optimality directly from the value-function completion
  of the square and Lemma 4.6).
