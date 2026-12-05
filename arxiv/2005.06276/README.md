# Byzantine-Robust Decentralized Stochastic Optimization over Static and Time-Varying Networks (`arXiv:2005.06276`)

## Formalization Notes

All line numbers and compiled equation/assumption numbers below refer to the compiled source `desto-journal-submitted-revised-1013-black.tex` (`arXiv:2005.06276`, updated 2020-12-17).

### Statement Discrepancy 1: Zero-Point Sign Symmetry in Static Theorems 2 and 3

- **Compiled location**: Section 2.1 (line 338), Theorem 2 (lines 519–538), Theorem 3 (lines 542–555), and Appendix B Step 2 (Eq. (B.14), lines 955–958).
- **Note**: In Section 2.1 (line 338), the scalar subgradient map $\mathrm{sign}(\beta)$ is specified as $1$ for $\beta > 0$, $-1$ for $\beta < 0$, and *an arbitrary value within $[-1, 1]$ when $\beta = 0$*, with no consistency restriction across opposite orientations $(i, j)$ and $(j, i)$ of an undirected regular edge. However, Appendix B Step 2 (Eq. (B.14), lines 955–958) uses convexity of the total-variation penalty $I_p(x) = \frac{\lambda}{2} \sum_{i \in \mathcal{R}} \sum_{j \in \mathcal{R}_i} \|x_i - x_j\|_1$ to claim
  $$\langle \partial_x I_p(x^k) - \partial_x I_p(x^*),\, x^k - x^* \rangle = \sum_{i \in \mathcal{R}} \left\langle \lambda \sum_{j \in \mathcal{R}_i} \mathrm{sign}(x_i^k - x_j^k) - \lambda \sum_{j \in \mathcal{R}_i} s_{ij},\, x_i^k - x_i^* \right\rangle \ge 0.$$
  While the optimality condition at $x^*$ (Appendix B, line 856) explicitly sets $s_{ji} = -s_{ij}$, an unconstrained choice of $\mathrm{sign}(0) \in [-1, 1]$ at $x_i^k = x_j^k$ (for instance $\mathrm{sign}(0) = 1$ applied identically to both $x_i^k - x_j^k$ and $x_j^k - x_i^k$) yields a vector outside $\partial_x I_p(x^k)$ and violates Eq. (B.14), Eq. (11), and Eq. (12).
- **Formal counterexample (`Papers/arxiv_2005_06276/Witnesses.lean`)**:
  Consider the Byzantine-free ($\mathcal{B} = \emptyset$), connected 2-agent complete graph `erratumG = ⊤` (`p = 1`, $\lambda = 1$) with deterministic local quadratic costs $F(x, ()) = \frac{1}{2}\|x\|^2$ and $f_0 = 0$ ($u_i = L_i = 1$, $\delta_i = 0$, $\tilde{x}^* = 0$, $x^* = (0, 0)$, $\lambda_0 = 0 \le 1$), step-size parameters $\eta = 1/2$ and $\overline{\alpha} = 4$, constant consensus initialization $x^0 = (-1, -1)$, and $\mathrm{sign}(0) = 1$ on both directed evaluations (`sReg k ω i j = (1)`). All standing hypotheses of Theorems 1–3 hold, yet the regular penalty terms equal $+1$ at every agent, canceling the local gradient $-1$ so $x^k = (-1, -1)$ for all $k$:
  - `erratum1_step2_monotonicity_fails` proves that the Appendix B Step 2 inner product Eq. (B.14) evaluates to `-2 < 0`.
  - `erratum1_theorem2_and_theorem3_fail` proves that both Theorem 2's sublinear bound Eq. (11) and Theorem 3's large-$\lambda$ bound Eq. (12) fail for every threshold $k_0 \in \mathbb{N}$ (since $\mathbb{E}\|x^{k+1} - x^*\|^2 = 2$ and $\Delta_2 = 0$, whereas $\Delta_1 / (k + 1) \to 0$).
- **Resolution in the formalization (`StaticConvergence.lean`, `Defs.lean`)**:
  - `theorem2_static_convergence`, `theorem2_static_convergence_det_init`, `theorem3_static_large_lambda`, and `theorem3_static_small_lambda` include the edge-antisymmetry hypothesis `hsReg_anti : ∀ k ω i j, G.Adj i.1 j.1 → sReg k ω j i = -sReg k ω i j`, under which Step 2 monotonicity (`static_tv_subgrad_monotonicity`) and Theorems 2–3 hold in full generality.
  - `theorem2_static_convergence_oddSign` eliminates `hsReg` and `hsReg_anti` altogether by using the canonical odd sign subgradient `oddSignVec` (with `Real.sign 0 = 0`).
  - Note that the time-varying analysis in Appendix E (Theorems 5 and 6) bounds the regular TV penalty term directly via Young's/Cauchy–Schwarz inequality (Eq. (E.6)) rather than TV subgradient monotonicity, so `theorem5_timeVarying_convergence` and `theorem6_timeVarying_*` hold without requiring edge-antisymmetry on instantaneous regular sign subgradients.

## Source & Attribution

- **Title**: *Byzantine-Robust Decentralized Stochastic Optimization over Static and Time-Varying Networks*
- **Author(s)**: Jie Peng, Weiyu Li, Qing Ling
- **Copyright**: Copyright © 2020 Jie Peng, Weiyu Li, Qing Ling (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.06276 (`arXiv:2005.06276`, updated 2020-12-17); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all theoretical definitions, remarks, theorems, and proofs from `desto-journal-submitted-revised-1013-black.tex` (`arXiv:2005.06276`, Sections 2–3 and Appendices A–F) completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized theorems:

- **Consensus and Subgradient Optimality** (`Consensus.lean`): equivalence of the decentralized Byzantine-free objective (Eq. (1)), consensus-constrained formulations (Eq. (2), Eq. (6)), and $\ell_1$-total-variation penalized problems (Eq. (3), Eq. (7)); Hahn–Banach subgradient optimality conditions (Eq. (A.1), Eq. (B.3), Eq. (D.1)); spectral range and minimum-norm inverse bounds for weighted oriented node-edge incidence matrices; and Theorems 1 and 4 (`theorem1_static_consensus`, `theorem4_timeVarying_consensus`, `theorem4_timeVarying_consensus_ae`, plus the single-agent edge case `static_consensus_of_card_eq_one`).
- **Step-Size Schedules, Recurrence, and Empirical Graph Limits** (`Recurrence.lean`): unique threshold $k_0$, geometric and sublinear scalar recurrence bounds (Eqs. (B.17)–(B.23)), Fubini disintegration and $L^2$ propagation under sample independence, and Remark 1 (i)–(iii) (random, periodic, and quasi-periodic edge frequencies alongside general empirical graph convergence).
- **Static-Network Convergence** (`StaticConvergence.lean`): Theorem 2 (`theorem2_static_convergence`, `theorem2_static_convergence_det_init`, `theorem2_static_convergence_oddSign`) and Theorem 3 (`theorem3_static_large_lambda`, `theorem3_static_small_lambda`), explicitly incorporating the edge-antisymmetric regular sign-subgradient condition documented in `## Formalization Notes`.
- **Time-Varying-Network Convergence** (`TimeVaryingConvergence.lean`): Theorem 5 (`theorem5_timeVarying_convergence`, `theorem5_timeVarying_convergence_det_init`, `theorem5_timeVarying_convergence_ae`) and Theorem 6 (`theorem6_timeVarying_large_lambda`, `theorem6_timeVarying_small_lambda`, `theorem6_timeVarying_large_lambda_ae`, `theorem6_timeVarying_small_lambda_ae`), proved without requiring edge-antisymmetry on instantaneous regular sign subgradients (following Appendix E).
- **Counterexamples and Joint Non-Vacuity Witnesses** (`Witnesses.lean`): compiling disproofs showing how symmetric `sign(0) = 1` violates Appendix B Step 2 and Theorems 2–3, and joint 3-agent (`2` regular, `1` Byzantine), 2-dimensional, non-i.i.d. positive-variance stochastic optimization witnesses satisfying all assumptions and conclusions of Theorems 1–6 simultaneously.

Section 4 of the paper reports empirical MNIST softmax-regression experiments and figures, which lie outside the mathematical theorem scope.

## Module Map

All six formalization modules live inside `namespace Papers.arxiv_2005_06276`:

- `Papers/arxiv_2005_06276/Defs.lean` — Core graph, norm, sign-subgradient, objective, incidence-matrix, singular-value threshold, step-size, and empirical-graph-limit definitions (Eq. (1), Eq. (3), Eq. (7), Assumption 2).
- `Papers/arxiv_2005_06276/Recurrence.lean` — Step-size threshold properties, geometric/sublinear recurrence lemmas, Fubini/$L^2$ measurability propagation, and Remark 1 (i)–(iii).
- `Papers/arxiv_2005_06276/Consensus.lean` — Strong convexity/uniqueness, Hahn–Banach subgradient optimality, weighted incidence matrix SVD spectral theory, and Theorems 1 and 4.
- `Papers/arxiv_2005_06276/StaticConvergence.lean` — Static TV monotonicity (`static_tv_subgrad_monotonicity`), pointwise one-step descent, and Theorems 2 and 3.
- `Papers/arxiv_2005_06276/TimeVaryingConvergence.lean` — Time-varying pointwise one-step descent, fixed-realization and almost-sure Theorem 5, and Theorem 6 (large-$\lambda$ and small-$\lambda$ regimes).
- `Papers/arxiv_2005_06276/Witnesses.lean` — Note 1 counterexamples (`erratum1_step2_monotonicity_fails`, `erratum1_theorem2_and_theorem3_fail`) and joint non-vacuity witnesses (`joint_intended_domain_witness_static`, `joint_intended_domain_witness_timeVarying`).

## Source Correspondence

| Paper Item | Lean Declaration(s) |
|:--- |:--- |
| Static problem & penalized objective (Eq. (1), Eq. (3)) | `globalObj`, `staticPenalizedObj`, `isMinOn_globalObj_iff_consensus_static` |
| Static update & Algorithm 1 (Eq. (5)) | `stepSize`, `IsSignVec`, `oddSignVec`, `theorem2_static_convergence` |
| Time-varying empirical limit & average graph (Assumption 2, Eq. (7)) | `empEdgeFreq`, `liminfEdgeFreq`, `avgGraph`, `IsEmpiricalGraphLimit`, `weightedPenalizedObj` |
| Remark 1 (i)–(iii) | `remark1_random_edges`, `remark1_periodic_network`, `remark1_quasi_periodic_network`, `remark1_quasi_periodic_network_of_all_spans` |
| Theorem 1 | `theorem1_static_consensus`, `static_consensus_of_card_eq_one` |
| Theorem 2 (Eqs. (10)–(11)) | `theorem2_static_convergence`, `theorem2_static_convergence_det_init`, `theorem2_static_convergence_oddSign` |
| Theorem 3 (Eqs. (12)–(13)) | `theorem3_static_large_lambda`, `theorem3_static_small_lambda` |
| Theorem 4 | `theorem4_timeVarying_consensus`, `theorem4_timeVarying_consensus_ae` |
| Theorem 5 (Eqs. (14)–(15)) | `theorem5_timeVarying_convergence`, `theorem5_timeVarying_convergence_det_init`, `theorem5_timeVarying_convergence_ae` |
| Theorem 6 (Eqs. (16)–(17)) | `theorem6_timeVarying_large_lambda`, `theorem6_timeVarying_small_lambda`, `theorem6_timeVarying_large_lambda_ae`, `theorem6_timeVarying_small_lambda_ae` |
