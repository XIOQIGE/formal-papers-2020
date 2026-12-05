# Learning Maximally Monotone Operators for Image Recovery (`arXiv:2012.13247v2`)

Lean 4 formalization of `arXiv:2012.13247v2` (*Learning Maximally Monotone Operators for Image
Recovery* by Jean-Christophe Pesquet, Audrey Repetti, Matthieu Terris, and Yves Wiaux).

## Formalization Notes

The notes below record two mathematical discrepancies identified while formalizing
**Jean-Christophe Pesquet, Audrey Repetti, Matthieu Terris, and Yves Wiaux**, *"Learning Maximally
Monotone Operators for Image Recovery"* (`arXiv:2012.13247v2`, submitted 2020-12-24, revised
2021-04-21, `main.tex`). Each entry cites the exact compiled-source location in
`arXiv:2012.13247v2`, describes the mathematical issue, references compiling Lean counterexamples
satisfying all standing and local assumptions of the paper, and gives the amended statement
formalized in Lean.

---

### 1. Inverse-Resolvent Formula in Proposition 2.1 (Eq. (2.2))

- **Source location (`arXiv:2012.13247v2`)**:
  - Section 2.1, Proposition 2.1, Eq. (2.2) (`main.tex`, lines 161–163); the same display also
    appears in Section 2.4 (Theorem 2.16, `main.tex`, line 398; proof, line 469; Corollary 2.17
    proof, line 497).
- **Note**:
  Proposition 2.1 defines the resolvent of $A$ in Eq. (2.1) as
  \[
    J_A(x) = (\mathrm{Id} + A)^{-1}(x) = \frac{x + Q(x)}{2},
  \]
  and then writes Eq. (2.2) as
  \[
    A = 2(\mathrm{Id} + Q)^{-1} - \mathrm{Id}.
  \]
  Inverting $J_A = \frac{1}{2}(\mathrm{Id} + Q)$ in $(\mathrm{Id} + A) = J_A^{-1}$ requires placing
  the factor $2$ on the input of $(\mathrm{Id} + Q)^{-1}$ (namely $y = J_A^{-1}(x) \iff x =
  \frac{1}{2}(y + Q(y)) \iff y + Q(y) = 2x$), rather than scaling the output of
  $(\mathrm{Id} + Q)^{-1}$ by $2$. That is, the true inverse relation is
  \[
    A(x) = J_A^{-1}(x) - x = \left(\frac{\mathrm{Id} + Q}{2}\right)^{-1}(x) - x
    = (\mathrm{Id} + Q)^{-1}(2x) - x.
  \]
  In general, $(\mathrm{Id} + Q)^{-1}(2x) - x$ and $2(\mathrm{Id} + Q)^{-1}(x) - x$ differ when
  $Q$ is not positively $1$-homogeneous (for example, the constant $1$-Lipschitz operator
  $Q(x) = 1$ yields $A(x) = \{x - 1\}$ versus $2(\mathrm{Id} + Q)^{-1}(x) - x = \{x - 2\}$),
  whereas the two expressions coincide identically for linear or positively $1$-homogeneous
  operators such as $Q = \mathrm{Id} \neq 0$ or $Q = 0$. The alternative parenthesization
  $2\bigl((\mathrm{Id} + Q)^{-1}(x) - x\bigr)$ also differs from $A$ in general (already at
  $Q = 0$, where $2\bigl((\mathrm{Id} + Q)^{-1}(x) - x\bigr) = \{0\}$ differs from $A(x) = \{x\}$,
  as well as at $Q(x) = 1$, where $2\bigl((\mathrm{Id} + Q)^{-1}(0) - 0\bigr) = \{-2\} \neq \{-1\}
  = A(0)$). (In contrast, the paper's statement in Section 3.1, Proposition 3.1 writes
  $\widetilde{A} = \widetilde{J}^{-1} - \mathrm{Id}$ correctly.)
- **Lean counterexample**:
  `Papers.arxiv_2012_13247.proposition_2_1_eq22_counterexample` in
  `Papers/arxiv_2012_13247/MaximallyMonotoneNN.lean` verifies on $H = \mathbb{R}$ with the
  $1$-Lipschitz constant operator $Q(x) = 1$ (so $J_A(x) = \frac{x + 1}{2}$ and
  $A(x) = \{x - 1\}$) that $-1 \in A(0)$, whereas:
  - `literalEq22Op Q 0` ($2(\mathrm{Id} + Q)^{-1}(0) - 0 = \{-2\}$) does not contain $-1$; and
  - `altEq22Op Q 0` ($2((\mathrm{Id} + Q)^{-1}(0) - 0) = \{-2\}$) does not contain $-1$.
- **Formalized statement**:
  `Papers.arxiv_2012_13247.opFromNonexpansive Q` defines
  $\bigl(\frac{\mathrm{Id} + Q}{2}\bigr)^{-1} - \mathrm{Id}$, which `proposition_2_1`,
  `isMaximalMonotone_opFromNonexpansive`, and `resolvent_opFromNonexpansive` prove to be
  maximally monotone with unit resolvent $J_A(x) = \frac{1}{2}(x + Q(x))$ for every $1$-Lipschitz
  operator $Q$ on any real Hilbert space. The same repaired operator $A_\varepsilon =
  \bigl(\frac{\mathrm{Id} + Q_\varepsilon}{2}\bigr)^{-1} - \mathrm{Id}$ is used in
  `theorem_2_16`, `corollary_2_17`, and `proposition_3_1`.

---

### 2. Raw Unclipped Jacobian Limit and Constraint Feasibility in Exterior Penalty Training (Section 3.2, Eqs. (3.9)–(3.10))

- **Source location (`arXiv:2012.13247v2`)**:
  - Section 3.2, Eqs. (3.9)–(3.10) and the ensuing convergence statement (`main.tex`, lines
    614–635).
- **Note**:
  For the penalized training problem
  \[
    \min_\theta \sum_{\ell=1}^L \Phi_\ell(\theta), \qquad
    \Phi_\ell(\theta) = \|\widetilde{J}_\theta(y_\ell) - \overline{x}_\ell\|^2
      + \lambda \max\bigl\{\|\mathrm{D}Q_\theta(\widetilde{x}_\ell)\|^2, 1 - \varepsilon\bigr\},
  \]
  with $\lambda > 0$ and $\varepsilon \in (0, 1)$, the text states that if $\widehat{\theta}_\lambda$
  is a global minimizer for $\lambda > 0$, then
  \[
    \lim_{\lambda \to +\infty} \|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\|^2
    \le 1 - \varepsilon,
  \]
  and hence $\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\| \le 1$ for
  $\lambda \ge \overline{\lambda}$. Two qualifications are needed:
  1. Because the penalty term is clipped below at $1 - \varepsilon$, all parameters satisfying
     $\|\mathrm{D}Q_\theta(\widetilde{x}_\ell)\|^2 \le 1 - \varepsilon$ incur the identical penalty
     $\lambda(1 - \varepsilon)$. When multiple parameters inside that feasible sublevel set also
     achieve the minimal data-fidelity loss (in particular zero data-fidelity loss), different
     global minimizers $\widehat{\theta}_\lambda$ for arbitrarily large $\lambda$ can have distinct
     Jacobian norms in $[0, \sqrt{1 - \varepsilon}]$, so the raw sequence
     $\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\|^2$ need not admit a limit as
     $\lambda \to +\infty$ (even though its $\limsup$ is $\le 1 - \varepsilon$, the clipped penalty
     $\max\{\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\|^2, 1 - \varepsilon\}$
     converges to $1 - \varepsilon$, and the finite-threshold bound
     $\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\| \le 1$ for all
     $\lambda \ge \overline{\lambda}$ holds).
  2. As in standard exterior penalty theory (Luenberger & Ye, Section 13.1), nonemptiness of the
     feasible set ($\exists \theta_0 \in \mathbb{R}^P$ such that
     $\|\mathrm{D}Q_{\theta_0}(\widetilde{x}_\ell)\|^2 \le 1 - \varepsilon$ for all $\ell$) is
     required so that the parameterized network family can achieve Jacobian norm squared at most
     $1 - \varepsilon$.
- **Lean counterexamples**:
  - `Papers.arxiv_2012_13247.exterior_penalty_raw_limit_counterexample` in
    `Papers/arxiv_2012_13247/JacobianPenaltyTraining.lean` constructs an explicit differentiable
    $1$-layer affine `FeedforwardNet` family $Q_\theta(x) = \theta_0(x - 1) - 1$ on
    $H = \mathbb{R}^1$ with $P = L = 1$, $\overline{x}_0 = 0$, $y_0 = 1 \neq \overline{x}_0$,
    $\varrho_0 = 1/2 \in (0, 1)$, and $\varepsilon = 1/2 \in (0, 1)$. Feasibility holds at
    $\theta_0 = 0$ with zero data-fidelity loss, and choosing $\widehat{\theta}_\lambda = 0$ when
    $\lfloor \max(\lambda, 0) \rfloor$ is even and $\widehat{\theta}_\lambda = \sqrt{1/2}$ when it
    is odd yields global minimizers for all $\lambda > 0$ whose unclipped Jacobian norm squared
    alternates between $0$ and $1/2$, admitting no limit as $\lambda \to +\infty$.
  - `Papers.arxiv_2012_13247.exterior_penalty_infeasible_counterexample` in
    `Papers/arxiv_2012_13247/JacobianPenaltyTraining.lean` constructs an explicit differentiable
    $1$-layer `FeedforwardNet` family $Q_\theta(x) = 2x + \theta$ on $H = \mathbb{R}^1$ where
    global minimizers exist for every $\lambda > 0$ yet
    $\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_0)\| = 2 > 1$ for all $\lambda$.
- **Formalized statement**:
  `Papers.arxiv_2012_13247.exterior_penalty_convergence` proves under feasibility of
  $\|\mathrm{D}Q_{\theta_0}(\widetilde{x}_\ell)\|^2 \le 1 - \varepsilon$ and global minimality of
  $\widehat{\theta}_\lambda$ ($\lambda > 0$) that:
  1. the clipped penalty converges:
     $\lim_{\lambda \to +\infty} \max\{\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\|^2, 1 - \varepsilon\} = 1 - \varepsilon$;
  2. the unclipped Jacobian norm squared is eventually bounded above and cobounded below at
     $+\infty$, and its limit superior satisfies
     $\limsup_{\lambda \to +\infty} \|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\|^2 \le 1 - \varepsilon$; and
  3. there exists a finite threshold $\overline{\lambda} > 0$ such that
     $\|\mathrm{D}Q_{\widehat{\theta}_\lambda}(\widetilde{x}_\ell)\| \le 1$ for all
     $\lambda \ge \overline{\lambda}$ and all $\ell$.

## Source & Attribution

- **Title**: *Learning Maximally Monotone Operators for Image Recovery*
- **Author(s)**: Jean-Christophe Pesquet, Audrey Repetti, Matthieu Terris, Yves Wiaux
- **Copyright**: Copyright © 2020 Jean-Christophe Pesquet, Audrey Repetti, Matthieu Terris, Yves
  Wiaux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.13247 (`arXiv:2012.13247v2`, submitted 2020-12-24,
  revised 2021-04-21); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2012_13247.lean`,
  `Papers/arxiv_2012_13247/*.lean`) and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable mathematical definition, lemma, proposition, theorem, and corollary in
`main.tex` (Sections 1–3, Section 4.2 residual-ratio monotonicity,
and Appendices A–B) is formalized **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero unproven conjecture
hypotheses:

- **Maximally monotone operators & nonexpansive feedforward networks (Sections 1, 2.1–2.3,
  Appendix A)**: Minty's graph characterization, the resolvent-nonexpansive bijection
  $J_A = \frac{\mathrm{Id} + Q}{2}$ and $A = \bigl(\frac{\mathrm{Id} + Q}{2}\bigr)^{-1} -
  \mathrm{Id}$, Hilbert-space feedforward neural networks (`NeuralNetwork.HilbertNN`), the three
  nonexpansiveness criteria in Proposition A.1, and stationary maximally monotone operators on
  finite Hilbert products $\mathcal{H} = \mathcal{H}_1 \times \cdots \times \mathcal{H}_K$.
- **Catalog of stationary MMOs (Examples 2.7–2.11, Appendix B)**: unitary conjugation of product
  MMOs, separable convex potentials precomposed with orthogonal matrices, monotone bounded affine
  operators ($B + B^* \ge 0$, skew-adjoint, or cocoercive), relational inversion $A^{-1}$, and
  nonzero scalar rescaling $\rho A(\cdot / \rho)$.
- **Universal approximation of stationary MMOs (Section 2.4)**: closure of scalar nonexpansive
  networks under pointwise $\min$ and $\max$ via block-$2$ sorting (`NeuralNetwork.groupSort2`),
  the Lipschitz lattice Stone–Weierstrass theorem (`NeuralNetwork.dense_of_isFunctionLattice_of_twoPoint`),
  universal approximation of $1$-Lipschitz scalar functions on normed spaces and subspaces under
  arbitrary norms, compact-set resolvent and graph approximation for arbitrary stationary MMOs on
  $\mathbb{R}^K$ and convex combinations of stationary MMOs, embedding into `FeedforwardNet`, plus
  necessity of firm nonexpansiveness.
- **Plug-and-play forward-backward convergence & unfolded networks (Section 3.1)**: constructive
  proof of the Baillon–Haddad theorem, weak Hilbert-space convergence of PnP-FB via
  Krasnosel'skii–Mann / strongly quasi-nonexpansive iteration (`proposition_3_1`,
  `proposition_3_1_feedforwardNet`), stepsize dependence of the limit set, unconditional
  unique-zero convergence under strong monotonicity, strong convexity of $f$, or strictly
  contractive $Q = (1 + \delta)^{-1} \widetilde{Q}$, an explicit non-subdifferential $2$D rotation
  witness, nonexpansiveness of the unfolded $N$-step FB network, and properties of least-squares
  data fidelity.
- **Jacobian regularization, exterior penalty & residual ratio monotonicity (Sections 3.2 & 4.2)**:
  equivalence between global $1$-Lipschitzness and $\|\mathrm{D}Q(x)\| \le 1$, the repaired
  exterior penalty convergence and finite-threshold theorem (`exterior_penalty_convergence`),
  and monotonicity of the normalized iterate residual ratio $c_n = \|x_n - x_{n-1}\| / \|x_0\|$
  for PnP-FB (`antitone_norm_sub_succ`, `antitone_residualRatio`,
  `antitone_residualRatio_pnpForwardBackwardSeq`).

Sections 4.1–4.3 empirical components (PyTorch Adam training runs, DnCNN blur experiments,
BSD/Flickr PSNR/SSIM benchmark tables, and heuristic noise-scaling plots) and Appendix C (informal
power-iteration description referencing Golub–Van Loan) are numerical simulations / heuristics
rather than formal mathematical theorems. Source PDF/PNG figure files referenced by `main.tex`
(`drawings/*.pdf`, `exp_results/*.pdf`) are not included in the arXiv TeX source archive; no formal
mathematical definition or proof in Sections 1–3 depends on them beyond the textual definitions of
unfolded FB (Eq. (3.2)) and residual feedforward layers (Eq. (2.3)).

## Section-to-Module Mapping

| Paper Section / Appendix (`arXiv:2012.13247v2`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| General prerequisite: Hilbert-space feedforward NNs & nonexpansive criteria | `PaperLib.NumericalAnalysis.NeuralNetwork.Nonexpansive` | `NeuralNetwork.HilbertNNLayer`, `NeuralNetwork.HilbertNN`, `NeuralNetwork.IsNonexpansiveAveraged`, `lipschitzWith_one_of_prod_opNorm_le`, `lipschitzWith_one_of_separable_signDiag`, `lipschitzWith_one_of_nonneg_weights` |
| General prerequisite: block-2 sorting & Lipschitz Stone–Weierstrass | `PaperLib.NumericalAnalysis.NeuralNetwork.LipschitzUniversal` | `NeuralNetwork.groupSort2`, `NeuralNetwork.InBlockClosure`, `NeuralNetwork.IsAllowableActivationDict`, `NeuralNetwork.EuclidNN`, `NeuralNetwork.EuclidNN.toHilbertNN`, `NeuralNetwork.InNNClass`, `NeuralNetwork.InScalarNNClass`, `dense_of_isFunctionLattice_of_twoPoint`, `exists_inScalarNNClass_approx_compact` |
| Sections 1, 2.1–2.3, Appendix A (Eq. (1.4), Proposition 2.1, Model 2.2, Definition 2.5, Proposition 2.6, Proposition A.1) | `Papers.arxiv_2012_13247.MaximallyMonotoneNN` | `isMaximalMonotone_iff_forall_mem_iff`, `opFromNonexpansive`, `proposition_2_1`, `proposition_2_1_eq22_counterexample`, `FeedforwardNet`, `euclidWeightProd`, `proposition_A_1_i`, `proposition_A_1_ii`, `proposition_A_1_iii`, `IsStationaryMMO`, `IsStationaryMMO.isMaximalMonotone`, `isStationaryMMO_of_resolvent_range` |
| Examples 2.7–2.11, Appendix B | `Papers.arxiv_2012_13247.StationaryExamples` | `conjUnitaryOp`, `piLpProj`, `sum_piLpProj_adjoint_comp`, `example_2_7`, `example_2_7_linearIsometryEquiv`, `separablePotential`, `subdifferential_separablePotential_comp_matrixToEuclideanCLM`, `example_2_8`, `example_2_9`, `example_2_10`, `example_2_11`, `exists_nontrivial_example_2_7_orthogonal_witness` |
| Section 2.4 (Definition 2.12, Proposition 2.13, Corollary 2.14, Remark 2.15, Theorem 2.16, Corollary 2.17, Remark 2.18) | `Papers.arxiv_2012_13247.UniversalApproximation` | `isFunctionLattice_inScalarNNClass`, `proposition_2_13`, `corollary_2_14`, `corollary_2_14_submodule`, `remark_2_15`, `remark_2_15_submodule`, `FeedforwardNet.ofEuclidNN`, `graph_approx_of_resolvent_approx`, `theorem_2_16`, `theorem_2_16_i`, `theorem_2_16_ii`, `isFirmlyNonexpansive_convexComb_resolvent`, `corollary_2_17`, `corollary_2_17_of_resolvent_eq`, `remark_2_18`, `not_approx_nonexpansive_of_expansive` |
| Section 3.1 (Eqs. (3.1)–(3.4), Proposition 3.1, Remark 3.2, unfolded FB) | `Papers.arxiv_2012_13247.ForwardBackwardPnP` | `pnpForwardBackwardSeq`, `isCocoercive_inv_of_convexOn_hasLipschitzGrad`, `isAveraged_sub_smul_grad`, `proposition_3_1`, `proposition_3_1_feedforwardNet`, `remark_3_2_i`, `remark_3_2_ii_stronglyMonotone`, `remark_3_2_ii_strongConvex`, `remark_3_2_ii_contractiveQ`, `remark_3_2_iii_not_subdifferential`, `unfoldedFB_lipschitzWith_one`, `lsDataFit`, `exists_nontrivial_proposition_3_1_witness` |
| Section 3.2 & Section 4.2 (Eqs. (3.7)–(3.10), Eq. (4.4)) | `Papers.arxiv_2012_13247.JacobianPenaltyTraining` | `lipschitzWith_one_iff_opNorm_fderiv_le_one`, `xTilde`, `penaltyLossEll`, `trainingPenaltyObjective`, `exterior_penalty_convergence`, `exterior_penalty_raw_limit_counterexample`, `exterior_penalty_infeasible_counterexample`, `residualRatio`, `antitone_norm_sub_succ`, `antitone_residualRatio`, `antitone_residualRatio_pnpForwardBackwardSeq` |
| Top-level paper export | `Papers.arxiv_2012_13247` | Re-exports all five paper modules |
