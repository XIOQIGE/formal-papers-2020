# Formalization of `arXiv:2011.12048v1` — *Decaying positive global solutions of second order difference equations with mean curvature operator*

## Formalization Notes

The following notes record two minor statement discrepancies identified in the compiled LaTeX
source `main.tex` of Zuzana Došlá, Serena Matucci, and Pavel Řehák,
*Decaying positive global solutions of second order difference equations with mean curvature
operator* (`arXiv:2011.12048v1`, DOI `10.14232/ejqtde.2020.1.72`, lines 1–1098). Each note is
accompanied by a verified Lean 4 counterexample satisfying all standing and local assumptions of
the paper, together with the repaired Lean 4 statements.

### 1. Section 3, Lemma 5 (lines 452–465)

- **Source statement (`arXiv:2011.12048v1`, lines 452–465)**: Under the standing assumptions
  $r_k > 0$, $p_k \ge 0$ on $\mathbb{Z}_m$ and the summability hypotheses
  $\sum_{j=m}^\infty r_j^{-1} < \infty$ and $\sum_{j=m}^\infty p_j \sum_{i=j+1}^\infty r_i^{-1} < \infty$,
  Lemma 5 states that for every $d \neq 0$, Eq. (7) has an eventually positive,
  nonincreasing recessive solution $u$, tending to zero and satisfying
  $$\lim_{k \to \infty} \frac{u_k}{\sum_{j=k}^\infty r_j^{-1}} = d.$$
- **Note**: Because $r_j > 0$, the tail sum $\sum_{j=k}^\infty r_j^{-1}$ is strictly positive
  for every $k \ge m$. Consequently, for any eventually positive sequence $u$, the ratio
  $u_k / \sum_{j=k}^\infty r_j^{-1}$ is eventually strictly positive, so its limit as
  $k \to \infty$ must be $\ge 0$ and cannot equal $d$ when $d < 0$. Notice that line 468 of the
  paper's own proof writes $\lim_{k \to \infty} r_k \Delta u_k = -d < 0$, which corresponds to
  $d > 0$ rather than $d \neq 0$.
- **Lean counterexample**:
  - `Papers.arxiv_2011_12048.not_exists_eventually_pos_tendsto_div_tailInvSum_of_neg`
    (`Papers/arxiv_2011_12048/LinearSturm.lean`) shows that for any admissible $r$ and any $d < 0$,
    no eventually positive sequence $u$ can have limit $d$.
  - `Papers.arxiv_2011_12048.erratum_lemma5_neg_d_counterexample`
    (`Papers/arxiv_2011_12048/LinearSturm.lean`) instantiates this on $m = 1$, $r_k = 2^k > 0$,
    $p_k = 2^{-k} > 0$, and $d = -1 \neq 0$, verifying all standing and local hypotheses of Lemma 5.
- **Amended statements (`Papers/arxiv_2011_12048/LinearSturm.lean`)**:
  - `Papers.arxiv_2011_12048.lemma5_repaired_pos`: for every $d > 0$, Eq. (7) is
    nonoscillatory and admits a recessive solution $u$ that is eventually positive and eventually
    nonincreasing (in fact eventually strictly decreasing), tends to $0$, and satisfies
    $\lim_{k \to \infty} u_k / \sum_{j=k}^\infty r_j^{-1} = d$ and
    $\lim_{k \to \infty} r_k \Delta u_k = -d$.
  - `Papers.arxiv_2011_12048.lemma5_general_ne_zero`: for every $d \neq 0$, there exists a recessive
    solution $u$ tending to $0$ with $\lim_{k \to \infty} u_k / \sum_{j=k}^\infty r_j^{-1} = d$ and
    $\lim_{k \to \infty} r_k \Delta u_k = -d$ (eventually negative and nondecreasing when $d < 0$).

### 2. Section 4, Reciprocal Euler Remark (Eq. (20) and Eq. (23), lines 740–746)

- **Source statement (`arXiv:2011.12048v1`, lines 740–746)**: Following Lemma 6,
  the text remarks that the equation $\Delta((k+1)^2 \Delta x_k) + \frac{1}{4} x_{k+1} = 0$
  (Eq. (20)) is reciprocal to the discrete Euler equation
  $\Delta^2 u_k + \frac{1}{4(k+1)^2} u_{k+1} = 0$ (Eq. (23)), stating that these
  equations are related by $u_k = d \Delta x_k$ ($d \in \mathbb{R}$) where $u$ satisfies
  Eq. (23) provided $x$ is a solution of Eq. (20).
- **Note**: The roles of $u$ and $x$ in the substitution are reversed. Taking the solution
  $x$ of Eq. (20) on $\mathbb{Z}_1$ with $x_1 = 1, x_2 = 0$ gives $x_3 = -4/9$,
  $x_4 = -11/16$, and for $u_k = d \Delta x_k$ yields
  $\Delta^2 u_1 + \frac{1}{4 \cdot 2^2} u_2 = -\frac{55}{144} d \neq 0$ whenever $d \neq 0$.
- **Lean counterexample**:
  - `Papers.arxiv_2011_12048.erratum_reciprocal_euler_counterexample`
    (`Papers/arxiv_2011_12048/MainBVP.lean`) constructs the global solution $x$ of Eq. (20) on
    $\mathbb{Z}_1$ with $x_1 = 1, x_2 = 0$ and proves that $u_k = d \Delta x_k$ fails
    Eq. (23) for every $d \neq 0$.
- **Amended statements (`Papers/arxiv_2011_12048/MainBVP.lean`)**:
  - `Papers.arxiv_2011_12048.isLinearDiffSol_euler_of_fwdDiff_discrEuler`: if $u$ solves
    Eq. (23) on $\mathbb{Z}_m$, then $x_k = d \Delta u_k$ solves Eq. (20) on
    $\mathbb{Z}_m$ for every $d \in \mathbb{R}$.
  - `Papers.arxiv_2011_12048.isLinearDiffSol_discrEuler_of_weighted_fwdDiff_euler`: conversely, if $x$
    solves Eq. (20) on $\mathbb{Z}_m$, then the weighted shifted difference
    $u_k = d k^2 \Delta x_{k-1}$ solves Eq. (23) on $\mathbb{Z}_{m+1}$ for every
    $d \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Decaying positive global solutions of second order difference equations with mean curvature operator*
- **Authors**: Zuzana Došlá, Serena Matucci, and Pavel Řehák
- **Copyright**: Copyright © 2020 Zuzana Došlá, Serena Matucci, and Pavel Řehák (retained under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2011.12048](https://arxiv.org/abs/2011.12048) (`arXiv:2011.12048v1`), published in *Electronic Journal of Qualitative Theory of Differential Equations* (2020), No. 72, DOI [`10.14232/ejqtde.2020.1.72`](https://doi.org/10.14232/ejqtde.2020.1.72) (`main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2011_12048/*.lean` and `README.md`) is an AI-generated adaptation that translates and formally proves the mathematical definitions, theorems, and examples from the source paper in Lean 4, including two formally verified statement clarifications recorded in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Module root / namespace**: `Papers.arxiv_2011_12048` (`Papers/arxiv_2011_12048/*.lean`)
- **Coverage**: All formalizable definitions, examples, lemmas, propositions, theorems, corollaries, and remarks in compiled Sections 1–5 of `main.tex` (`arXiv:2011.12048v1`, lines 1–1098), including the cited continuous comparison result (Theorem 4).
- **Reused Foundations**: Built over `Mathlib`, `TauCeti`, and `PaperLib` (notably `exists_isFixedPt_of_locallyConvexSpace` from `PaperLib.Topology.FixedPoint.FanGlicksberg` for Tychonoff's fixed-point theorem in Hausdorff locally convex spaces, and `PaperLib.Analysis.ODE.Sturm` for continuous Sturm–Liouville quasi-derivative systems), using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Overview

1. **Core Discrete Operators, Linear IVP & Casoratian (`Defs.lean`)**:
   - Formalizes the forward difference operator $\Delta x_k = x_{k+1} - x_k$ (`Papers.arxiv_2011_12048.fwdDiff`), the Euclidean mean curvature operator $\Phi(v) = v / \sqrt{1 + v^2}$ (`Papers.arxiv_2011_12048.meanCurvOp`), standing hypotheses `(H₁)`–`(H₃)` (`IsAdmissibleA`, `IsAdmissibleB`, `IsAdmissibleF`), tail inverse sums (`tailInvSum`), the continuous extension $\tilde{F}$ (`tildeF`), the supremum ratio $L_c$ (`supRatio`), and the discrete BVP Eq. (1)–(2) (`IsMeanCurvBVP`).
   - Develops global two-sided initial-value existence and uniqueness for the self-adjoint second-order linear difference equation Eq. (7) (`IsLinearDiffSol`), constancy of the Casoratian (`casoratian`), two-dimensionality of the solution space, generalized zeros (`HasGenZeroAt`), nonoscillation (`IsNonoscillatorySol`, `IsNonoscillatoryEq`), recessive solutions (`IsRecessiveSol`), and Sturm majorants (`IsSturmMajorant`).
2. **Discrete vs. Continuous Decay (`Decay.lean`)**:
   - Contrasts discrete logarithmic differences ($\Delta x_k / x_k > -1$) against continuous exponential and double-exponential decay (`le_mul_rpow_of_deriv_div_le`, `tendsto_deriv_div_exp_neg_exp_atBot`) and formalizes Example 1 (`not_exists_const_mul_rpow_half_decayCounterexample`).
   - Proves Lemma 1 (`le_mul_prod_one_add_mul_fwdDiff_div`), the classical infinite-product convergence/divergence equivalence for $-1 < q_k \le 0$ (`tendsto_prod_one_add_zero_iff_tendsto_sum_atBot`), and Lemma 2 (`tendsto_prod_Icc_one_add_mul_fwdDiff_div_zero`, `tendsto_prod_Ico_one_add_mul_fwdDiff_div_zero`).
3. **Sturm-Type Comparison Theory for Linear Difference Equations (`LinearSturm.lean`)**:
   - Proves finite-interval Sturm comparison, Sturm separation (`isNonoscillatoryEq_iff_exists_isNonoscillatorySol`), majorant nonoscillation transfer (`IsNonoscillatoryEq.of_isSturmMajorant`), and existence plus characterizations (i)–(ii) of recessive solutions (`exists_isRecessiveSol_of_isNonoscillatoryEq`, `isRecessiveSol_iff_tendsto_sum_inv_atTop`, `IsRecessiveSol.eventually_fwdDiff_div_lt`).
   - Proves Proposition 1 (`pos_and_mul_fwdDiff_div_ge_of_isSturmMajorant`, `pos_and_fwdDiff_div_gt_of_isLinearDiffSol`), Proposition 2 (`exists_hasGenZeroAt_ge_of_isRecessiveSol`), Lemma 3 (`mul_fwdDiff_div_le_of_isRecessiveSol`), Lemma 4 (`exists_pos_isRecessiveSol_of_pos_majorant`), Theorem 1 (`exists_pos_isRecessiveSol_le_of_pos_majorant`), and Corollary 1 (`exists_pos_strictAnti_isRecessiveSol`, `exists_pos_antitone_isRecessiveSol`).
   - Proves Lemma 5 via a tail Banach contraction (`lemma5_repaired_pos` for $d > 0$, `lemma5_general_ne_zero` for $d \neq 0$, and `tendsto_recessive_div_tailInvSum_pos`) alongside the counterexample for $d < 0$ (`erratum_lemma5_neg_d_counterexample`).
4. **Fréchet-Space Fixed-Point Theorem (`FixedPoint.lean`)**:
   - Models $\mathbb{X} = \{u : \mathbb{Z}_m \to \mathbb{R}\}$ directly as the product space `SeqFrom m := Set.Ici m → ℝ` with Mathlib's pointwise-convergence topology, proves equivalence between equiboundedness on compact subsets, coordinatewise boundedness, and von Neumann boundedness, derives Tychonoff relative compactness and boundedness of $\Omega^\Delta$, and proves Theorem 3 (`exists_isFuncBVPSol_of_linearization`, `exists_isFuncBVPSol_of_operator`) via closed-graph continuity and Tychonoff's fixed-point theorem.
5. **Solvability of the Discrete BVP & Effective Criteria (`MainBVP.lean`)**:
   - Proves Theorem 2 (`exists_isMeanCurvBVP`, generalized to nonincreasing majorant solutions in `exists_isMeanCurvBVP_of_nonincreasing`) and Corollary 2 (`exists_isMeanCurvBVP_of_le`).
   - Proves Lemma 6 (`exists_pos_strictAnti_isRecessiveSol_euler`), the counterexample and repaired reciprocal Euler correspondences (`erratum_reciprocal_euler_counterexample`, `isLinearDiffSol_euler_of_fwdDiff_discrEuler`, `isLinearDiffSol_discrEuler_of_weighted_fwdDiff_euler`), Corollary 3 (`exists_isMeanCurvBVP_of_euler_majorant`), both Remark majorant criteria (`exists_isMeanCurvBVP_of_exp_majorant` on $\mathbb{Z}_0$ and `exists_isMeanCurvBVP_of_cubic_majorant` on $\mathbb{Z}_m$, $m \ge 1$), and Example 2 (`exists_isMeanCurvBVP_example2`, serving also as a concrete joint-satisfiability witness for Theorem 2 and Corollary 3).
6. **Continuous Comparison Theorem (`ContinuousPrincipal.lean`, `ContinuousComparison.lean`)**:
   - Formalizes the continuous Kneser BVP Eq. (P), conditions `(C₁)`–`(C₃)` (Eq. (27)), continuous Sturm–Liouville principal solutions (`IsPrincipalSol`, with producers `isPrincipalSol_contTailInt`, `isPrincipalSol_sq_inv`, and `exists_isPrincipalSol_of_majorant`), and proves Theorem 4 (`exists_isContMeanCurvBVP`, cited from Došlá–Marini–Matucci 2017) unconditionally under standard Lean axioms via a compact-open Fréchet embedding, Arzelà–Ascoli equicontinuity with contraction modulus $\alpha^{-2} < 1$, and Tychonoff's fixed-point theorem, together with the $a(t) = t^2$ boundary calculation (`contAlpha_sq`) and a positive-weight nonlinear witness (`exists_contMeanCurvBVP_witness`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2011_12048.*`) |
|:--- |:--- |:--- |
| Sec. 1, BVP Eq. (1)–(2) & `(H₁)`–`(H₃)` (Eq. (3), lines 125–156) | `Defs.lean` | `fwdDiff`, `meanCurvOp`, `IsAdmissibleA`, `IsAdmissibleB`, `IsAdmissibleF`, `tailInvSum`, `tildeF`, `supRatio`, `IsMeanCurvEqSol`, `IsMeanCurvBVP` |
| Sec. 2, Decay contrasts & Example 1 (lines 181–213) | `Decay.lean` | `neg_one_lt_fwdDiff_div_of_pos`, `le_mul_rpow_of_deriv_div_le`, `fwdDiff_div_decayCounterexample_le`, `not_exists_const_mul_rpow_half_decayCounterexample` |
| Sec. 2, Lemma 1 (Eq. (4), lines 216–241) | `Decay.lean` | `one_add_mul_fwdDiff_div_pos`, `le_mul_prod_one_add_mul_fwdDiff_div` |
| Sec. 2, Infinite products (Eq. (5), lines 243–269) | `Decay.lean` | `ConvergesInfProd`, `not_convergesInfProd_iff_tendsto_prod_zero`, `convergesInfProd_iff_summable`, `tendsto_prod_one_add_zero_iff_tendsto_sum_atBot` |
| Sec. 2, Lemma 2 (Eq. (6), lines 272–309) | `Decay.lean` | `tendsto_sum_fwdDiff_div_atBot`, `tendsto_prod_Icc_one_add_mul_fwdDiff_div_zero`, `tendsto_prod_Ico_one_add_mul_fwdDiff_div_zero` |
| Sec. 3, Linear eq. Eq. (7)–(9), separation & recessive char. (i)–(ii) (lines 320–360) | `Defs.lean`, `LinearSturm.lean` | `IsLinearDiffSol`, `casoratian`, `IsRecessiveSol`, `IsSturmMajorant`, `isNonoscillatoryEq_iff_exists_isNonoscillatorySol`, `exists_isRecessiveSol_of_isNonoscillatoryEq`, `isRecessiveSol_iff_tendsto_sum_inv_atTop`, `IsRecessiveSol.eventually_fwdDiff_div_lt`, `IsNonoscillatoryEq.of_isSturmMajorant` |
| Sec. 3, Proposition 1 (lines 365–376) | `LinearSturm.lean` | `pos_and_mul_fwdDiff_div_ge_of_isSturmMajorant`, `pos_and_fwdDiff_div_gt_of_isLinearDiffSol` |
| Sec. 3, Proposition 2 (lines 380–384) | `LinearSturm.lean` | `exists_hasGenZeroAt_ge_of_isRecessiveSol` |
| Sec. 3, Lemma 3 (Eq. (10), lines 388–400) | `LinearSturm.lean` | `mul_fwdDiff_div_le_of_isRecessiveSol` |
| Sec. 3, Lemma 4 (lines 404–418) | `LinearSturm.lean` | `exists_pos_isRecessiveSol_of_pos_majorant` |
| Sec. 3, Theorem 1 (Eq. (11)–(12), lines 422–441) | `LinearSturm.lean` | `exists_pos_isRecessiveSol_le_of_pos_majorant` |
| Sec. 3, Corollary 1 (lines 445–447) | `LinearSturm.lean` | `exists_pos_strictAnti_isRecessiveSol`, `exists_pos_antitone_isRecessiveSol` |
| Sec. 3, Lemma 5 (lines 452–473) | `LinearSturm.lean` | `lemma5_repaired_pos`, `lemma5_general_ne_zero`, `tendsto_recessive_div_tailInvSum_pos`, `erratum_lemma5_neg_d_counterexample` |
| Sec. 4, Fréchet space $\mathbb{X}$ & Theorem 3 (Eq. (15)–(16), lines 507–581) | `FixedPoint.lean` | `SeqFrom`, `IsEquiboundedOnCompact`, `IsEquiboundedOnCompact.isCompact_closure`, `IsEquiboundedOnCompact.image_seqFwdDiff`, `exists_isFuncBVPSol_of_linearization`, `exists_isFuncBVPSol_of_operator` |
| Sec. 4, Theorem 2 (Eq. (13)–(14), Eq. (17), lines 483–495, 586–676) | `MainBVP.lean` | `exists_isMeanCurvBVP`, `exists_isMeanCurvBVP_of_nonincreasing` |
| Sec. 4, Corollary 2 (lines 502–504, 678–679) | `MainBVP.lean` | `exists_isMeanCurvBVP_of_le`, `exists_isMeanCurvBVP_of_le_nonincreasing` |
| Sec. 4, Lemma 6 (Eq. (20)–(22), lines 707–738) | `MainBVP.lean` | `exists_pos_strictAnti_isRecessiveSol_euler` |
| Sec. 4, Reciprocal Euler remark (Eq. (20), Eq. (23), lines 740–746) | `MainBVP.lean` | `erratum_reciprocal_euler_counterexample`, `isLinearDiffSol_euler_of_fwdDiff_discrEuler`, `isLinearDiffSol_discrEuler_of_weighted_fwdDiff_euler` |
| Sec. 4, Corollary 3 (Eq. (24)–(25), lines 751–771) | `MainBVP.lean` | `exists_isMeanCurvBVP_of_euler_majorant` |
| Sec. 4, Remark criteria (lines 774–795) | `MainBVP.lean` | `isLinearDiffSol_exp_majorant`, `exists_isMeanCurvBVP_of_exp_majorant`, `isLinearDiffSol_cubic_majorant`, `exists_isMeanCurvBVP_of_cubic_majorant` |
| Sec. 4, Example 2 (Eq. (26), lines 800–824) | `MainBVP.lean` | `isAdmissibleA_example2`, `isAdmissibleB_example2`, `isAdmissibleF_example2`, `supRatio_example2`, `exists_isMeanCurvBVP_example2` |
| Sec. 5, Continuous BVP Eq. (P), `(C₁)`–`(C₃)` (Eq. (27)) & Theorem 4 (lines 832–895) | `ContinuousPrincipal.lean`, `ContinuousComparison.lean` | `IsContAdmissibleA`, `IsContAdmissibleB`, `IsContAdmissibleF`, `IsContMeanCurvBVP`, `IsPrincipalSol`, `isPrincipalSol_contTailInt`, `isPrincipalSol_sq_inv`, `exists_isPrincipalSol_of_majorant`, `exists_isContMeanCurvBVP`, `contAlpha_sq`, `exists_contMeanCurvBVP_witness` |

## Module Breakdown

| Module | Description |
|:--- |:--- |
| `Papers/arxiv_2011_12048/Defs.lean` | Core discrete operators, admissibility hypotheses, linear IVP, Casoratian, and Sturm definitions |
| `Papers/arxiv_2011_12048/Decay.lean` | Discrete vs. continuous decay, Example 1, Lemma 1, infinite products, and Lemma 2 |
| `Papers/arxiv_2011_12048/LinearSturm.lean` | Discrete Sturm comparison theory, recessive solutions, Theorem 1, Corollary 1, and Lemma 5 |
| `Papers/arxiv_2011_12048/FixedPoint.lean` | Fréchet sequence space `SeqFrom`, equiboundedness/compactness, and Theorem 3 |
| `Papers/arxiv_2011_12048/MainBVP.lean` | Theorem 2, Corollary 2, Lemma 6, Corollary 3, effective criteria, and Example 2 |
| `Papers/arxiv_2011_12048/ContinuousPrincipal.lean` | Continuous Kneser BVP definitions, principal solutions, and linearized comparison theory |
| `Papers/arxiv_2011_12048/ContinuousComparison.lean` | Theorem 4, boundary remark (`a(t) = t²`), and nonlinear non-vacuity witness |
