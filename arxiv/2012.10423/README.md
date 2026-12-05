# Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems

Lean 4 formalization of the mathematical definitions, algorithms, complexity bounds, and theorems in Alberto Bemporad and Gionata Cimini, *"Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems"*, `arXiv:2012.10423v1` (2020-12-18).

## Formalization Notes

The notes below record typographical, algebraic, and specification discrepancies found in `input_parameterization_arxiv.tex` (`arXiv:2012.10423v1`) during formalization, together with the amended Lean definitions/theorems and machine-checked counterexample witnesses in `Papers/arxiv-2012.10423/`.

1. **Trailing permutation block dimensions in Remark II.1 (`arXiv:2012.10423v1`, Section II-A, p. 3, L286)**
   - **Printed statement**: Under $\mathrm{rank}(C) = n_3 < n_e$, the column-pivoted QR factorization writes $C^\top [P_1\ P_2] = [Q_1\ Q_2]\begin{bmatrix}R_{11} & R_{12} \\ 0 & R_{22}\end{bmatrix}$ with $\|R_{22}\| \le \epsilon$ and $P_2 \in \mathbb{R}^{n_e \times (n_3 - n_e)}$.
   - **Discrepancy & repair**: Since $n_3 < n_e$, $n_3 - n_e$ is negative; the trailing block of $n_e - n_3$ dependent columns has dimensions $n_e \times (n_e - n_3)$. Formalized with dimensions `Fin n_e × Fin (n_e - C.rank)` in `exists_cpqr_eq_elim` (`Papers/arxiv-2012.10423/RankReductionQR.lean`).

2. **Missing transpose $A'$ in unconstrained reduced least-squares solution Eq. (8) (`arXiv:2012.10423v1`, Section III, p. 3, L309)**
   - **Printed statement**: Eq. (8) prints $s^*_u = (Q_2' A' A Q_2)^{-1} Q_2' (b - A \bar z)$, omitting $A'$ between $Q_2'$ and $(b - A \bar z)$.
   - **Discrepancy & repair**: Without $A'$, the dimensions $Q_2' \in \mathbb{R}^{(\ell - n_e) \times \ell}$ and $b - A \bar z \in \mathbb{R}^{n_c}$ do not even match when $n_c \ne \ell$, and when $n_c = \ell$ the printed expression fails to minimize $\frac{1}{2}\|A(Q_2 s + \bar z) - b\|_2^2$. Formalized with $(Q_2^\top A^\top A Q_2)^{-1} Q_2^\top A^\top (b - A \bar z)$ in `sUnc` and `isPCLSOpt_sUnc_lift_of_qr`, with a $3 \times 3$ counterexample in `exists_counterexample_unconstrained_sol_missing_transpose` (`Papers/arxiv-2012.10423/BasisSVD.lean`).

3. **Row-coverage requirement on slack shrinkage matrix $E_\zeta$ (`arXiv:2012.10423v1`, Section III-B, p. 4, L399–400)**
   - **Printed statement**: Section III-B specifies only that $E_\zeta \in \{0, 1\}^{n_\zeta \times \bar n_\zeta}$ has no zero columns when substituting $\zeta = E_\zeta \bar\zeta$ with $\bar\zeta \ge 0$ to preserve soft-constraint feasibility $G_r s \le g_r + V_g \zeta$ (Eq. (16), corresponding to $G z \le g + V_g \zeta$ in Eq. (14)).
   - **Discrepancy & repair**: If $E_\zeta$ has an all-zero row $i$, then $(E_\zeta \bar\zeta)_i = 0$ for every $\bar\zeta \ge 0$, which cannot dominate a positive required slack $\zeta_i > 0$. Preserving universal soft feasibility under `HasOnePosPerRow V_g` requires `IsSlackShrinkageMatrix E_zeta`, i.e., every row of $E_\zeta$ must contain at least one `1` (in addition to `{0, 1}` entries and nonzero columns). Formalized in `exists_nonneg_shrunk_slack_of_hasOnePosPerRow` and refuted without row coverage by `exists_infeasible_shrunk_slack_of_zero_row` (`Papers/arxiv-2012.10423/FeasibilityRescue.lean`).

4. **Sign convention in relative optimality error (`arXiv:2012.10423v1`, Example III.1, p. 4, L412)**
   - **Printed statement**: Example III.1 defines the relative optimality error as $(\|A z^* - b - F\theta\|_2 - \|A z^*_r - b - F\theta\|_2) / \|A z^* - b - F\theta\|_2$.
   - **Discrepancy & repair**: Because $z^*_r$ is feasible for the full problem and $z^*$ is globally optimal, $\|A z^*_r - b - F\theta\|_2 \ge \|A z^* - b - F\theta\|_2$, making the printed numerator nonpositive. `relOptError` defines the nonnegative relative excess $(\|A z^*_r - b - F\theta\|_2 - \|A z^* - b - F\theta\|_2) / \|A z^* - b - F\theta\|_2$ with numerator negated (`relOptError_nonneg_of_feasible`, `neg_relOptError_eq_source_ratio` in `Papers/arxiv-2012.10423/FeasibilityRescue.lean`).

5. **Missing transpose on $[\Phi_j\ V_2^j]$ in Eq. (18) (`arXiv:2012.10423v1`, Section IV, p. 5, L514)**
   - **Printed statement**: Eq. (18) writes $S_j = [U_1^j\ U_2^j]\,\mathrm{diag}(\Sigma_1^j, \Sigma_2^j)\,[\Phi_j\ V_2^j]$ without transposing the right singular vector matrix $[\Phi_j\ V_2^j]$.
   - **Discrepancy & repair**: In the economy/full SVD $S_j = U \Sigma V^\top$, the right factor is $[\Phi_j\ V_2^j]^\top$. Formalized with the transpose in `ksvdClusterUpdate` and refuted without it by `exists_counterexample_ksvd_svd_missing_transpose` (`Papers/arxiv-2012.10423/KSVD.lean`).

6. **Reversed subscript $0_{p-m}$ in Remark IV.1 (`arXiv:2012.10423v1`, Section IV, p. 6, L655)**
   - **Printed statement**: Under $m \ge p$, Remark IV.1 pads the $p$-column QR basis $Q_j$ to $m$ columns via $\Phi_j = [Q_j\ 0_{p-m}]$ and $v = [(R_j \theta)'\ 0_{p-m}]'$.
   - **Discrepancy & repair**: Under $m \ge p$, the padding width is $m - p$ rather than $p - m$. Formalized with `m - p` in `mpqpExplicitBasis`, `mpqpExplicitCoords`, and `exists_counterexample_rmk_explicit_zero_pad_dims` (`Papers/arxiv-2012.10423/KSVD.lean`).

7. **Missing minus sign on $A_0 x_0$ in Eq. (26) (`arXiv:2012.10423v1`, Section V, p. 6, L747)**
   - **Printed statement**: The right-hand side vector of the stacked equality system $C z = e$ prints $[A_0 x_0;\ 0;\ \dots;\ 0]$ in place of $[-A_0 x_0;\ 0;\ \dots;\ 0]$.
   - **Discrepancy & repair**: Moving $x_1 = A_0 x_0 + B_0 u_0$ into $B_0 u_0 - I x_1 = e_0$ gives $e_0 = -A_0 x_0$. Formalized in `mpcEqualityRhs`, `mpcEqualityMatrix_mulVec_eq_rhs_iff`, and `mpcEqualityMatrix_not_eq_unnegated_rhs` (`Papers/arxiv-2012.10423/MPCCondensing.lean`).

8. **Riccati stage index $\mathcal{P}_k$ vs $\mathcal{P}_{k+1}$ in Eq. (30) (`arXiv:2012.10423v1`, Section V, p. 6, L812)**
   - **Printed statement**: The backward dynamic programming gain equation Eq. (30) writes $K_k = -(R_k + B_k' \mathcal{P}_k B_k)^{-1} B_k' \mathcal{P}_k A_k$ using $\mathcal{P}_k$ instead of $\mathcal{P}_{k+1}$.
   - **Discrepancy & repair**: The dynamic programming recursion at stage $k$ evaluates the cost-to-go matrix $\mathcal{P}_{k+1}$ at stage $k + 1$. Formalized with $\mathcal{P}_{k+1}$ in `ltvRiccatiK` and `ltvFiniteCost_prestabilizeControl`, with a 1-step counterexample in `ltvRiccatiK_ne_unshifted_gain` (`Papers/arxiv-2012.10423/MPCPrestabilizer.lean`).

9. **Condensed Hessian conditioning claim $\kappa(A_r' A_r) = \kappa^2(A)$ (`arXiv:2012.10423v1`, Section V, Example V.1, p. 7, L842)**
   - **Printed statement**: Line 842 states that $\kappa(A_r' A_r) = \kappa^2(A)$ holds for both standard condensing and QR equality elimination.
   - **Discrepancy & repair**: While $\kappa(A_r^\top A_r) = \kappa(A_r)^2$ holds for any full-column-rank reduced matrix $A_r$ (`genCond_transpose_mul_self` in `EqualityElimination.lean`), $\kappa(A_r)$ generally differs from $\kappa(A)$: standard condensing with $A_0 = 2 I_1, B_0 = I_1, T = 2, A = I_4$ yields $\kappa(A_r^\top A_r) \ge 5 > 1 = \kappa(A)^2$ (`exists_counterexample_condense_kappa_sq_ne`), and QR elimination with $A = \mathrm{diag}(2, 1, 1), C = [1\ 0\ 0]$ yields $\kappa((A Q_2)^\top (A Q_2)) = 1 < 4 = \kappa(A)^2$ (`exists_counterexample_qr_kappa_sq_lt` in `Papers/arxiv-2012.10423/MPCCondensing.lean`).

10. **Row count of $\tilde Q_{2,i}$ in Eq. (32) (`arXiv:2012.10423v1`, Section V-A, p. 7, L874–875)**
    - **Printed statement**: The block height of $\tilde Q_{2,i}$ is printed as $n_u + (n_x + n_u)(T - i)$.
    - **Discrepancy & repair**: For $i = 1, \dots, T$, the vertical partition of $Q_2 \in \mathbb{R}^{T(n_x + n_u) \times T n_u}$ consists of $i - 1$ zero blocks of height $n_x + n_u$, a lower-triangular block of height $n_u$, and a dense tail $\tilde Q_{2,i}$ of height $n_x + (n_x + n_u)(T - i)$ (so that $(i-1)(n_x + n_u) + n_u + n_x + (n_x + n_u)(T - i) = T(n_x + n_u)$). Formalized in `qrMpc_q2_tail_height_eq`, `qrMpc_q2_printed_height_ne` (`Papers/arxiv-2012.10423/QRMPC.lean`), and `two_mul_nnzQ2_cast_rat` (`Papers/arxiv-2012.10423/CondensingComplexity.lean`).

11. **Standard Givens QR flop polynomial Eq. (40) (`arXiv:2012.10423v1`, Section V-A, Lemma V.1, p. 7, L926)**
    - **Printed statement**: Eq. (40) prints $\chi_{\mathrm{QRS}} = T^3(5 n_x^3 + 6 n_x n_u^2 + 12 n_x^2 n_u) - 6 T^2(n_x^2 + n_u n_x)$.
    - **Discrepancy & repair**: Evaluating the paper's own general Givens QR cost Eq. (39) at $m = T(n_x + n_u)$ and $n = T n_x$ yields $T^3(5 n_x^3 + 12 n_x^2 n_u + 6 n_x n_u^2) - 3 T^2 n_x^2 - 2 T n_x$ (`chiQRS_sum_cast_rat`; at $T = 1, n_x = 1, n_u = 1$, $\chi_{\mathrm{QRS}} = 18 \ne 11$, witnessed by `chiQRS_printed_erratum_witness` in `Papers/arxiv-2012.10423/CondensingComplexity.lean`).

12. **$T^2$ coefficient and omitted $n_u$ factor in Eq. (43) and Eq. (51) $\chi_4^q$ (`arXiv:2012.10423v1`, Section V-A, Theorem V.1(ii), p. 7–8, L950, L1011)**
    - **Printed statement**: Eq. (43) prints the $T^2$ coefficient as $n_x^2(6 n_u + 2) + n_u^2(3 n_x + 1) + 2 n_u n_x - 2(n_x + n_u)$, and Eq. (51) prints $\chi_4^q = T^2(n_x^2 + n_u^2 - 2(n_x + n_u)) + T(2(n_u^2 + n_x^2) - n_u - n_x)$.
    - **Discrepancy & repair**: Summing Eq. (33) and lines 998–1011 gives $+ 4 n_u n_x$ rather than $+ 2 n_u n_x$ in the $T^2$ coefficient (`chiQ_printed_erratum_witness`). Furthermore, because $Q_2$ has $T n_u$ columns ($n_u$ per block $Q_{2,i}$), forming $A(\theta) Q_2$ costs $O(T^2 n_u (n_x^2 + n_u^2))$ (`trueDenseAQ2Flops_eq`), whereas the printed $\chi_4^q$ omits the factor $n_u$ and evaluates to $-4 < 0$ at $T = 2, n_x = 1, n_u = 1$ (`chiQ4_negative_witness` in `Papers/arxiv-2012.10423/CondensingComplexity.lean`).

13. **Stage index $k$ vs column index $j$ in Algorithm 3 and slack index $h^j$ in Eq. (55) (`arXiv:2012.10423v1`, Section V-A, p. 8, L1061–1064, L1095)**
    - **Printed statement**: Step 3.4.2 and Steps 3.4.2.1–3.4.2.2 of Algorithm 3 read $R_{i, k}$ and $R_{i-1, k}$ using the stage index $k = \lfloor (j - 1)/n_x \rfloor$ instead of the active column index $j$; and Eq. (55) prints $s^{j+1} = (A_r' A_r + \rho G_r' G_r)^{-1}(A_r' b_r - \rho G_r'(s^j + w^j - g_r))$ with $s^j$ instead of the slack $h^j$.
    - **Discrepancy & repair**: `qrMpcGivensStep` reads and updates active column $j$ (`qrMpc_printed_stage_index_counterexample` in `Papers/arxiv-2012.10423/QRMPC.lean`), and `admmMpcStep` uses $h^j$ and $\alpha_1 = 1 - \alpha$ (`admmMpcStep_fixed_iff_kkt` and `exists_counterexample_admm_printed_s_iter` in `Papers/arxiv-2012.10423/QRMPCBenchmark.lean`).

14. **Extended-state weight entry in $R_x$ and CSTR classifier parameter count (`arXiv:2012.10423v1`, Section VI, p. 9, L1179, L1228–1229)**
    - **Printed statement**: On the extended state $[x_k^\top, u_{k-1}]^\top = [T_{r,k}, C_{A,k}, T_{c,k-1}]^\top$, line 1179 writes $R_x = \begin{bmatrix}0 & 0 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0\end{bmatrix}$ to penalize $C_{A,k} - C_{A,r}$, and line 1228 states that the neural classifier with 5 inputs and hidden layers `[10, 10, 6]` has 281 parameters.
    - **Discrepancy & repair**: The `(1, 2)` entry selects $T_{c,k-1}$ rather than $C_{A,k}$; placing `1` at `(1, 1)` matches Eq. (60) (`cstrPrintedStateWeight_mulVec`, `cstrStateWeight` in `Papers/arxiv-2012.10423/MPCPrestabilizer.lean`). A feedforward classifier with layer sizes `[5, 10, 10, 6, 1]` has $(5 \cdot 10 + 10) + (10 \cdot 10 + 10) + (10 \cdot 6 + 6) + (6 \cdot 1 + 1) = 243$ parameters rather than the 281 parameters of Example IV.1 (`cstrClassifier_paramCount` in `Papers/arxiv-2012.10423/KSVD.lean`).

15. **Orthonormal-basis restriction for $\kappa(C Y) = \kappa(C)$ (`arXiv:2012.10423v1`, Section II-A, p. 3, L281)**
    - **Printed statement**: Section II-A describes $Y$ as a basis for $\mathrm{Im}(C)$ and states that satisfying Proposition II.1 makes $\kappa(C Y)$ independent of the basis selection $Y$.
    - **Discrepancy & repair**: $\mathrm{Im}(C) \subseteq \mathbb{R}^{n_e}$, whereas $Y \in \mathbb{R}^{\ell \times n_e}$ spans $\mathrm{Im}(C^\top) = (\ker C)^\perp$. Moreover, basis invariance $\kappa(C Y) = \kappa(C)$ holds for every *orthonormal* basis $Y$ of $\mathrm{Im}(C^\top)$ (`genCond_mul_eq_of_isUnitaryCols_range_eq`), whereas non-orthogonal bases satisfying $Y (C Y)^{-1} = C^\top (C C^\top)^{-1}$ such as $Y = C^\top (C C^\top)^{-1}$ can yield $\kappa(C Y) = 1 < 2 = \kappa(C)$ (`exists_counterexample_nonorthogonal_basis_genCond_lt` in `Papers/arxiv-2012.10423/EqualityElimination.lean`).

16. **Explicit consistency guard in Remark II.1 (`arXiv:2012.10423v1`, Section II-A, p. 3, L286)**
    - **Printed statement**: Under $\mathrm{rank}(C) = n_3 < n_e$, Remark II.1 replaces Eq. (3) with $\bar s = (R_{11}^\top)^{-1} P_1^\top e$ without stating an explicit consistency hypothesis on $e$.
    - **Discrepancy & repair**: When $\mathrm{rank}(C) < n_e$, the system $C z = e$ is only solvable for $e \in \mathrm{Im}(C)$; `exists_cpqr_eq_elim` and `exists_cpqr_eq_elim_tall` (`Papers/arxiv-2012.10423/RankReductionQR.lean`) therefore include the explicit consistency hypothesis `∃ z₀, C *ᵥ z₀ = e`.

17. **Empty-cluster fallback and generalized-CVT fixed-point optimality in Theorem IV.1 (`arXiv:2012.10423v1`, Section IV, Algorithm 2 & Theorem IV.1, p. 5, L498–645)**
    - **Printed statement**: Algorithm 2 defines $\phi_0^j \leftarrow \frac{1}{M_j} \sum_{i \in I_j} s_i^*$ without specifying empty-cluster handling, and Theorem IV.1 states finite convergence to a local minimum of Eq. (20) without specifying deterministic tie-breaking/SVD or formalizing "local minimum".
    - **Discrepancy & repair**: `ksvdClusterUpdate` guards empty clusters (`0 < I_j.card`) with fallback `(0, I_{n \times m})`, uses deterministic smallest-index tie-breaking (`genVoronoiAssign`) and deterministic SVD (`pcaBasis`), and `th_convergence` (`Papers/arxiv-2012.10423/KSVD.lean`) characterizes the converged state as a stopped generalized centroidal Voronoi tessellation (`IsGenCVTStopped`, `IsIndexedGenCVT`) satisfying block-coordinate optimality over cluster offsets, orthonormal bases, and assignments.

## Source & Attribution

- **Title**: *Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems*
- **Author(s)**: Alberto Bemporad, Gionata Cimini
- **Copyright**: Copyright © 2020 Alberto Bemporad, Gionata Cimini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10423v1 (`arXiv:2012.10423v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Formalized version**: `arXiv:2012.10423v1` (`input_parameterization_arxiv.tex`).
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2012_10423` and are exported through `Papers/arxiv-2012.10423.lean`.
- **Empirical / numerical benchmarks**: All analytical definitions, optimality metrics (`muO`, `muF`, `relOptError`, `relOptimizerError`, `maxRelConstraintViol`, `shiftedGeomMean`), problem structures (PCA benchmark, suboptimality-SVD network, CSTR model and classifier), and small-dimensional witnesses are formalized; empirical hardware runtime tables and Monte Carlo plots are out of scope for formal proof.
- **Source discrepancies**: Seventeen formula, index, and specification discrepancies in `arXiv:2012.10423v1` were identified during formalization; each is amended in the main theorems and documented (with machine-checked counterexample witnesses where applicable) in `## Formalization Notes`.

## Module Overview

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2012.10423/EqualityElimination.lean` | Section II, Section II-A | pCLS objective & optimality (`pclsCost`, `IsPCLSFeasible`, `IsPCLSOpt`, `IsReducedCLSOpt`), QR equality elimination (`exists_qr_eq_elim`, `isPCLSOpt_zOfS_iff`), minimum-norm characterization (`zBar_eq_pinv_mulVec`, `existsUnique_min_norm_zBar`), basis invariance (`mul_inv_eq_transpose_mul_inv_iff`), and spectral conditioning (`genCond_mul_qOne_eq`, `genCond_mul_isUnitaryCols_le`, `genCond_transpose_mul_self`). |
| `Papers/arxiv-2012.10423/RankReductionQR.lean` | Section II-A (Remark II.1), Section IV-A, Section V-A (Eq. (53)) | Rank-revealing & approximate CPQR elimination (`exists_cpqr_eq_elim`, `exists_cpqr_eq_elim_tall`, `cpqr_approx_spectral_error_le`), kept-variable QR elimination and $\tau$-scaling (`qTwoKept`, `zBarKept`, `fromCols_mulVec_kept_iff`, `scaleKept`, `unscaleKept`), slack-extended QR factorization (`extQR_factorization`, `fromCols_zero_mulVec_eq_iff`), and `Fin 3` witness (`qr_eq_elim_fin_three_witness`). |
| `Papers/arxiv-2012.10423/BasisSVD.lean` | Section III, Section III-A | Affine basis lift (`basisLift`), unconstrained shortcut (`sUnc`, `isLeastSquaresSol_sUnc`, `isPCLSOpt_sUnc_lift_of_qr`), reduced CLS problem (`reducedClsCost`, `sInf_elimClsCost_le_sInf_reducedClsCost`), and economy-SVD PCA optimality (`sampleMean`, `pcaBasis`, `pca_recon_le_of_any_basis_and_center`). |
| `Papers/arxiv-2012.10423/FeasibilityRescue.lean` | Section III-B, Example III.1 | Feasible-anchor augmentation (`basisFeasLift`, `rank_augmentedFeasBasis_eq_iff`, `basisFeasLift_feasible_and_dominates_pca`), soft-constraint slack shrinkage (`HasOnePosPerRow`, `IsSlackShrinkageMatrix`, `exists_nonneg_shrunk_slack_of_hasOnePosPerRow`, `softPCLS_extQR_bridge`), validation metrics (`relOptError`, `relOptimizerError`, `maxRelConstraintViol`), and `4 × 3` PCA benchmark witness (`isUnitaryFullSVD_pcaBenchmark`). |
| `Papers/arxiv-2012.10423/MPCCondensing.lean` | Section V (Eqs. (25)–(28), Example V.1) | Linear time-varying rollout (`ltvRollout`, `ltvRollout_eq_stateRollout`), band equality matrix (`mpcEqualityMatrix`, `rank_mpcEqualityMatrix`), standard condensing `(F, f)` (`condenseF`, `condensef`), bridge to `EqualityElimination` (`exists_qr_eq_elim_mpc`, `isPCLSOpt_mpc_zOfS_iff`), and conditioning counterexamples (`exists_counterexample_condense_kappa_sq_ne`, `exists_counterexample_qr_kappa_sq_lt`). |
| `Papers/arxiv-2012.10423/MPCPrestabilizer.lean` | Section V (Eqs. (29)–(30)), Section V-B, Section VI (Eq. (60)) | Finite-horizon LTV Riccati prestabilizer (`ltvRiccatiP`, `ltvRiccatiK`, `prestabilizerEquiv`, `ltvFiniteCost_prestabilizeControl`), move blocking and basis parameterization (`basisInputSeq`, `moveBlockingInputSeq`, `rank_moveBlockingMatrix_controlHorizon`), and CSTR benchmark (`cstrExtendedA`, `IsCSTRInputAdmissible`, `cstrControlHorizon_moveBlocking_bridge`). |
| `Papers/arxiv-2012.10423/CondensingComplexity.lean` | Section V-A (Eq. (32), Lemma V.1, Theorem V.1) | Exact block nonzero counts (`two_mul_nnzQ1_cast_rat`, `two_mul_nnzQ2_cast_rat`) and exact flop polynomials for QR-MPC (`chiR_sum_cast_rat`, `chiQ_sum_cast_rat`, `chiQR_exact_eq_real`, `chiQRS_sum_cast_rat`) and standard condensing (`chiS_sum_eq`, `trueDenseAQ2Flops_eq`, `chiQ_literal_eq`). |
| `Papers/arxiv-2012.10423/KSVD.lean` | Section IV (Algorithm 1, Algorithm 2, Theorem IV.1, Remark IV.1, Remark IV.2, Example IV.1), Section VI | Subspace projection loss (`subspaceProjLoss`), optimizer-space $K$-means (`kmeans_convergence`), $K$-SVD monotone energy descent, finite termination `≤ K ^ M`, and local optimality as a generalized centroidal Voronoi tessellation (`antitone_ksvdEnergy`, `ksvd_convergence`, `th_convergence`), variable-dimension bases (`heteroKsvd_convergence`), explicit mpQP QR basis (`mpqpExplicit_reproduces_on_polyhedron`), and sigmoidal one-to-all neural classifiers (`sigmoidANNClassifier`, `oneToAllArgmax`, `exSuboptimalitySVDClassifier_paramCount`, `cstrClassifier_paramCount`). |
| `Papers/arxiv-2012.10423/QRMPC.lean` | Section V-A (Algorithm 3, Eqs. (31)–(32), Remark V.1) | Givens-rotation QR-MPC sweep (`qrMpcLoop`, `qrMpcQ_mem_unitaryGroup`, `qrMpcLoop_factorization`), upper bidiagonal `R₁` (`qrMpcR₁_isUpperBidiagonal`), block triangularity of `Q₁` and `Q₂` (`qrMpcQ₁_block_bottom_zero`, `qrMpcQ₁DiagBlock_isUpperTriangular`, `qrMpcQ₂_block_top_zero`, `qrMpcQ₂DiagBlock_isLowerTriangular`), in-place equivalence (`qrMpcInPlaceLoop_eq_qrMpcLoop`), and zero-skip / signed-swap Givens optimizations (`givensMatrix_zero_skip_right`, `givensMatrix_signedSwap_mul_of_zero`). |
| `Papers/arxiv-2012.10423/QRMPCBenchmark.lean` | Section V-A (Eq. (55), Example V.2, Eq. (57)) | Over-relaxed ADMM iteration (`admmMpcStep`), KKT fixed-point equivalence (`admmMpcStep_fixed_iff_kkt`), saddle-point and reduced CLS optimality (`admmMpcStep_fixed_isAdmmSaddlePoint_and_opt`), optimality and feasibility metrics (`muO`, `muF`), and shifted geometric mean (`shiftedGeomMean`, `shiftedGeomMean_le_arithMean`). |
