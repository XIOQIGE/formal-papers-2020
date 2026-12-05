# Formalization of `arXiv:2012.11086v1`

Lean 4 formalization of *Stabilization of cycles with stochastic prediction-based and
target-oriented control* by Elena Braverman, Conall Kelly, and Alexandra Rodkina.

## Formalization Notes

All citations refer to the compiled source
`BravKellRodk_for_arxiv.tex` (`arXiv:2012.11086v1`, strictly before
`\end{document}` at line 1753).

### 1. Limit value in Theorem II.11 (line 579) and Theorem II.16 (line 754)

- **Source location**: Section II.A.1, Theorem II.11 (lines 571–581, specifically line 579), and
  Section II.B.1, Theorem II.16 (lines 748–756, specifically line 754) of `arXiv:2012.11086v1`.
- **Note**: Both theorems state local stabilization of a positive equilibrium $K > 0$
  satisfying $f(K) = K$ under pulsed stochastic TOC (Eq. (19)) and PBC (Eq. (30)), respectively,
  using the coordinate shift $z_n = x_n - K$ to reduce to Theorem II.4. In both conclusions, the
  printed limit reads $\lim_{n\to\infty} x_n(\omega) = 0$ rather than
  $\lim_{n\to\infty} x_n(\omega) = K$ (the shifted coordinate $z_n$ converges to $0$, so
  $x_n = z_n + K$ converges to $K$). For $K > 0$, the literal limit $0$ does not hold because the
  constant trajectory $x_n \equiv K$ satisfies every standing and local hypothesis with
  $|x_0 - K| = 0 \le \delta_0$ and $x_0 = K > 0$, yet converges to $K \ne 0$.
- **Verified counterexamples**:
  - `Papers.arxiv_2012_11086.counterexample_toc_point_limit_zero` in `Benchmarks.lean`: uses the
    continuous nonnegative map $f(x) = \max(0, 1 + 2(x - 1))$ at $K = 1 > 0$ with $k = 1$,
    $\alpha = 0$, $l = 19/20$, and symmetric Bernoulli i.i.d. perturbations
    (`symBernoulliSeq` on `symBernoulliProdMeasure`), verifying all standing and local hypotheses
    of Theorem II.11 and giving a counterexample to the literal $\lim_{n\to\infty} x_n(\omega) = 0$
    claim via $x_n \equiv 1$.
  - `Papers.arxiv_2012_11086.counterexample_pbc_point_limit_zero` and
    `Papers.arxiv_2012_11086.counterexample_pbc_point_limit_zero_nonneg` in `Benchmarks.lean`: use
    the Maynard Smith map $f_3(x) = \frac{3x}{2 + (x - 3)^2}$ (and its globally nonnegative
    extension $\max(0, f_3(x))$) at $K = 2 > 0$ with $f_3'(2) = 7/3$, $k = 1$, $\alpha = 4/5$,
    $l = 6/5$, and symmetric Bernoulli i.i.d. perturbations, verifying all standing and local
    hypotheses of Theorem II.16 and giving a counterexample to the literal
    $\lim_{n\to\infty} x_n(\omega) = 0$ claim via $x_n \equiv 2$.
- **Amended statements**: `Papers.arxiv_2012_11086.toc_point_local_stab` (`TOC.lean`) and
  `Papers.arxiv_2012_11086.pbc_point_linear_local_stab` (`PBC.lean`) prove convergence to the
  equilibrium $\lim_{n\to\infty} x_n(\omega) = K$ for $\omega \in \Omega_\gamma$.

### 2. Factor $|1 - \alpha + l|^{m-1}$ in Lemma II.13 (lines 654–666)

- **Source location**: Section II.A.2, Lemma II.13 (lines 654–666) and its Appendix proof
  (lines 1643–1682, especially lines 1656–1676) of `arXiv:2012.11086v1`.
- **Note**: For a solution $(x_n)$ of pulsed cycle TOC (Eq. (26)) with period $k = md$, control is
  applied only at steps $n = smd - 1$ ($s \in \mathbb{N}$), while all intermediate steps
  $n = smd + j$ ($0 \le j < md - 1$) follow the uncontrolled map $x_{n+1} = f(x_n)$. In
  particular, no control factor acts at the intermediate cycle boundaries $smd + qd$ for
  $1 \le q \le m - 1$. Lemma II.13 nonetheless places the factor $|1 - \alpha + l|^{m-1}$ on the
  intermediate-step estimate
  $$|x_{smd+j} - K_{\bar j + 1}| \le |1 - \alpha + l|^{m-1} L^m(d)\,|x_{smd} - K_1|$$
  (and $|1 - \alpha + l|^{-m+1}$ in the smallness threshold). When $m \ge 2$ and
  $|1 - \alpha + l| < 1$, this factor shrinks the right-hand side below the actual uncontrolled
  iterate deviation, so the stated inequality does not hold in general.
- **Counterexample**: `Papers.arxiv_2012_11086.counterexample_tocCycle_between_bound_factor` in
  `Benchmarks.lean` uses the continuous nonnegative map $f(x) = \max(0, 3 - x)$ with the genuine
  period-$2$ cycle $(K_1, K_2) = (1, 2)$, $u_0 = 1/2$, $L_1 = L_2 = 1$ ($L(2) = 1$), $m = 2$,
  $d = 2$, $\alpha = 3/4$, $l = 1/8$, and symmetric Bernoulli i.i.d. perturbations
  (`symBernoulliSeq` on `symBernoulliProdMeasure`). All standing and local hypotheses of
  Lemma II.13 hold (with $|1 - \alpha + l| = 3/8 < 1$), yet for every $\delta_0 > 0$ and every
  $\omega$, the positive trajectory starting at $x_0 = 1 + \min(\delta_0/2, 1/8)$ satisfies the
  smallness threshold for all $s \ge 0$ while having
  $|x_{4s+2}(\omega) - K_1| = |x_{4s}(\omega) - K_1| > \frac{3}{8} |x_{4s}(\omega) - K_1|$ at
  $q = 1, \bar j = 0$.
- **Amended statements**:
  - `Papers.arxiv_2012_11086.tocCycle_between_bound` (`TOC.lean`) proves the sharp unconditional
    bound $|x_{smd + qd + \bar j}(\omega) - K_{\bar j + 1}| \le L(d)^m |x_{smd}(\omega) - K_1|$
    whenever $|x_{smd}(\omega) - K_1| \le u_0 / L(d)^m$ (which suffices for
    `Papers.arxiv_2012_11086.toc_cycle_local_stab`, Theorem II.14).
  - `Papers.arxiv_2012_11086.tocCycle_between_bound_of_ge_one` (`TOC.lean`) recovers the exact
    printed bound with $|1 - \alpha + l|^{m - 1}$ under the additional hypothesis
    $m = 1 \lor 1 \le |1 - \alpha + l|$.

### 3. Minor typographical and indexing notes

- **Assumption II.9 (Eq. (15))**: prints $f^i(x)$ on the left-hand side, while Assumption II.6
  (Eq. (12)) and the Appendix proof of Lemma II.10 use the single map application $f(x)$ around
  each cycle point $K_i$. `Papers.arxiv_2012_11086.CycleLinearExp` (`Cycles.lean`) formalizes the
  intended single-step relation $f(x)$.
- **Theorem II.18 (Section II.B.1)**: states strict inequalities $f(x) > K$ on $[K - u_0, K]$ and
  $f(x) < K$ on $[K, K + u_0]$, which cannot both hold at the fixed point $x = K$ where $f(K) = K$.
  `Papers.arxiv_2012_11086.pbc_signChange_sure_stab` and
  `Papers.arxiv_2012_11086.pbc_signChange_local_stab` (`PBC.lean`) use the non-strict inequalities
  $K \le f(x)$ on $[K - u_0, K]$ and $f(x) \le K$ on $[K, K + u_0]$ (which hold at $x = K$ and
  suffice for the proof). In the Appendix proof of Theorem II.18, the displayed expression
  $-\mathbb{E}\ln|1+\alpha|$ also omits the noise term $l\xi$, whereas the theorem statement uses
  Eq. (35).
- **Theorems II.14 and II.21 (Sections II.A.2 and II.B.2) and Eq. (28)**: Theorems II.14 and II.21
  write $\lim_{n\to\infty} x_{nd+\bar j}(\omega) = K_{\bar j}$ for $\bar j = 0, 1, \dots, d - 1$
  under 1-based cycle labels $\{K_1, \dots, K_d\}$; the corresponding phase limit is $K_{\bar j + 1}$
  (formalized via 0-indexed `cyclePt hd K j`). Similarly, Eq. (28) uses 1-indexed
  $y_s := x_{(s-1)md}$ and $\bar\xi_s := \xi_{(s-1)md}$ (referencing $\xi_0$ at $s = 1$);
  `TOC.lean` uses the 0-indexed subsequence $s \mapsto x_{smd}$ driven by the 1-indexed noise
  $s \mapsto \xi_{smd}$.

## Source & Attribution

- **Title**: Stabilization of cycles with stochastic prediction-based and target-oriented control
- **Authors**: Elena Braverman, Conall Kelly, Alexandra Rodkina
- **Copyright**: Copyright © 2020 Elena Braverman, Conall Kelly, and Alexandra Rodkina (retained
  under the source license)
- **Source**: [https://arxiv.org/abs/2012.11086](https://arxiv.org/abs/2012.11086)
  (`arXiv:2012.11086v1`; published in *Chaos*, vol. 30, 2020, 15 pp.,
  DOI `10.1063/1.5145304`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see
  Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2012_11086.lean`,
  `Papers/arxiv_2012_11086/*.lean`, and `Papers/arxiv-2012.11086/README.md`) is an AI-generated
  adaptation translating and formalizing the mathematical definitions, theorems, proofs, and
  analytical remarks from the source preprint into Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, assumptions, lemmas, theorems, and analytical
  remarks in the compiled LaTeX source (`BravKellRodk_for_arxiv.tex`,
  Sections I–II and Appendix, strictly before `\end{document}` at line 1753), plus the concrete
  population-biology maps (`rickerMap`, `logisticMap`, `maynardSmithMap`), Bernoulli parameter
  bounds, and concrete instantiations corresponding to Section III.
- **Out of scope**: The numerical trajectory simulation plots in Section III (Figures 1–7) are not
  reproduced.

## Module Structure & Source Correspondence

| Module | Compiled source coverage | Main declarations (`Papers.arxiv_2012_11086.*`) |
|:--- |:--- |:--- |
| `General.lean` | Section I (Lemma I.1, Assumption I.2), Section II preamble (Assumption II.1, Assumption II.2, Remark II.3, Theorem II.4), Appendix (Proof of Theorem II.4) | `kolmogorov_slln`, `IsBoundedIID`, `LocalLipAtZero`, `IsPulsedControlSol`, `pulsedControlSol`, `LocalControlBound`, `LocalControlBound.exists_u1_log_bound`, `pulsedControl_local_stab_of_nonneg_modulus`, `pulsedControl_global_stab_of_nonneg_modulus`, `pulsedControl_local_stab`, `pulsedControl_sure_stab` |
| `Cycles.lean` | Section II cycle theory (Assumption II.6, Remark II.7, Lemma II.8, Assumption II.9, Lemma II.10), Appendix (Proofs of Lemmas II.8 and II.10) | `cyclePt`, `IsCycle`, `CycleLocalLip`, `CycleGlobalLip`, `cycleLipConst`, `iter_lip_of_cycleLocalLip`, `iter_mul_lip_of_cycleLocalLip`, `exists_localLip_of_hasDerivAt`, `CycleLinearExp`, `cycleDerivProd`, `cycleExpRadius`, `iter_linearExp_of_cycleLinearExp`, `iter_mul_linearExp_of_cycleLinearExp`, `cycleLinearExp_one_of_hasDerivAt` |
| `Models.lean` | Remarks II.12, II.17, II.19, II.20, and Section III models (Eqs. (38)–(40)) | `symBernoulliProdMeasure`, `symBernoulliSeq`, `integral_log_abs_symBernoulliSeq`, `toc_det_regime_mem_Icc`, `toc_bernoulli_cond_of_sqrt_bounds`, `pbc_det_fails_of_gt_one`, `pbc_bernoulli_cond_of_sq_mem_Ioo`, `tendsto_pbcBernoulliLower_one`, `exists_alpha_pbcBernoulliLower_lt_one`, `rickerMap`, `logisticMap`, `maynardSmithMap`, `remark_2pbc_ricker_k1`, `remark_2pbc_ricker_k2`, `hasDerivAt_maynardSmithMap_two`, `logisticMap_twoCycle` |
| `TOC.lean` | Section II.A (Theorem II.11, Lemma II.13, Theorem II.14, Theorem II.15), Appendix (Proofs of Lemma II.13 and Theorem II.15) | `IsTocPointSol`, `toc_point_local_stab`, `toc_point_sure_stab`, `IsTocCycleSol`, `tocCycle_between_bound`, `tocCycle_between_bound_of_ge_one`, `toc_cycle_local_stab`, `toc_cycle_sure_stab`, `toc_point_global_stab`, `toc_point_global_sure_stab`, `toc_cycle_global_stab`, `toc_cycle_global_sure_stab` |
| `PBC.lean` | Section II.B (Theorem II.16, Theorem II.18, Theorem II.21), Appendix (Proof of Theorem II.18) | `IsPbcPointSol`, `pbc_point_linear_local_stab`, `pbc_signChange_sure_stab`, `pbc_signChange_local_stab`, `IsPbcCycleSol`, `pbc_cycle_linear_local_stab` |
| `Benchmarks.lean` | Concrete instantiations & Formalization Notes counterexamples | `isBoundedIID_symBernoulliSeq`, `localControlBound_benchExpandMap`, `pulsedControl_benchExpandMap_local_stab`, `toc_point_noise_stabilizes_unstable_eq`, `maynardSmith_pbc_local_stab`, `benchSignChange_pbc_local_stab`, `benchTent_toc_cycle_local_stab`, `logisticFour_pbc_cycle_local_stab`, `counterexample_toc_point_limit_zero`, `counterexample_pbc_point_limit_zero`, `counterexample_pbc_point_limit_zero_nonneg`, `counterexample_tocCycle_between_bound_factor` |
