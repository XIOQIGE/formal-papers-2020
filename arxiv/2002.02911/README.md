# Formalization of `arXiv:2002.02911v2`: Recovering the Euler Characteristic of Quantum Graphs

## Formalization Notes

The notes below record compiled claims or proof steps in Corentin Léna and Andrea Serio, *"Concrete
method for recovering the Euler characteristic of quantum graphs"* (`arXiv:2002.02911v2`,
`main.tex`) that do not hold as stated under the paper's stated
standing hypotheses, together with compiling counterexamples on canonical carriers and verified
repairs in `Papers/arxiv_2002_02911/`.

1. **False intermediate step in Section 3.2 (`main.tex`, Eq. , line 417)**:
   - **Compiled claim**: In bounding $|\widetilde{S}_J(t) - S_J(t)|$, Eq. 
     moves $|\sin((\widetilde{k}_j - k_j)\ell / (2t))|$ outside the integral while leaving
     $\sin((\widetilde{k}_j + k_j)\ell / (2t))$ inside the absolute value:
     $$\left| 2 \sum_{j \le J} \int_0^1 -2 \sin\frac{(\widetilde{k}_j - k_j)\ell}{2t} \sin\frac{(\widetilde{k}_j + k_j)\ell}{2t}\,\varphi(\ell)\,d\ell \right| \le \frac{2\delta}{t} \sum_{j \le J} \left| \int_0^1 \sin\frac{(\widetilde{k}_j + k_j)\ell}{2t}\,\varphi(\ell)\,d\ell \right|.$$
     Because $\varphi(\ell)\sin((\widetilde{k}_j + k_j)\ell / (2t))$ changes sign on $[0, 1]$, the
     un-absolved integral on the right-hand side can vanish by symmetry even while the left-hand
     side is strictly positive.
   - **Counterexample (`Papers.arxiv_2002_02911.not_approx_error_step_unguarded` in `Papers/arxiv_2002_02911/SpectralTruncation.lean`)**:
     On the connected circle graph `cycleGraph 1` ($\ell_{\min} = 1$, $k_0 = 0$, $k_1 = 2\pi$) with
     $\varphi = \mathrm{cosTestFun}$, $J = 2$, $t = 257/256 \ge 1/\ell_{\min}$, and perturbation
     $\widetilde{k}_0 = 0, \widetilde{k}_1 = 2\pi + \delta$ where $\delta = \pi/64 \le t/(8J)$, we
     have $(\widetilde{k}_1 + k_1)/(2t) = 2\pi$, so $\ell \mapsto \sin(2\pi \ell)\varphi(\ell)$ is
     antisymmetric about $\ell = 1/2$ and both integrals on the right-hand side vanish, whereas
     $|\widetilde{S}_2(t) - S_2(t)| > 0$.
   - **Repair (`Papers.arxiv_2002_02911.abs_approxTruncatedSum_sub_truncatedSum_le_integral` and `abs_approxTruncatedSum_sub_truncatedSum_le` in `Papers/arxiv_2002_02911/SpectralTruncation.lean`)**:
     Taking the absolute value inside the integral gives the valid intermediate inequality
     $|\widetilde{S}_J(t) - S_J(t)| \le \frac{2\delta}{t} \sum_{m < J} \int_0^1 |\sin(((\widetilde{k}_m + k_m)\ell)/(2t))|\varphi(\ell)\,d\ell \le \frac{2\delta J}{t}$, so the final conclusion Eq.  and Theorem 3.3 remain valid verbatim.

2. **Missing hypothesis $1 \le \alpha^*(\overline{\varepsilon}, \rho)$ in Section 4.1 (`main.tex`, Theorem 4.1 , Eqs.  and , lines 527--547)**:
   - **Compiled claim**: Theorem 4.1 states that for *all* $M > 0$, $\rho > 0$, and
     $\overline{\varepsilon} \in (0, 1)$,
     $$J^* = \min\{\lceil \beta(\overline{\varepsilon}, M, \rho, d) \rceil : d \in \{\lfloor \alpha^* \rfloor, \lceil \alpha^* \rceil\}\}, \qquad d^* = \min\{d \in \{1, \dots, \lceil \alpha^* \rceil\} : \lceil \beta(\overline{\varepsilon}, M, \rho, d) \rceil = J^*\}.$$
     When $\alpha^*(\overline{\varepsilon}, \rho) < 1$ (which holds for small $\rho$, including the
     first row of Section 5.4's Table, line 709: $\rho = 2, \overline{\varepsilon} = 1/4$),
     $\lfloor \alpha^* \rfloor \le 0$ falls outside the positive-integer optimization domain
     $\mathbb{N}_+$: at $\rho = 2, \overline{\varepsilon} = 1/4$ we have $0 < \alpha^* < 1$, so
     $\lfloor \alpha^* \rfloor = 0 \notin \mathbb{N}_+$ hits the singular point $2d = 0$ outside the
     $(0, \infty)$ domain of $\beta$ (where $\lim_{\alpha \to 0^+} \beta(1/4, 1, 2, \alpha) = +\infty$);
     and when $\alpha^* < 0$ (e.g. $M = 1, \rho = 1/4, \overline{\varepsilon} = 1/2$), the
     candidate set $\{1, \dots, \lceil \alpha^* \rceil\}$ in  is empty, while at
     the nonzero well-defined integer $d = \lfloor \alpha^* \rfloor = -1$ ($2d = -2 \ne 0$)
     Eq.  yields $\lceil \beta(1/2, 1, 1/4, -1) \rceil \le 1 < 2 \le J^*$.
   - **Counterexamples (`Papers.arxiv_2002_02911.not_thm_opt_d_unguarded` in `Papers/arxiv_2002_02911/Benchmarks.lean` and `Papers.arxiv_2002_02911.cycleGraph_table54_erratum` in `Papers/arxiv_2002_02911/Section5Recovery.lean`)**:
     Disproves  at $M = 1, \rho = 1/4, \overline{\varepsilon} = 1/2$ on the
     well-defined nonzero candidate $d = \lfloor \alpha^* \rfloor = -1$ (together with emptiness of
     $\{1, \dots, \lceil \alpha^* \rceil\}$ in ), and proves that Table 5.4's
     parameter tuple $M = 1, \rho = 2, \overline{\varepsilon} = 1/4$ realized by `cycleGraph 1`
     satisfies $0 < \alpha^*(1/4, 2) < 1$, $\lfloor \alpha^*(1/4, 2) \rfloor = 0 \notin \mathbb{N}_+$,
     and $\lim_{\alpha \to 0^+} \beta(1/4, 1, 2, \alpha) = +\infty$.
   - **Repair (`Papers.arxiv_2002_02911.thm_opt_d_of_one_le_alphaStar` and `thm_opt_d_repaired` in `Papers/arxiv_2002_02911/Benchmarks.lean`)**:
     Assuming $1 \le \alpha^*(\overline{\varepsilon}, \rho)$ validates Eqs.  and
      verbatim (`thm_opt_d_of_one_le_alphaStar`), and clamping the candidate
     orders to $d_1 = \max(1, \lfloor \alpha^* \rfloor)$ and $d_2 = \max(1, \lceil \alpha^* \rceil)$
     makes the closed-form solution valid globally for all $M, \rho, \overline{\varepsilon} > 0$
     (`thm_opt_d_repaired`).

## Source & Attribution

- **Title**: *Concrete method for recovering the Euler characteristic of quantum graphs*
- **Author(s)**: Corentin Léna, Andrea Serio
- **Copyright**: Copyright © 2020 Corentin Léna, Andrea Serio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.02911 (`arXiv:2002.02911v2`, compiled from `arXiv:2002.02911v2`); DOI: https://doi.org/10.1088/1751-8121/ab95c1; *Journal of Physics A: Mathematical and Theoretical* (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical theory and concrete graph recovery results of
Corentin Léna and Andrea Serio (`arXiv:2002.02911v2`) in Lean 4 inside
`namespace Papers.arxiv_2002_02911`, built on canonical metric-graph, periodic-orbit,
Kirchhoff-spectrum, and trace-formula carriers in `PaperLib.Analysis.MetricGraph.*`.

## Module Map

| Module | Paper Coverage | Main Declarations |
| --- | --- | --- |
| `Papers/arxiv_2002_02911.lean` | Umbrella export | Public re-export of all 11 modules |
| `Papers/arxiv_2002_02911/TestFunctions.lean` | §2.1–2.2 (`\mathcal{T}`, $F_\varphi$, $\psi$) | `fourierWave`, `fourierWaveReal`, `rescaleTestFun`, `testMajorant`, `IsAdmissibleTestFun`, `triTestFun` |
| `Papers/arxiv_2002_02911/CosinePowerFamily.lean` | §2.2, §4.1, App. B ($\varphi_d$, $C_d$) | `cosPowConst`, `cosPowTestFun`, `cosTestFun`, `fourierWaveReal_cosPowTestFun`, `isAdmissibleTestFun_cosPowTestFun` |
| `Papers/arxiv_2002_02911/GraphModels.lean` | §1.2, §3.1, §5.2–5.3 | `attachLoop`, `lassoGraph`, `lassoUnit`, `completeGraph`, `k5Graph`, `k7Graph`, `k5PendantGraph`, `k33Graph` |
| `Papers/arxiv_2002_02911/MollifierRegularization.lean` | App. A ($\theta_n * \varphi \in \mathcal{S}(\mathbb{R})$) | `mollifierKernel`, `mollifyTestFun`, `mollifySchwartz`, `tendsto_mollifyTestFun` |
| `Papers/arxiv_2002_02911/SmallLoopPerturbation.lean` | §1.2, §3.1 ($\ell_{\min}$ necessity) | `forall_eps_exists_attachLoop_eigenfreqs_close` |
| `Papers/arxiv_2002_02911/SpectralTruncation.lean` | §3.1–3.2 ($S_J, R_J, \mathcal{E}_\varphi, \widetilde{S}_J$) | `truncatedSum`, `spectralRemainder`, `exactErrorBound`, `approxTruncatedSum`, `abs_approxTruncatedSum_sub_truncatedSum_le_integral`, `not_approx_error_step_unguarded` |
| `Papers/arxiv_2002_02911/TraceFormula.lean` | §2.1–2.2, App. A (`prp:exact`, `cor:exact`, `eq:chi_tr`, `eq:chi_cos`) | `kirchhoffSpectralDist_norm_le`, `minOrbitLength_observation`, `mollified_trace_identity`, `traceFormula_admissible_tsum`, `eulerChar_eq_spectralSeries_rescale`, `tendsto_spectralSeries_rescaleTestFun`, `eulerChar_eq_tri_tsum`, `eulerChar_eq_cos_tsum_of_ne_two_pi` |
| `Papers/arxiv_2002_02911/OptimalOrder.lean` | §4.1 ($\varepsilon$, $\beta$, $\alpha^*$) | `remUpperBound`, `optBeta`, `alphaStar`, `IsFeasibleOrder`, `strictAntiOn_optBeta`, `strictMonoOn_optBeta`, `exists_optJ_optD` |
| `Papers/arxiv_2002_02911/Benchmarks.lean` | §4.1, §5.2, §5.4 (`thm:opt_d`, Table 5.4) | `not_thm_opt_d_unguarded`, `thm_opt_d_of_one_le_alphaStar`, `thm_opt_d_repaired`, `optJ_optD_lassoUnit`, `optJ_optD_k5Graph`, `optJ_optD_k7Graph` |
| `Papers/arxiv_2002_02911/EulerRecovery.lean` | §3.1–3.2, §4.1 (`thm:estimate_exact`, `thm:estimate_approx`, `eq:eps_pre`) | `minEigCountExact`, `thm_estimate_exact`, `exists_attachLoop_eulerChar_ne_and_truncatedSum_close`, `totalLen_le_of_card_bEdge_le`, `minEigCountApprox`, `maxFreqError`, `thm_estimate_approx`, `abs_spectralRemainder_cosPowTestFun_le_remUpperBound`, `recovery_cosPowTestFun_of_isFeasibleOrder` |
| `Papers/arxiv_2002_02911/Section5Recovery.lean` | §5.2–5.4 | `recovery_lassoUnit`, `recovery_k5Graph`, `recovery_k7Graph`, `comparisonGraphs_eulerChar`, `optJ_sub_M_and_optD_independent_of_M`, `lassoGraph_large_variance_dStar_ge_two`, `equilateral_noloop_dStar_ge_two`, `cycleGraph_table54_erratum` |

### Reusable Upstream Modules (`PaperLib.Analysis.MetricGraph.*`)

Canonical metric-graph spectrum, periodic-orbit, and trace-formula foundations reside in:
- `PaperLib.Analysis.MetricGraph.PeriodicOrbit`
- `PaperLib.Analysis.MetricGraph.OrbitScattering`
- `PaperLib.Analysis.MetricGraph.DirichletInterval`
- `PaperLib.Analysis.MetricGraph.KirchhoffSpectrum`
- `PaperLib.Analysis.MetricGraph.CanonicalSpectra`
- `PaperLib.Analysis.MetricGraph.PeriodicSpectra`
- `PaperLib.Analysis.MetricGraph.KurasovTraceFormula`

## Scope

- All formalized definitions, lemmas, propositions, theorems, and corollaries are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems (including the unconditional proof of `MetricGraph.kurasov_nowaczyk_trace_formula` in `PaperLib.Analysis.MetricGraph.KurasovTraceFormula`).
- Two compiled mathematical inaccuracies in `arXiv:2002.02911v2` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.
- The paper's Mathematica GUI/plotting implementation and Monte Carlo uniform noise simulations in Section 5.1–5.3 (`main.tex` lines 608–685) are engineering/numerical workflow descriptions rather than mathematical theorems and are not reproduced as software UI/RNG code; all analytical recovery theorems for the benchmark graphs (`lassoUnit`, `k5Graph`, `k7Graph`, `k5PendantGraph`, `k33Graph`) and exact/approximate spectrum error bounds are formalized.
