# `arxiv-2012.15585`: Dynamical Characterization of Antiviral Effects in COVID-19

## Overview

This directory formalizes in Lean 4 the mathematical definitions, dynamical systems, theorems,
remarks, patient parameterizations, and technical appendix lemmas of:

- **Title**: *Dynamical Characterization of Antiviral Effects in COVID-19*
- **Authors**: Pablo Abuin, Alejandro Anderson, Antonio Ferramosca, Esteban A. Hernandez-Vargas,
  and Alejandro H. Gonzalez
- **Preprint**: `arXiv:2012.15585v1` (`math.DS`, 2020-12-31),
  https://arxiv.org/abs/2012.15585

All declarations reside in `namespace Papers.arxiv_2012_15585`, built on canonical shared ODE,
comparison, measure-theoretic, and Lambert-$W$ carriers from `Mathlib`, `TauCeti`, and
`PaperLib`. All results are proved without `sorry` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module Map

- [Papers/arxiv_2012_15585.lean](Papers/arxiv_2012_15585/): Umbrella import module exporting the
  full formalization.
- [Model.lean](Papers/arxiv_2012_15585/Model.lean): Section 2 three-state target-cell-limited ODE model on
  `EuclideanSpace ℝ (Fin 3)`, kinetic rate structure `TargetCellRates`, state regions `stateSetX`
  and `activeStateSetX`, global well-posedness and forward invariance (`existsUnique_untreatedSol`,
  `untreatedSol`), reproduction numbers (`reprodNumber`, `basicReprodNumber`, `treatedReprodNumber`),
  critical thresholds (`criticalTargetCells`, `criticalInhibitP`, `criticalInhibitBeta`),
  spreadability/clearance (`Spreads`, `Cleared`), and conserved first integral.
- [Asymptotics.lean](Papers/arxiv_2012_15585/Asymptotics.lean): Section 3.1 equilibrium partition (`equilSet`,
  `stableEquilSet`, `unstableEquilSet`), global convergence to `(U_∞, 0, 0)`, Lambert-$W$
  final-size formula `finalTargetCells` (Theorem 3.1), pointwise equilibrium
  stability/instability, and limits and monotonicity of `finalTargetCells` (Property 1).
- [Stability.lean](Papers/arxiv_2012_15585/Stability.lean): Continuation of Section 3.1 (Theorem 3.1):
  pointwise Lyapunov stability of `(U_c, 0, 0) ∈ unstableEquilSet` (`lyapunovStable_criticalTargetCells`),
  set-level Lyapunov stability of `stableEquilSet` (`lyapunovStable_set_stableEquilSet`), set-level
  Lyapunov instability of `unstableEquilSet` (`not_lyapunovStable_set_unstableEquilSet`),
  pointwise-limit minimality on `stateSetX \ equilSet`, and analysis of `puncturedStableEquilSet`
  (`stableEquilSet \ {0}`) and nonexistence of an open `stateSetX`-neighborhood of attraction.
- [VirusBehavior.lean](Papers/arxiv_2012_15585/VirusBehavior.lean): Section 3.2 higher-derivative viral-load identities,
  subcritical clearance (Remark 3), positive spreadability correction
  threshold `spreadabilityLowerBound` (Remark 2), non-necessity of
  $\mathcal{R}_0 < 1$ for viral clearance, conserved-integral spreadability criterion, and full
  ordered-peak characterization `virus_behavior_from_infection` (Theorem 3.2).
- [QssModel.lean](Papers/arxiv_2012_15585/QssModel.lean): Section 3.2 Remark 4 two-state
  quasi-steady-state (QSS) reduced ODE on `EuclideanSpace ℝ (Fin 2)` (`qssSol`), global
  well-posedness, first integral, Lambert-$W$ asymptotic target-cell limit, unique peak time
  `qssPeakTime` and peak height `qss_virusLoad_at_peak`, exact integral representation
  `qssPeakTimeIntegral` (Appendix 1, Lemma 1), zero-load blow-up, and small-$V_0$
  monotonicity in $\mathcal{R}$.
- [Antiviral.lean](Papers/arxiv_2012_15585/Antiviral.lean): Section 4.1 step-inhibition schedule `stepInhibit`, piecewise
  treated three-state and QSS trajectories (`treatedSol`, `qssTreatedSol`), QSS peak-time semiflow
  decomposition, effectiveness predicates (`TreatmentEffective`, `TreatmentIneffective`,
  Definition 4), monotonicity of critical inhibition thresholds,
  Theorem 4.1 items (i)–(ii) for both $\eta_p$ and $\eta_\beta$ across the
  QSS reduced system and the exact three-state ODE (repaired with the initial-jump threshold
  $p(1-\eta_p)I(t_{tr}) \le c V(t_{tr})$ and local/interval peak at $t_{tr}$), plus compiling
  counterexamples for pure $\eta_\beta$ and pure $\eta_p$ in the exact three-state model.
- [AntiviralDelay.lean](Papers/arxiv_2012_15585/AntiviralDelay.lean): Continuation of Section 4.1 (Theorem 4.1
  items (iii)–(iv)) for sub-threshold antiviral treatment under the QSS model:
  unique post-treatment peak strictly after $t_{tr}$, rescaling and joint continuity of `qssPeakTime`,
  the repaired small-$V_0$ early-treatment delay and sub-threshold peak-time ordering theorems, and
  compiling boundary ($\eta = 0$) and large-$V_0$ reversal counterexamples.
- [AntiviralCombined.lean](Papers/arxiv_2012_15585/AntiviralCombined.lean): Section 4.1 post-treatment dead-cell fraction
  `deadCellFraction`, treated-vs-untreated reduction (`deadCellFraction_treated_lt_untreated`,
  `treatedSol_deadCellFraction_tendsto_lt_untreated`), and disproof of printed $K(t_{tr})$;
  Section 4.2 combined-drug effective region `combinedEffectiveRegion` ($\mathcal{H}^c(t_{tr})$),
  partition into single-drug and synergistic subregions, and Figure 4 benchmark; Section 6
  viral-kinetics metrics `peakViralReduction` ($\Delta V$) and `infectionDuration` ($DI$), general
  QSS peak-load reduction `qss_antiviral_peak_reduction` across $[0, 1)^2 \setminus \{(0, 0)\}$ and
  both super- and sub-threshold regimes with monotonicity wrt both $\eta_p$ and $\eta_\beta$, and
  exact delayed-treatment peak-load difference.
- [PeakTimeApprox.lean](Papers/arxiv_2012_15585/PeakTimeApprox.lean): Appendix 1 (Lemma 1) explicit
  rational/logarithmic approximation formulas `approxTargetCells`, `approxK1`, `approxK2`,
  `approxPeakTime`, and `approxBoundF` with exact derivatives, asymptotic sign analysis, and
  counterexample to the printed coefficient-`2` expansion.
- [Patients.lean](Papers/arxiv_2012_15585/Patients.lean): Section 5 RMSLE parameter-estimation objective `rmsle`, fitted
  kinetic rates for COVID-19 Patients A–I (`patientARates`–`patientIRates`) and the Figure 2
  benchmark (`fig2Rates`), exact rational values and interval bounds for $\mathcal{U}_c$ and
  $\mathcal{R}_0$, Section 6.2 inhibition thresholds for Patients B and E, joint non-vacuity
  witnesses instantiating Theorems 3.1 (`fig2_equilibrium_stability_witness`), 3.2, 4.1 (including
  both QSS and exact three-state `fig2_threeState_inhibitP_effective_witness`), and Sections 4.2/6
  on Patients A (with true `initialConstant` dead-cell reduction and QSS peak reduction), B, E, and
  `fig2Rates`, plus counterexample witnesses (`fig2_pure_inhibitBeta_not_localMax_witness`,
  `fig2_pure_inhibitP_not_localMax_witness`, and `finalTargetCells_minus_sign_ne_limit`).
- `## Formalization Notes`: Mathematical discrepancies identified in `arXiv:2012.15585v1`, each
  backed by a compiling Lean counterexample.

## Scope

All modules formalize the compiled mathematical content of `ms.tex`
(through `\end{document}` at line 1057) under standard Lean axioms. Numerical simulation plots
(Figures 1–13) and experimental patient viral-load curve fitting runs via Differential Evolution
in Sections 5–6 are empirical numerical experiments rather than mathematical theorems; the exact
RMSLE cost function, patient rate parameters, analytical metrics ($\Delta V$, $DI$, dead-cell
fraction, peak-load formulas), and qualitative regime conclusions on Patients A, B, and E are
formalized. In particular, the analytical treated-vs-untreated viral peak reduction theorem
(`qss_antiviral_peak_reduction`) is proved in full generality under the QSS reduced system of
Section 3.2 (Remark 4) and Appendix 1 (Lemma 1) used throughout the paper's peak-load proofs,
while the analogous peak inequality for the exact non-QSS three-state ODE Eq. (4.1)
is illustrated in Section 6 simulations rather than derived analytically in `ms.tex`. Eight
mathematical discrepancies in `arXiv:2012.15585v1` are recorded in `## Formalization Notes` with
amended theorems and verified Lean counterexamples.

## Formalization Notes

Source: Pablo Abuin, Alejandro Anderson, Antonio Ferramosca, Esteban A. Hernandez-Vargas, and
Alejandro H. Gonzalez, *"Dynamical Characterization of Antiviral Effects in COVID-19"*,
`arXiv:2012.15585v1` (`ms.tex`).

1. **Section 3.1, Eq. (3.4) (`ms.tex` lines 399–402) — Sign of $V_0$ in $K_0$ and range of Lambert $W$**:
   The paper defines
   $$K_0 = \frac{\beta}{c}\left(\frac{p}{\delta} I_0 - V_0\right)$$
   and states $W(-\mathcal{R}_0 e^{-(\mathcal{R}_0 + K_0)}) \in (0, 1)$ for positive $\mathcal{R}_0, K_0$.
   Integrating the conserved first integral
   $$U(t) + I(t) + \frac{\delta}{p} V(t) - U_c \ln U(t) = U_0 + I_0 + \frac{\delta}{p} V_0 - U_c \ln U_0$$
   to the healthy limit $(U_\infty, 0, 0)$ yields
   $$\frac{U_\infty}{U_c} - \ln\frac{U_\infty}{U_c} = \mathcal{R}_0 + \frac{\beta}{c}\left(\frac{p}{\delta} I_0 + V_0\right) - \ln \mathcal{R}_0,$$
   so $K_0 = \frac{\beta}{c}\left(\frac{p}{\delta} I_0 + V_0\right) > 0$ has a **plus** sign on $V_0$, and the principal Lambert branch satisfies $-W_0(-\mathcal{R}_0 e^{-(\mathcal{R}_0 + K_0)}) \in (0, 1)$ (so $W_0(-\mathcal{R}_0 e^{-(\mathcal{R}_0 + K_0)}) \in (-1, 0)$ is strictly negative). On the paper's benchmark (`fig2Rates` with $U_0 = 3, I_0 = 0, V_0 = 0.1$), `Papers.arxiv_2012_15585.finalTargetCells_minus_sign_ne_limit` (in `Patients.lean`) proves that the printed $-V_0$ formula disagrees strictly with the $t \to \infty$ limit of the ODE solution and that the Lambert-$W$ factor lies strictly below $0$ and outside $(0, 1)$.

2. **Section 3.2, Property 1(ii) (`ms.tex` line 417) — Fixed-$V_0$ limit as $U_0 \to U_c$**:
   The statement writes $U_\infty \to U_c$ when $U_0 \to U_c$ with $V_0 > 0$ small enough. For any fixed $V_0 > 0$, $K_0 = (\beta / c) V_0 > 0$ makes $\lim_{U_0 \to U_c} U_\infty(U_0, 0, V_0) = U_\infty(U_c, 0, V_0) < U_c$ strictly (`Papers.arxiv_2012_15585.not_tendsto_finalTargetCells_critical_of_pos_virusLoad` in `Asymptotics.lean`). The limit $U_\infty \to U_c$ holds jointly as $(U_0, V_0) \to (U_c, 0^+)$ (`Papers.arxiv_2012_15585.tendsto_finalTargetCells_joint_critical` in `Asymptotics.lean`).

3. **Section 4.1, Theorem 4.1 (`ms.tex` lines 572–614) and Appendix 1, Lemma 1 (`ms.tex` lines 919–923)**:
   - **Three-state model under pure $\eta_\beta$, pure $\eta_p$, or zero-inhibition boundary (`ms.tex` lines 538–539, 575–582)**: In the full three-state ODE Eq. (4.1), pure infection-rate inhibition $\eta_\beta > \eta_\beta^c(t_{tr})$ ($\eta_p = 0$) leaves $\dot{V}(t_{tr}^+) = p I(t_{tr}) - c V(t_{tr}) = \dot{V}(t_{tr}^-) > 0$ unchanged whenever the untreated viral load is strictly increasing at $t_{tr}$, so $V(t)$ continues rising past $t_{tr}$ and does not attain a local maximum at $t_{tr}$ (`Antiviral.treatedSol_not_localMax_at_treatment_of_pure_inhibitBeta`, instantiated at `fig2Rates` in `Patients.fig2_pure_inhibitBeta_not_localMax_witness`). Similarly, for pure replication-rate inhibition $\eta_p > \eta_p^c(t_{tr})$ ($\eta_\beta = 0$) at $t_{tr} \in (\check{t}_V, \hat{t}_V)$, the post-treatment right derivative $\dot{V}_{tr}(t_{tr}^+) = p(1 - \eta_p)I(t_{tr}) - c V(t_{tr})$ remains strictly positive whenever $\eta_p < 1 - c V(t_{tr})/(p I(t_{tr}))$; near $t_c$ (where $\eta_p^c(U(t_c)) = 0$ and $\dot{V}(t_c) > 0$ makes $c V(t_c) < p I(t_c)$), the open band $(\eta_p^c(U(t_{tr})), 1 - c V(t_{tr})/(p I(t_{tr})))$ is nonempty, so super-threshold $\eta_p > \eta_p^c(t_{tr})$ alone yields neither a local maximum at $t_{tr}$ nor strict decrease on $[t_{tr}, \infty)$ (`Antiviral.treatedSol_not_localMax_at_treatment_of_pure_inhibitP`, proved universally for every spreading three-state trajectory in `Antiviral.exists_pure_inhibitP_not_localMax_of_spreads` and instantiated at `fig2Rates` in `Patients.fig2_pure_inhibitP_not_localMax_witness`). Adding the initial-jump threshold $p(1 - \eta_p) I(t_{tr}) \le c V(t_{tr})$ yields the repaired exact three-state effectiveness theorems (`Antiviral.threeState_virusLoad_strictAnti_of_gt_criticalInhibitP`, `Antiviral.threeState_antiviral_localMax_of_gt_criticalInhibitP`, and `Antiviral.threeState_antiviral_effective_of_gt_criticalInhibitP`, jointly verified non-vacuous on `fig2Rates` in `Patients.fig2_threeState_inhibitP_effective_witness`), while under the paper's QSS proof approximation Eq. (3.5), item (i) holds directly for both $\eta_p$ and $\eta_\beta$. Likewise, at $\eta_p = \eta_\beta = 0$ (included in `[0, 1)`), $\hat{t}_{V,tr} = \hat{t}_V$ (`AntiviralDelay.qssTreatedPeakTime_eq_untreated_of_zero`), so strict delay requires $\eta_p > 0$ (or $\eta_\beta > 0$).
   - **Small-$V_0$ requirement in items (iii)–(iv) and Lemma 1 (`ms.tex` lines 581–585, 922)**: Even in the QSS reduced system Eq. (3.5), sub-threshold treatment ($\eta_p < \eta_p^c(t_{tr})$) does not universally satisfy $\hat{t}_{V,tr} > \hat{t}_V$ for arbitrary $V_0 > 0$: on `fig2Rates` with $U_0 = 3, V_0 = 10, \eta_p = 1/3 < 2/3 = \eta_p^c(3)$, every treatment time $t_{tr} \in (0, \hat{t}_V)$ with $1/3 < \eta_p^c(U(t_{tr}))$ gives $\hat{t}_{V,tr} < \hat{t}_V$ (`AntiviralDelay.qssTreatedPeakTime_lt_untreated_counterexample`). Similarly, in the explicit Appendix 1 approximation `approxPeakTime`, $\partial \hat{t}_{V,tr} / \partial \mathcal{R}$ changes sign from negative at small $V(t_{tr})$ (`PeakTimeApprox.exists_deriv_approxPeakTime_neg_of_small_virusLoad`) to strictly positive for large $V(t_{tr})$ (`PeakTimeApprox.exists_deriv_approxPeakTime_pos_of_large_virusLoad`). Restricting $V_0$ to a sufficiently small interval $(0, v_*)$ yields the repaired items (iii)–(iv) (`AntiviralDelay.qss_antiviral_early_delay_inhibitP`, `AntiviralDelay.qss_antiviral_early_delay_inhibitBeta`, `AntiviralDelay.qss_antiviral_subthreshold_order_inhibitP`, `AntiviralDelay.qss_antiviral_subthreshold_order_inhibitBeta`).
   - **Typo in Lemma 1 statement (`ms.tex` lines 922, 927)**: Line 922 writes $\eta_p > \eta_p^c$ and line 927 writes $\mathcal{R}(t_{tr}) \in (\mathcal{R}(t_{tr}^-), 1)$, whereas the sub-threshold regime analyzed in the lemma is $\eta_p < \eta_p^c$ with $\mathcal{R}(t_{tr}) \in (1, \mathcal{R}(t_{tr}^-))$.

4. **Section 4.1, Eq. (4.8) (`ms.tex` line 633) — Formula for $\mathcal{K}(t_{tr})$**:
   Line 633 prints
   $$\mathcal{K}(t_{tr}) = \frac{\beta}{c}\left(\frac{p(1 - \eta_p)}{\delta} I(t_{tr}) - V(t_{tr})\right) = \mathcal{R}(t_{tr}) I(t_{tr}) - \frac{\beta}{c} V(t_{tr}),$$
   repeating the minus sign on $V(t_{tr})$ and omitting division by $U(t_{tr})$ in $\mathcal{R}(t_{tr}) I(t_{tr}) / U(t_{tr})$ (when $\eta_\beta = 0$). `AntiviralCombined.deadCellFraction_printedK_ne_true` verifies on `combinedBenchmarkRates` (`fig2Rates`) at $(U(t_{tr}), I(t_{tr}), V(t_{tr})) = (3, 1, 0.1)$, $\eta_p = 0.5$ that both printed $\mathcal{K}$ expressions disagree with the exact initial constant and yield distinct dead-cell fractions.

5. **Section 4.2, Combined-effect boundary (`ms.tex` line 647)**:
   Line 647 claims that every pair $(\eta_\beta, \eta_p) \notin \mathcal{H}^c(t_{tr})$ fulfills $\mathcal{R}(t_{tr}) > 1$. Because $\mathcal{H}^c(t_{tr})$ is defined by strict inequality, boundary points satisfying $\mathcal{R}(t_{tr}) = 1$ (such as $(\eta_\beta^c(U(t_{tr})), 0)$ when $U_c < U(t_{tr})$) lie in $[0, 1)^2 \setminus \mathcal{H}^c(t_{tr})$ with $\mathcal{R}(t_{tr}) = 1$ (`AntiviralCombined.criticalInhibitBeta_zero_notMem_combinedEffectiveRegion`).

6. **Section 6.2, Delayed-treatment QSS peak-load difference (`ms.tex` line 845)**:
   Line 845 omits the inhibition factor $(1 - \eta_p)$ in $V(\hat{t}_{V,tr})$ and states $V(\hat{t}_{V,tr2}) - V(\hat{t}_{V,tr1}) = V(t_{tr2}) - V(t_{tr1})$. Using the exact QSS peak formula `qss_virusLoad_at_peak` and the untreated QSS first integral, `AntiviralCombined.qss_delayed_peakLoad_sub_eq` proves that the exact difference is $(p \eta_p / c)(U(t_{tr1}) - U(t_{tr2}))$, which is strictly smaller than $V(t_{tr2}) - V(t_{tr1})$ (`AntiviralCombined.qss_delayed_peakLoad_sub_lt_virusLoad_sub`, instantiated on `fig2Rates` in `qss_delayed_peakLoad_sub_ne_virusLoad_sub_counterexample`).

7. **Appendix 1, unnumbered displays (`ms.tex` lines 1019–1027) — Expansion coefficient**:
   Substituting the unnumbered Appendix 1 definitions and $\mathcal{R}$-derivatives of $k_1$ and $k_2$ into $-\frac{k_2}{k_1}\frac{\partial k_1}{\partial \mathcal{R}}(\frac{\partial k_2}{\partial \mathcal{R}})^{-1}$ gives
   $$\frac{-2(1 - \mathcal{R})^2 + 3\frac{\beta}{\delta}V(1 - \mathcal{R}) - \left(\frac{\beta}{\delta}V\right)^2}{(1 - \mathcal{R})^2 + \frac{\beta}{\delta}\mathcal{R}V},$$
   with numerator cross-term $+3(\beta/\delta)V(1 - \mathcal{R})$ rather than the printed $+2(\beta/\delta)V(1 - \mathcal{R})$. `PeakTimeApprox.deriv_approxPeakTime_lt_zero_iff` proves the exact equivalence with coefficient `3`, and `PeakTimeApprox.approxBoundFPaper_counterexample` proves that at $\mathcal{R} = 10$ and $V = 24/5$ on `fig2Rates`, $(\beta/\delta)V$ satisfies the printed coefficient-`2` bound even though $\partial \hat{t}_{V,tr}/\partial \mathcal{R} > 0$.

8. **Section 3.1, Theorem 3.1 (`ms.tex` lines 376–385, 393) — Boundary equilibrium stability, strict attracting subset, and state-space neighborhood of attraction**:
   - **Boundary point $(\mathcal{U}_c, 0, 0) \in \mathcal{X}_s^2$**: Line 379 states that $\mathcal{X}_s^2 = [\mathcal{U}_c, \infty) \times \{0\} \times \{0\}$ (`unstableEquilSet`) is unstable. While every supercritical point $(U_s, 0, 0)$ with $U_s > \mathcal{U}_c$ is pointwise unstable (`Asymptotics.not_stable_unstableEquilSet`) and $\mathcal{X}_s^2$ as a set is set-level Lyapunov unstable (`Stability.not_lyapunovStable_set_unstableEquilSet`), the boundary equilibrium $(\mathcal{U}_c, 0, 0) \in \mathcal{X}_s^2$ is pointwise Lyapunov stable on $\mathbb{X}$ (`Stability.lyapunovStable_criticalTargetCells`, proved via the conserved nonnegative Lyapunov function $U - \mathcal{U}_c - \mathcal{U}_c \ln(U/\mathcal{U}_c) + I + (\delta/p)V$).
   - **Strict subset attracting $\mathcal{X}$ and sharing `infDist`**: Theorem 3.1 and line 393 assert that $\mathcal{X}_s^1 = [0, \mathcal{U}_c) \times \{0\} \times \{0\}$ (`stableEquilSet`) is the smallest asymptotically stable set with domain of attraction $\mathcal{X}$ (`activeStateSetX`) and that no proper subset is asymptotically stable. While $\mathcal{X}_s^1$ is minimal for pointwise attraction of $\mathbb{X} \setminus \mathcal{X}_s$ (`Stability.stableEquilSet_minimal_attractor_of_notMem_equilSet`, because trajectories starting at $U_0 = 0$ with $I_0 + V_0 > 0$ converge to $(0, 0, 0)$), every trajectory starting in $\mathcal{X}$ converges pointwise into the strict relatively open (and dense) subset $S_0 := \mathcal{X}_s^1 \setminus \{(0, 0, 0)\}$ (`Stability.puncturedStableEquilSet_ssubset_stableEquilSet`, `Stability.exists_tendsto_puncturedStableEquilSet_of_mem_activeStateSetX`) because $U_\infty > 0$ whenever $U_0 > 0$. Moreover, `Metric.infDist · (puncturedStableEquilSet r) = Metric.infDist · (stableEquilSet r)` everywhere (`Stability.infDist_puncturedStableEquilSet_eq`), so $S_0$ has identical set-level Lyapunov stability and `infDist` attraction even on $\mathbb{X} \setminus \mathcal{X}_s$ (`Stability.lyapunovStable_set_puncturedStableEquilSet`, `Stability.tendsto_infDist_puncturedStableEquilSet_zero_of_notMem_equilSet`).
   - **No open $\mathbb{X}$-neighborhood of attraction**: Because supercritical stationary equilibria $(\mathcal{U}_c + \eta, 0, 0) \in \mathbb{X}$ lie arbitrarily close to $\mathcal{X}_s^1$, $\mathcal{X}_s^1$ admits no uniform $\delta$-neighborhood of attraction in $\mathbb{X}$ (`Stability.not_uniformlyAttracting_stableEquilSet_in_stateSetX`). All parts are instantiated on `fig2Rates` in `Patients.fig2_equilibrium_stability_witness`.

## Source & Attribution

- **Title**: *Dynamical Characterization of Antiviral Effects in COVID-19*
- **Author(s)**: Pablo Abuin, Alejandro Anderson, Antonio Ferramosca, Esteban A. Hernandez-Vargas,
  Alejandro H. Gonzalez
- **Copyright**: Copyright © 2020 Pablo Abuin, Alejandro Anderson, Antonio Ferramosca,
  Esteban A. Hernandez-Vargas, Alejandro H. Gonzalez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.15585 (`arXiv:2012.15585v1`); arXiv math.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md`
  file are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.
