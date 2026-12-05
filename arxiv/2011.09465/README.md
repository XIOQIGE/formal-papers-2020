# Detecting Hierarchical Changes in Latent Variable Models (`arXiv:2011.09465v1`)

Lean 4 formalization of Shintaro Fukushima and Kenji Yamanishi, *Detecting Hierarchical Changes in Latent Variable Models* (`arXiv:2011.09465v1`).

## Formalization Notes

During the formalization of Shintaro Fukushima and Kenji Yamanishi, *Detecting Hierarchical Changes in Latent Variable Models* (`arXiv:2011.09465v1`), two displayed formulas in Section 4 (`4_Theory_for_Making_Reliable_Alarms.tex`) were found to require minor corrections to hold as stated under the paper's standing assumptions. Both discrepancies are proved via explicit Lean 4 counterexamples and paired with sharp amended theorems in `Papers/arxiv_2011_09465/ReliableAlarms.lean` and `Papers/arxiv_2011_09465/ThresholdSelection.lean`.

### 1. Missing Model Code-Length $+ L(M)$ in the Type II Error Bound (`eq:type2`)

- **Location**: Section 4.1, Theorem 4.1 (`theorem:error_probabilities_for_dnml_change_test`, equation `eq:type2` and lines 174–180 of `4_Theory_for_Making_Reliable_Alarms.tex`).
- **Note**: Theorem 4.1 defines the reference distribution $f_{\mathrm{NML}}$ using the unpenalized minimum code-length $\min_M L_{\mathrm{NML}}(\bm{x}_{(t)}, \bm{z}_{(t)}; M)$:
  $$f_{\mathrm{NML}}(\bm{x}_{(t)}, \bm{z}_{(t)}) \mydef \frac{2^{-\min_M L_{\mathrm{NML}}(\bm{x}_{(t)}, \bm{z}_{(t)}; M)}}{\sum_{\bm{x}, \bm{z}} 2^{-\min_M L_{\mathrm{NML}}(\bm{x}, \bm{z}; M)}},$$
  and states the Type II error bound
  $$\delta_2 \le \exp\left(-n \left(d(f_{\mathrm{NML}}, f_{M_{1 \ast 2}}) - \frac{\ell(M_1^\ast, M_2^\ast, \epsilon)}{2n}\right)\right)$$
  with $\ell(M_1^\ast, M_2^\ast, \epsilon) = \log(C(M_1^\ast) C(M_2^\ast)) + L(M_1^\ast, M_2^\ast) + 2h\epsilon$. However, when the unpenalized minimum over $M$ is used, the partition function $Z_{\mathrm{DNML}} = \sum_{x, z} \exp(-\min_M L_{\mathrm{DNML}}(x, z; M))$ can exceed $1$ (in general $1 \le Z_{\mathrm{DNML}} \le |\mathcal{M}|$), whereas the penalized partition function $Z_{\mathrm{MDL}} = \sum_{x, z} \exp(-\min_M \{L_{\mathrm{DNML}}(x, z; M) + L(M)\})$ satisfies $Z_{\mathrm{MDL}} \le 1$ whenever $L(M)$ satisfies Kraft's inequality. Omitting $+ L(M)$ in the exponent of $f_{\mathrm{NML}}$ (without adding $\log Z_{\mathrm{DNML}}$ to $\ell$) can violate the stated inequality.
- **Counterexample & Repair (`Papers/arxiv_2011_09465/ReliableAlarms.lean`)**:
  - `exists_counterexample_typeII_unpenalized_without_modelLen` constructs an explicit two-model instance ($h = n = 1$) satisfying all standing hypotheses—including $\epsilon = \frac{1}{2}\log(28/27) > 0$, exact i.i.d. $2h$-window product coupling between `Lfull` and `Lhalf`, and Kraft's inequality for both $L(M)$ and $L(M_1, M_2)$—where $\delta_2 = 1$ while the literal right-hand side of `eq:type2` with `unpenalizedDnmlDist` equals $\sqrt{14/15} < 1$.
  - `typeIIErrorProb_le_exp_bound_mdlPenalized` proves the exact bound when $f_{\mathrm{NML}}$ includes $+ L(M)$ (`mdlPenalizedDnmlDist`) and $L(M)$ satisfies Kraft's inequality (`IsKraftCodeLength modelLen`).
  - `typeIIErrorProb_le_exp_bound_unpenalized` proves the exact normalization-corrected bound for the unpenalized distribution `unpenalizedDnmlDist` with $\ell(M_1^\ast, M_2^\ast, \epsilon) + \log Z_{\mathrm{DNML}}$ in the numerator.

### 2. Extra Logarithm in the Model Change Threshold (`eq:threshold_inequality_for_model`)

- **Location**: Section 4.2, equation `eq:threshold_inequality_for_model` (lines 212–225 and 236–241 of `4_Theory_for_Making_Reliable_Alarms.tex`).
- **Note**: Inverting the Type I error upper bound $\delta_1 \le \exp\left(-2h\left(\epsilon - \frac{\log C(M_0^\ast) + L(M_0^\ast)}{2h}\right)\right) \le \delta$ (`eq:type1`) yields
  $$\epsilon \ge \frac{\log C(M_0^\ast) + L(M_0^\ast) - \log \delta}{2h}.$$
  Equation `eq:threshold_inequality_for_model` instead writes $+\log L(M_0^\ast)$ in place of $+L(M_0^\ast)$:
  $$\epsilon \ge \frac{\log C(M_0^\ast) + \log L(M_0^\ast) - \log \delta}{2h}.$$
  Because $\log L(M_0^\ast) \le L(M_0^\ast) - 1 < L(M_0^\ast)$ for every $L(M_0^\ast) > 0$, choosing $\epsilon$ at the literal right-hand side of `eq:threshold_inequality_for_model` makes the Type I upper bound strictly larger than $\delta$ and can cause the true Type I error probability $\delta_1$ to exceed $\delta$.
- **Counterexample & Repair (`Papers/arxiv_2011_09465/ThresholdSelection.lean`)**:
  - `exists_counterexample_paperLiteralModelThreshold` constructs an explicit instance ($h = 1$, $\delta = e^{-1}$, $L(M) = e^3$ satisfying Kraft's inequality) where choosing $\epsilon = \text{paperLiteralModelThreshold}$ yields $\delta_1 = 1 > e^{-1} = \delta$.
  - `repairedModelThreshold_le_iff_typeIErrorUpperBound_le` and `typeIErrorProb_le_of_repairedModelThreshold` prove that $\epsilon \ge \frac{\log C(M_0^\ast) + L(M_0^\ast) - \log \delta}{2h}$ is necessary and sufficient for the Type I error upper bound in `eq:type1` to be at most $\delta$, and guarantees $\delta_1 \le \delta$.

## Source & Attribution

- **Title**: *Detecting Hierarchical Changes in Latent Variable Models*
- **Author(s)**: Shintaro Fukushima, Kenji Yamanishi
- **Copyright**: Copyright © 2020 Shintaro Fukushima, Kenji Yamanishi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09465 (`arXiv:2011.09465v1`); arXiv stat.ML (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, formulas, theorems, and algorithmic transitions in Sections 2–6 of `arXiv:2011.09465v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Factorized latent variable models & MDL change statistics** (Sections 2 and 3.1): general factorized joint distributions $f(x, z; \theta, M) = f(x \mid z; \theta_1, M) f(z; \theta_2, M)$, i.i.d. sliding-window likelihoods, Kraft's inequality in natural and binary units, the general MDL change statistic $\Phi_t$, and joint normalized maximum likelihood (NML) code-lengths.
- **DNML code-length & Stochastic Block Model** (Section 3.2): decomposed normalized maximum likelihood (DNML) code-lengths $L_{\mathrm{DNML}}(x, z; M) = L_{\mathrm{NML}}(x \mid z; M) + L_{\mathrm{NML}}(z; M)$, conditional and latent parametric complexities $C_{X \mid z}(M)$, $C_Z(M)$, $C_{X \mid Z}(M) = \max_z C_{X \mid z}(M)$, and $C(M) = C_{X \mid Z}(M) C_Z(M)$, normalized DNML probability distributions, the explicit Stochastic Block Model (SBM) DNML code-length formula, DNML model selection $\hat{M}_t$, and the MDL+DNML change test $\Phi_t > \epsilon$.
- **Error probability bounds & threshold selection** (Section 4): exponential upper bounds on Type I ($\delta_1$) and Type II ($\delta_2$) error probabilities for the MDL+DNML change test (Theorem 4.1) and false-alarm-controlled threshold selection, together with formal counterexamples and adjusted formulations for two formula discrepancies in Section 4 (documented in `## Formalization Notes`).
- **Hierarchical change detection & experimental framework** (Sections 5 and 6): the additive decomposition $\Phi_t = \Phi_t^{X \mid Z} + \Phi_t^Z + \Delta L_t(\hat{M}, \hat{M}_1, \hat{M}_2)$, Level 1 and Level 2 thresholds $\epsilon_{X \mid Z}$ and $\epsilon_Z$ with Type I error guarantees, simultaneous change importance weights $w_t^{X \mid Z}$ and $w_t^Z$, single-step transition semantics of Algorithm 1 (HCDL), Krichevsky–Trofimov transition code-lengths $L(M_2 \mid M_1)$ and Kraft normalization for $L(M_1, M_2)$, evaluation metrics (detection benefit and false alarm rate), Fixed-Share / Tracking the Best Expert weight conservation, and synthetic SBM abrupt and gradual transition schedules.

Empirical simulations and plots on synthetic datasets, the Japan population movement dataset, and the Enron email dataset in Section 6 are experimental illustrations rather than mathematical theorems; all mathematical definitions, metrics, and schedules used in those experiments are formalized.

## Module Layout

- `Papers/arxiv_2011_09465.lean` — root export module importing all submodules below.
- `Papers/arxiv_2011_09465/ProblemSetting.lean` — Sections 2 and 3.1: `LatentVariableModel`, sliding windows, Kraft's inequality, `mdlChangeStat`, and joint NML code-lengths.
- `Papers/arxiv_2011_09465/DNML.lean` — Section 3.2: parametric complexities, `condNmlCodeLength`, `latentNmlCodeLength`, `dnmlCodeLength`, `sbmDnmlCodeLength`, `dnmlModelEstimator`, `dnmlChangeStat`, and `mdlTest`.
- `Papers/arxiv_2011_09465/ReliableAlarms.lean` — Section 4.1: `typeIErrorProb`, `typeIIErrorProb`, `typeIErrorProb_le_typeIErrorUpperBound`, `typeIIErrorProb_le_exp_bound_mdlPenalized`, `typeIIErrorProb_le_exp_bound_unpenalized`, and the Type II counterexample.
- `Papers/arxiv_2011_09465/ThresholdSelection.lean` — Section 4.2: `paperLiteralModelThreshold`, `repairedModelThreshold`, `typeIErrorProb_le_of_repairedModelThreshold`, and the threshold counterexample.
- `Papers/arxiv_2011_09465/HierarchicalDetection.lean` — Sections 5 and 6: `level1ChangeStat`, `level2ChangeStat`, `modelCodeDiff`, `dnmlChangeStat_eq_hierarchical_decomposition`, `level1Threshold`, `level2Threshold`, `level1Weight`, `level2Weight`, `HcdlStepOutput`, `hcdlStep`, `ktCondModelCodeLength`, `ktJointModelCodeLength`, `detectionBenefit`, `falseAlarmRate`, `tbeShareUpdate`, and synthetic SBM transition schedules.
