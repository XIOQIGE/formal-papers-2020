# Neural Joint Entropy Estimation (`arXiv:2012.11197v1`)

## Formalization Notes

The notes below record three literal statement discrepancies identified during formalization of **Yuval Shalev, Amichai Painsky, and Irad Ben-Gal**, *"Neural Joint Entropy Estimation"* (`arXiv:2012.11197v1`, `main.tex`), together with Lean 4 counterexamples satisfying all standing assumptions of the paper (`Papers/arxiv_2012_11197/ErrataCounterexamples.lean`) and sharp amended formulations (`Papers/arxiv_2012_11197/Consistency.lean`).

### 1. Finite-Sample Probability-1 Cross-Entropy Claim in Lemma 4 (, `main.tex:383-390`)

- **Compiled source location (`arXiv:2012.11197v1`, `main.tex:386-389`)**: Lemma 4 invokes the uniform law of large numbers (Lemma 3, convergence in probability) to state that for every $\varepsilon > 0$ and every $\theta \in \Theta$, there exists $n \ge N$ (with $N$ left implicit in the source) such that
  $$\mathbb{P}\!\left(\lvert \widehat{CE}_n(G_\theta(Y \mid \underline{X})) - CE(G_\theta(Y \mid \underline{X})) \rvert \le \frac{\varepsilon}{2}\right) = 1.$$
- **Note**: Convergence in probability (and almost-sure convergence as $n \to \infty$) does not imply that any fixed finite sample size $n \ge N$ attains probability $1$ for $\lvert \widehat{CE}_n - CE \rvert \le \varepsilon / 2$. Whenever a single observation has strictly positive probability of deviating from the expectation, an $n$-fold i.i.d. repetition of that outcome retains strictly positive probability $p^n > 0$.
- **Lean counterexample**: `Papers.arxiv_2012_11197.lemma_estimate_counterexample` (via `counterexampleNet₀` and `measure_abs_empiricalClassifierCE_sub_classifierCE_counterexampleNet₀_lt_one`) constructs an explicit correlated full-support binary i.i.d. `Measure.infinitePi` law `correlated78IIDMeasure` (`7/16` on `(0, 0)` and `(1, 1)`, `1/16` on `(0, 1)` and `(1, 0)`), `a_y = 2`, smooth `Real.sigmoid` activation, compact parameter hypercube `Θ = paramBox _ 1` admitting a uniform log-loss bound over `Θ × Set.univ` (`exists_uniformLogLossBound_paramBox_univ_sigmoid`), and `counterexampleNet₀.toParam ∈ Θ` for which $\mathbb{P}(\lvert \widehat{CE}_n - CE \rvert \le 1/4) < 1$ for every $n \in \mathbb{N}$ (both $n = 0$ and all $n \ge 1$).
- **Formalization**: Replacing finite-$n$ probability $1$ with almost-sure convergence and convergence in probability (`empiricalClassifierCE_uniform_convergence_sigmoid`, `ae_tendsto_sSup_empiricalClassifierCE_sub_classifierCE`, `tendstoInMeasure_sSup_empiricalClassifierCE_sub_classifierCE`, `ae_tendsto_sInf_empiricalClassifierCE_paramProb`, `tendstoInMeasure_sInf_empiricalClassifierCE_paramProb` in `UniformLLN.lean`).

### 2. Deterministic-$N$ Quantifier Placement in Strong Consistency (`main.tex:311-317`) and Lemma 5 (, `main.tex:396-402`)

- **Compiled source locations (`arXiv:2012.11197v1`, `main.tex:314-317`, `main.tex:398-401`)**:
  - The definition of strong consistency (`main.tex:314-317`) places $\exists N$ and the choice of neural network outside the `a.e.` quantifier: $\exists N, \exists \text{network}, \forall n \ge N, \lvert H - \widehat{H}_n \rvert \le C\varepsilon + \delta$ `a.e.`
  - Lemma 5 (`main.tex:398-401`) similarly writes that for all $\varepsilon > 0$ there exist $n \ge N$ and a neural network such that $\lvert H(Y \mid \underline{X}) - \widehat{CE}_n(G_\theta(Y \mid \underline{X})) \rvert \le \varepsilon$ almost surely.
- **Note**: For any fixed sample size $n \ge 1$ and any fixed conditional probability predictor $G(y \mid x)$, on a full-support i.i.d. distribution with $H(Y \mid X) < \log 2 - 1/4$ (and $H(Y \mid X) > 1/4$), both constant cylinders $(X_i, Y_i)_{i < n} \equiv (0, 0)$ and $(X_i, Y_i)_{i < n} \equiv (0, 1)$ have strictly positive probability. Almost-sure $1/8$-accuracy at deterministic $n$ would force $-\log G(0 \mid 0) < \log 2$ and $-\log G(1 \mid 0) < \log 2$, i.e., $G(0 \mid 0) > 1/2$ and $G(1 \mid 0) > 1/2$, contradicting $G(0 \mid 0) + G(1 \mid 0) = 1$ (and for $n = 0$, $\widehat{CE}_0 = 0$ leaves $\lvert H - 0 \rvert > 1/4 > 1/8$).
- **Lean counterexamples**: Under all standing assumptions on `correlated78IIDMeasure`, `lemma_univariate_cond_entropy_counterexample` provides a counterexample to the literal existential-`n` `a.e.` statement of Lemma 5 across all `(d, act, φ, N)`, and `deterministic_N_cond_entropy_counterexample` refutes deterministic-$N$ strong consistency both for classifier cross-entropy and for `cnjeeEstimator`.
- **Formalization**: Moving the threshold index $N(\omega)$ inside the almost-sure quantifier (`∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N, ...`), i.e., almost-sure eventual convergence as formalized in `IsStronglyConsistentApprox` and proved across `Consistency.lean` and `Applications.lean`.

### 3. Global Log-Loss Boundedness over Unbounded Parameter Space (`main.tex:289`)

- **Compiled source location (`arXiv:2012.11197v1`, `main.tex:289`)**: The problem formulation writes $-\log(G_\theta(y \mid \underline{x})) \le \eta$ for all $\underline{x}$ and all $\theta \in \mathbb{R}^k$ (while later theorems restrict $\theta$ to a compact set $\Theta$).
- **Note**: Over all unconstrained $\theta \in \mathbb{R}^k$, varying the output bias vector $b_2 \in \mathbb{R}^{a_y}$ makes $-\log(G_\theta(y \mid \underline{x}))$ arbitrarily large for every `d`, hidden width `N`, `a_y ≥ 2`, activation `act`, and input `x`.
- **Lean counterexample**: `Papers.arxiv_2012_11197.global_unbounded_log_loss` and `not_isUniformLogLossBounded_univ` (`ErrataCounterexamples.lean`) prove that no finite $\eta$ bounds $-\log(G_\theta(y \mid \underline{x}))$ uniformly over $\mathbb{R}^k$, contrasting with `exists_uniformLogLossBound_paramBox_univ_sigmoid`, which proves uniform boundedness over every compact parameter hypercube `paramBox _ R` (`0 ≤ R`) for logistic sigmoid networks.
- **Formalization**: Restricting the uniform log-loss bound to compact parameter sets `Θ = paramBox _ R` (matching the compact-parameter setting of `UniformLLN.lean` and `Consistency.lean`).

## Source & Attribution

- **Title**: *Neural Joint Entropy Estimation*
- **Author(s)**: Yuval Shalev, Amichai Painsky, Irad Ben-Gal
- **Copyright**: Copyright © 2020 Yuval Shalev, Amichai Painsky, Irad Ben-Gal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.11197 (`arXiv:2012.11197v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical framework, neural approximation theorems, uniform convergence guarantees, strong consistency proofs, and Section V analytical models of **Yuval Shalev, Amichai Painsky, and Irad Ben-Gal**, *"Neural Joint Entropy Estimation"* (`arXiv:2012.11197v1`, submitted 2020-12-21, `main.tex`).

All theorems across the seven Lean 4 modules are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorem axioms, and zero open-conjecture hypotheses.

Scope boundaries relative to `arXiv:2012.11197v1`:
- **Feedforward vs. recurrent LSTM consistency**: Universal approximation, compact uniform laws of large numbers, and strong consistency theorems (`UniversalApprox.lean`, `UniformLLN.lean`, `Consistency.lean`, `Applications.lean`) are formalized and proved for the single-hidden-layer feedforward softmax network `SoftmaxClassifierNet`. For the recurrent RNN/LSTM implementation note (`main.tex:446` and Section V.D), the `LstmSoftmaxClassifier` architecture wrapping `NeuralNetwork.LstmCell`, softmax simplex positivity, sequence continuity, and explicit nontrivial and 5-day quantized financial return witnesses (`exists_lstmSoftmaxClassifier_nontrivial`, `exists_lstmSoftmaxClassifier_5day_witness`) are formalized, without proving separate consistency theorems for recurrent networks.
- **Empirical experiments & Section V.A figure note**: Empirical training curves, RMSE plots, hyperparameter grid-search tables, flow-cytometry ROC/AUC curves, and historical DJI/HSI moving-average plots in Section V are simulation experiments in the preprint. Their exact underlying target formulas, algorithmic estimators, `10^5` binary/ternary radix encodings, 2x50 ReLU feedforward baseline, Gaussian mutual information formula and cubic transformation invariance, Markov-blanket d-separation and CMI threshold test consistency, and three-level return quantization (`±0.8%`) with 5-day lag rules are formalized. Note also that in Section V.A, `main.tex:527` lists Zipf parameters $\alpha = 1, 2$ in prose whereas Figure 1 (`univariate_entropy.png`) plots `Zipf(0.5)` and `Zipf(1)`.
- **Formalization notes**: Three literal statement discrepancies in `arXiv:2012.11197v1` are paired with sharp amended theorems (`UniformLLN.lean`, `Consistency.lean`) and standing-assumption Lean counterexamples (`ErrataCounterexamples.lean`, `## Formalization Notes`).

## Module Architecture

| Module | Source sections | Key declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2012_11197.Defs` | Sections III.B–C, IV.A–E | `SoftmaxClassifierNet`, `LstmSoftmaxClassifier`, `paramBox`, `pmfCrossEntropyReal`, `crossEntropySimplex`, `crossEntropySimplex_eq_shannon_add_discreteKLDiv`, `uncondCE`, `uncondCEBound`, `classifierCE`, `empiricalClassifierCE`, `transferEntropyRVReal`, `lagWindow`, `njeeEstimator`, `cnjeeEstimator`, `njeeAlgoEst`, `cnjeeAlgoEst`, `IsUniformLogLossBounded`, `IsStronglyConsistentApprox` |
| `Papers.arxiv_2012_11197.UniversalApprox` | Section IV.C (Lemmas 1–2) | `abs_classifierCE_sub_condEntropyRVReal_le_of_kl_le`, `abs_classifierCE_sub_condEntropyRVReal_le_of_ae_kl_le`, `exists_softmaxClassifierNet_kl_approx`, `exists_softmaxClassifierNet_kl_approx_of_two_le`, `exists_softmaxClassifierNet_ce_approx`, `exists_softmaxClassifierNet_ce_approx_of_two_le`, `exists_probOfANN_kl_approx`, `exists_probOfANN_ce_approx`, `exists_ce_approx_witness` |
| `Papers.arxiv_2012_11197.UniformLLN` | Section IV.C (Lemmas 3–4) | `uniformLLN_of_isCompact`, `ae_tendsto_sSup_empiricalClassifierCE_sub_classifierCE`, `tendstoInMeasure_sSup_empiricalClassifierCE_sub_classifierCE`, `ae_tendsto_sInf_empiricalClassifierCE_paramProb`, `tendstoInMeasure_sInf_empiricalClassifierCE_paramProb`, `empiricalClassifierCE_uniform_convergence_sigmoid`, `exists_nontrivial_empiricalClassifierCE_uniform_convergence` |
| `Papers.arxiv_2012_11197.ErrataCounterexamples` | Section IV.A, Strong Consistency Def., Lemmas 4–5 | `correlated78IIDMeasure`, `exists_uniformLogLossBound_paramBox_univ_sigmoid`, `counterexampleNet₀`, `measure_abs_empiricalClassifierCE_sub_classifierCE_counterexampleNet₀_lt_one`, `lemma_estimate_counterexample`, `lemma_univariate_cond_entropy_counterexample`, `deterministic_N_cond_entropy_counterexample`, `global_unbounded_log_loss`, `not_isUniformLogLossBounded_univ` |
| `Papers.arxiv_2012_11197.Consistency` | Section IV.B–E (Lemma 5, Theorem 1, Corollary 1.1) | `plugInEntropyEst_stronglyConsistent`, `empiricalClassifierCE_stronglyConsistentApprox`, `sInf_empiricalClassifierCE_stronglyConsistentApprox`, `njeeEstimator_plugIn_stronglyConsistentApprox`, `njeeAlgoEst_plugIn_stronglyConsistentApprox`, `cnjeeEstimator_stronglyConsistentApprox`, `cnjeeAlgoEst_stronglyConsistentApprox`, `njeeMIEst_plugIn_stronglyConsistentApprox`, `cnjeeCMIEst_stronglyConsistentApprox`, `cnjeeTEEst_stronglyConsistentApprox`, `exists_njee_cnjee_mi_witness` |
| `Papers.arxiv_2012_11197.Applications` | Sections III.C, IV.E, V, V.A, V.D | `uncondCEBound_eq_shannonEntropyRVReal_iff`, `ae_tendsto_empiricalUncondCEEst_of_isCompact`, `njeeMIAlgoEst_plugIn_stronglyConsistentApprox`, `cnjeeCMIAlgoEst_stronglyConsistentApprox`, `cnjeeTEAlgoEst_stronglyConsistentApprox`, `radixEncode`, `radixEmbed`, `njeeEstimator_radix_stronglyConsistentApprox`, `njeeAlgoEst_radixEmbed_stronglyConsistentApprox`, `exists_twoLayer50ReLU_probOfANN`, `priceReturnQuantize`, `cnjeeTEAlgoEst_priceReturnQuantize_stronglyConsistentApprox`, `exists_lstmSoftmaxClassifier_5day_witness` |
| `Papers.arxiv_2012_11197.GaussianAndCIT` | Sections V.B–C | `pairedEquicorr`, `det_pairedEquicorr`, `posDef_pairedEquicorr_iff`, `indepFun_pairedEquicorr_iff`, `toReal_mutualInfo_multivariateGaussian_pairedEquicorr`, `mutualInfo_multivariateGaussian_pairedEquicorr_eq_top`, `cubicTransform`, `mutualInfoRV_cubicTransform_eq`, `markovBlanket`, `dSeparated_singleton_compl_markovBlanket`, `condMutualInfoRVReal_markovBlanket_eq_zero`, `ae_eventually_cit_accepts_of_zero`, `ae_eventually_cit_rejects_of_pos`, `chain4Digraph`, `chain4CPT`, `exists_gaussianAndCIT_witnesses`, `exists_collider_cit_separation_witness` |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Section III.B | `jointEntropy_chainRule`, `pmfCrossEntropyReal`, `crossEntropySimplex`, `crossEntropySimplex_eq_shannon_add_discreteKLDiv`, `shannonEntropy_le_crossEntropySimplex` | Proved |
| Section III.B | `mutualInfoReal`, `condMutualInfoRVReal_eq_sub_right`, `lagWindow`, `transferEntropyRVReal`, `transferEntropyRVReal_nonneg` | Proved |
| Section III.C | `shannonEntropyRVReal_le_uncondCEBound`, `uncondCEBound_eq_shannonEntropyRVReal_iff` | Proved (compact `Θ`) |
| Section III.C | `ae_tendsto_empiricalUncondCEEst_of_isCompact`, `tendstoInMeasure_empiricalUncondCEEst_of_isCompact` | Proved (compact `Θ`) |
| Section IV.A, global log-loss bound (`main.tex:289`) | `exists_uniformLogLossBound_paramBox_univ_sigmoid`, `global_unbounded_log_loss`, `not_isUniformLogLossBounded_univ` | Repaired on `paramBox`; global disproved (`## Formalization Notes` §3) |
| Section IV.A–B | `SoftmaxClassifierNet`, `classifierCE`, `empiricalClassifierCE`, `classifierCE_sub_condEntropyRVReal_eq`, `njeeEstimator` | Formalized |
| Section IV.B, strong consistency (`main.tex:311-317`) | `IsStronglyConsistentApprox`, `deterministic_N_cond_entropy_counterexample` | Repaired (`N(ω)` inside `a.e.`); literal disproved (`## Formalization Notes` §2) |
| Section IV.B, Theorem 1 | `njeeEstimator_plugIn_stronglyConsistentApprox`, `njeeAlgoEst_plugIn_stronglyConsistentApprox` | Proved |
| Section IV.C, Lemma 1 | `exists_softmaxClassifierNet_kl_approx`, `exists_softmaxClassifierNet_kl_approx_of_two_le`, `exists_probOfANN_kl_approx` | Proved |
| Section IV.C, Lemma 2 | `abs_classifierCE_sub_condEntropyRVReal_le_of_kl_le`, `exists_softmaxClassifierNet_ce_approx`, `exists_softmaxClassifierNet_ce_approx_of_two_le`, `exists_probOfANN_ce_approx` | Proved |
| Section IV.C, Lemma 3 | `uniformLLN_of_isCompact`, `ae_tendsto_sSup_empMean_sub_integral_of_isCompact`, `tendstoInMeasure_sSup_empMean_sub_integral_of_isCompact` | Proved |
| Section IV.C, Lemma 4 | `empiricalClassifierCE_uniform_convergence_sigmoid`, `ae_tendsto_sInf_empiricalClassifierCE_paramProb`, `lemma_estimate_counterexample` | Repaired (in-prob. & `a.e.` tail); literal disproved (`## Formalization Notes` §1) |
| Section IV.C, Lemma 5 | `empiricalClassifierCE_stronglyConsistentApprox`, `sInf_empiricalClassifierCE_stronglyConsistentApprox`, `lemma_univariate_cond_entropy_counterexample` | Repaired (`N(ω)` inside `a.e.`); literal disproved (`## Formalization Notes` §2) |
| Section IV.D (, recurrent RNN remark `main.tex:446`) | `njeeAlgoEst`, `njeeAlgoEst_plugIn_stronglyConsistentApprox`, `LstmSoftmaxClassifier`, `LstmSoftmaxClassifier.continuous_prob`, `exists_lstmSoftmaxClassifier_nontrivial` | Feedforward consistency proved; LSTM architecture & witnesses formalized |
| Section IV.E | `condJointEntropy_chainRule`, `cnjeeEstimator`, `cnjeeEstimator_stronglyConsistentApprox`, `cnjeeAlgoEst`, `cnjeeAlgoEst_stronglyConsistentApprox` | Proved |
| Section IV.E ( for MI, CMI, and TE) | `njeeMIEst_plugIn_stronglyConsistentApprox`, `njeeMIAlgoEst_plugIn_stronglyConsistentApprox`, `cnjeeCMIEst_stronglyConsistentApprox`, `cnjeeCMIAlgoEst_stronglyConsistentApprox`, `cnjeeTEEst_stronglyConsistentApprox`, `cnjeeTEAlgoEst_stronglyConsistentApprox` | Proved |
| Section V (`main.tex:522`, Section V.A binary/ternary encoding) | `exists_twoLayer50ReLU_probOfANN`, `radixEncode`, `radixEmbed`, `shannonEntropyRVReal_radixEmbed`, `njeeAlgoEst_radixEmbed_stronglyConsistentApprox`, `largeAlphabet_binary_card_le`, `largeAlphabet_ternary_card_le`, `shannonEntropyRVReal_uniform_fin` | Analytical encoding & consistency proved; plots empirical |
| Section V.B ( & `y ↦ (W y)^3`) | `pairedEquicorr`, `indepFun_pairedEquicorr_iff`, `toReal_mutualInfo_multivariateGaussian_pairedEquicorr`, `mutualInfo_multivariateGaussian_pairedEquicorr_eq_top`, `cubicTransform`, `mutualInfoRV_cubicTransform_eq`, `mutualInfoRV_pairedEquicorr_cubicTransform` | Analytical MI & invariance proved; plots/table empirical |
| Section V.C (Markov blanket CIT) | `markovBlanket`, `dSeparated_singleton_compl_markovBlanket`, `condMutualInfoRVReal_markovBlanket_eq_zero`, `ae_eventually_cit_accepts_of_zero`, `ae_eventually_cit_rejects_of_pos`, `exists_collider_cit_separation_witness` | Analytical CIT & d-separation proved; ROC plot empirical |
| Section V.D (`±0.8%` quantization, 5-day lag, LSTM `50`-node readout) | `priceReturnQuantize`, `transferEntropyRVReal_priceReturnQuantize_nonneg`, `cnjeeTEAlgoEst_priceReturnQuantize_stronglyConsistentApprox`, `exists_lstmSoftmaxClassifier_5day_witness` | Analytical quantization/TE consistency & 5-day LSTM witness proved; financial series plot empirical |

## Verification

Every module under `Papers.arxiv_2012_11197` compiles with `-DwarningAsError=true`, passes `runLinter`, `module-system`, and `duplicate-declarations`, and uses only the standard foundational axioms `[propext, Classical.choice, Quot.sound]`.
