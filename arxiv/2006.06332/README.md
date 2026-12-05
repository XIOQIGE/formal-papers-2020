# A Variational Approach to Privacy and Fairness (`arXiv:2006.06332`)

Formalization in Lean 4 of *A Variational Approach to Privacy and Fairness* by Borja Rodríguez-Gálvez, Ragnar Thobaben, and Mikael Skoglund (`arXiv:2006.06332`, submitted 2020-06-11, updated 2021-09-06).

## Source & Attribution

- **Title**: *A Variational Approach to Privacy and Fairness*
- **Author(s)**: Borja Rodríguez-Gálvez, Ragnar Thobaben, Mikael Skoglund
- **Copyright**: Copyright © 2020 Borja Rodríguez-Gálvez, Ragnar Thobaben, Mikael Skoglund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2006.06332 (`arXiv:2006.06332`, submitted 2020-06-11, updated 2021-09-06); arXiv stat.ML (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers every mathematical definition, problem formulation, proposition, lemma, remark, variational bound, algorithm reduction, and convexity/fairness analysis in `main.tex` (`arXiv:2006.06332`, 2021-09-06 ITW 2021 / post-AAAI-PPAI revision; the uncompiled duplicate subdirectory `ITW 2021 - A Variational Approach to Privacy and Fairness/` in the arXiv source archive is not part of the compiled manuscript). Empirical benchmark evaluations and plots on the Adult, Colored MNIST, and COMPAS datasets (Sections III-A–III-B and Appendix E) and qualitative discussion (Appendix A and Appendix H) contain no mathematical theorem statements; the isotropic Gaussian encoder KL formula used in Section III and Appendix E-B is formalized in `VariationalBounds.lean`, and the PPVAE/VFAE MMD comparison in Section III-A and Appendix C is formalized in `Algorithms.lean`.

Three minor mathematical discrepancies in the compiled source (`main.tex:87, 424` in Section II-A.2 / Proposition 2, `main.tex:784` in Remark 5, and `main.tex:820` in the proof of Lemma 1) are documented in [Formalization Notes](#formalization-notes) with explicit standard-Lean-axioms counterexamples and proved sharp repairs in `Papers.arxiv_2006_06332.Errata`.

## Module Structure

### Paper Formalization (`namespace Papers.arxiv_2006_06332`)

| Module | Source Coverage (`main.tex`) | Key Contents |
| :--- | :--- | :--- |
| [Formulations.lean](Papers/arxiv_2006_06332/Formulations.lean) | Secs. II-A–II-B, Fig. 1, Props. 1–2 | `IsCPFFeasible`, `IsCPFMinimizer`, `IsCFBFeasible`, `IsCFBMinimizer`, Figure 1 information-diagram decompositions, `cpfLagrangian`, `cpfAltLagrangian`, `cfbLagrangian`, `cfbAltLagrangian`, Propositions 1–2, $\lambda = 0$ constant minimizers |
| [PrivacyFunnel.lean](Papers/arxiv_2006_06332/PrivacyFunnel.lean) | App. B-A, Prop. 3 | `IsPFFeasible`, `IsPFMinimizer`, `pfLagrangian`, `pfChannelLagrangian`, Proposition 3 ($\alpha = \lambda/(\lambda + 1) \in [0, 1)$), $\alpha = 0$ constant minimizer, $\alpha \ge 1$ arbitrary leakage witness |
| [VariationalBounds.lean](Papers/arxiv_2006_06332/VariationalBounds.lean) | Sec. II-C (Eqs. (5)–(9)), Sec. III, App. E-B | Variational bounds on $I(X; Y)$, $I(X; Y \mid S)$, $I(T; Y \mid S)$, `reparamKernel`, empirical objectives `empiricalCPFCost`/`empiricalCFBCost`, Gaussian encoder KL (`toReal_klDiv_pi_gaussianReal_isotropic`, `toReal_klDiv_multivariateGaussian_isotropic`) |
| [Algorithms.lean](Papers/arxiv_2006_06332/Algorithms.lean) | Sec. II-C (Rem. 1), Sec. III-A, App. C (Eq. (10)), App. D (Eqs. (11)–(12), Rem. 2) | `unsupervisedIBCost`, `vaeCost`, `supervisedIBCost`, marginal-decoder privacy/fairness collapse theorems, `ppvaePopObjective`, `ppvaeObjective`, `vfaeObjective`, `exists_bool_ppvae_markov_violation` |
| [FairnessIndicators.lean](Papers/arxiv_2006_06332/FairnessIndicators.lean) | App. F (Defs. 1–4, Rems. 3–5) | `datasetLaw`, `classifierAccuracy`, `discriminationGap`, `errorGap`, `equalizedOddsGap`, parity equivalences, Remarks 3–5, equalized-odds optimization (`eoLagrangian`, `eoChannelLagrangian`) |
| [Convexity.lean](Papers/arxiv_2006_06332/Convexity.lean) | App. G (Lemma 1, Props. 4–5) | Convexity of $I(X; Y)$, $I(S; Y)$, $I(X; Y \mid S)$, $I(X; Y \mid S, T)$, $I(T; Y \mid S)$, and $\lambda = 0$ Lagrangians in the channel kernel; concavity of constraints and finite non-convexity witnesses |
| [Errata.lean](Papers/arxiv_2006_06332/Errata.lean) | `main.tex:87, 424, 784, 820` | Counterexamples and sharp repairs for the three discrepancies documented below |

### Reusable Background Modules (`PaperLib.InformationTheory`)

- `PaperLib.InformationTheory.KullbackLeibler.KernelConvexity`: convex kernel mixtures `kernelMix`, convexity of mutual information and conditional mutual information under `sourceChannelLaw` (Cover–Thomas Theorem 2.7.4), and strict convexity witness.
- `PaperLib.InformationTheory.KullbackLeibler.VariationalBoundsExt`: mutual-information KL expectation identity, variational upper bound, conditional Barber–Agakov identity/lower bound, and Yeung interaction information `interactionInfoRV`.

## Build & Verification

```bash
lake build
```

## Formalization Notes

This section records the three mathematical discrepancies identified in the compiled preprint `main.tex` (`arXiv:2006.06332`, 2021-09-06 revision, *A Variational Approach to Privacy and Fairness* by Borja Rodríguez-Gálvez, Ragnar Thobaben, and Mikael Skoglund) together with the counterexamples and sharp repairs formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [Errata.lean](Papers/arxiv_2006_06332/Errata.lean). All three items are minor discrepancies in auxiliary hypotheses, side conditions, or proof formulas rather than falsifying the intended channel-kernel results.

---

### 1. Pairwise vs. joint Markov chain in CFB Lagrangians (`main.tex:87, 424`)

- **Source location**: Section II-A.2 (`main.tex:87`) and Appendix B-B proof of Proposition 2 (`main.tex:424`).
- **Discrepancy**: The text assumes only the two pairwise Markov chains $S \leftrightarrow X \to Y$ and $T \leftrightarrow X \to Y$, rather than the joint Markov chain $(S, T) \leftrightarrow X \to Y$, when deriving Figure 1(b) and Proposition 2 ($\mathcal{L}_{\mathrm{CFB}}(P_{Y|X}, \lambda) = \mathcal{J}_{\mathrm{CFB}}(P_{Y|X}, \lambda + 1)$). Pairwise Markovity $I(S; Y \mid X) = 0$ and $I(T; Y \mid X) = 0$ does not imply $(S, T) \leftrightarrow X \to Y$.
- **Counterexample**: `Papers.arxiv_2006_06332.exists_pairwise_markov_cfbLagrangian_ne` constructs a probability measure on `Bool × Bool` with independent uniform binary $S, T \sim \mathrm{Unif}(\mathrm{Bool})$, constant $X = ()$, and $Y = S \oplus T$. Both pairwise Markov conditions $I(S; Y \mid X) = 0$ and $I(T; Y \mid X) = 0$ hold with $I(X; Y) = 0 < \infty$, yet $I((S, T); Y \mid X) = \log 2 \ne 0$, the Figure 1(b) identity fails ($0 \ne \log 2$), and $\mathcal{L}_{\mathrm{CFB}}(\lambda) - \mathcal{J}_{\mathrm{CFB}}(\lambda + 1) = \log 2 \ne 0$ for every $\lambda \in \mathbb{R}$.
- **Sharp repair**:
  - `Papers.arxiv_2006_06332.cfbLagrangian_sub_cfbAltLagrangian_eq` proves the exact identity $\mathcal{L}_{\mathrm{CFB}}(\lambda) - \mathcal{J}_{\mathrm{CFB}}(\lambda + 1) = I((S, T); Y \mid X)$ under finite mutual information.
  - `Papers.arxiv_2006_06332.cfbLagrangian_eq_cfbAltLagrangian_iff` proves that $\mathcal{L}_{\mathrm{CFB}}(\lambda) = \mathcal{J}_{\mathrm{CFB}}(\lambda + 1)$ holds if and only if $I((S, T); Y \mid X) = 0$.
  - `Papers.arxiv_2006_06332.cfb_joint_markov_and_lagrangian_of_sourceChannelLaw` verifies that any channel distribution `sourceChannelLaw μ κ` induced by a Markov kernel $\kappa : \mathcal{X} \to \mathcal{P}(\mathcal{Y})$ automatically satisfies $(S, T) \leftrightarrow X \to Y$, validating Proposition 2 as formalized in [Formulations.lean](Papers/arxiv_2006_06332/Formulations.lean).

---

### 2. Synergy condition in Remark 5 (`main.tex:784`)

- **Source location**: Appendix F, Remark 5 (`main.tex:784`).
- **Discrepancy**: The remark states that $0 \le I(S; Y; T)$ (equivalently $I(S; Y \mid T) \le I(S; Y)$) holds when "there is no synergy between $X$ and $Y$ to learn about $S$; i.e., $I(S; Y) + I(S; X) \ge I(S; (X, Y))$." Under the standing Markov chain $S \leftrightarrow X \to Y$, however, $I(S; (X, Y)) = I(S; X)$, so the printed $X$-synergy inequality reduces to $0 \le I(S; Y)$ and holds identically for every channel kernel, even when $I(S; Y; T) < 0$.
- **Counterexample**: `Papers.arxiv_2006_06332.exists_markov_x_synergy_holds_interaction_neg` constructs an explicit `sourceChannelLaw μ κ` with independent uniform $S, T \sim \mathrm{Unif}(\mathrm{Bool})$, $X = (S, T)$, and deterministic channel $Y = S \oplus T$. All Markov chains $S \leftrightarrow X \to Y$, $T \leftrightarrow X \to Y$, and $(S, T) \leftrightarrow X \to Y$ hold and $I(S; (X, Y)) \le I(S; Y) + I(S; X)$ is satisfied, yet $I(S; Y; T) = -\log 2 < 0$ and $I(S; Y) = 0 < \log 2 = I(S; Y \mid T)$.
- **Sharp repair**:
  - `Papers.arxiv_2006_06332.x_synergy_vacuous_of_markov` and `Papers.arxiv_2006_06332.sourceChannelLaw_x_synergy_always_holds` prove that $I(S; (X, Y)) \le I(S; Y) + I(S; X)$ holds universally under $S \leftrightarrow X \to Y$.
  - `Papers.arxiv_2006_06332.interactionInfoRV_nonneg_iff_t_synergy` proves the exact equivalence: $0 \le I(S; Y; T)$ (and equivalently $I(S; Y \mid T) \le I(S; Y)$) holds if and only if there is no synergy between $T$ and $Y$ about $S$, i.e., $I(S; (T, Y)) \le I(S; Y) + I(S; T)$.

---

### 3. Conditional weighting in the proof of Lemma 1 (`main.tex:820`)

- **Source location**: Appendix G, proof of Lemma 1 (`main.tex:820`).
- **Discrepancy**: The proof writes $p_{Y|X,S} = \left(\frac{p_{X|S}}{p_X}\right) p_{Y|X}$ and $p_{Y|X,S,T} = \left(\frac{p_{X|S,T}}{p_X}\right) p_{Y|X}$. Under the Markov chain $S \leftrightarrow X \to Y$, the conditional distribution $p_{Y|X,S}$ equals $p_{Y|X}$ directly (with unit weight $1$); likewise, $p_{Y|X,S,T} = p_{Y|X}$ (with unit weight $1$) follows from the joint Markov chain $(S, T) \leftrightarrow X \to Y$ (which holds automatically for any channel law `sourceChannelLaw μ κ`), not merely from the pairwise Markov chains $S \leftrightarrow X \to Y$ and $T \leftrightarrow X \to Y$ (as shown by the XOR counterexample in Note 1, where pairwise Markovity holds while $I((S, T); Y \mid X) = \log 2 \ne 0$). Multiplying $p_{Y|X}$ by $p_{X|S}/p_X$ (or $p_{X|S,T}/p_X$) fails to integrate or sum to $1$ whenever $p_{X|S} \ne p_X$ (respectively $p_{X|S,T} \ne p_X$).
- **Counterexample**: `Papers.arxiv_2006_06332.exists_bool_weighted_conditional_not_prob` constructs an explicit `sourceChannelLaw` on `Bool` ($S = X \sim \mathrm{Unif}(\mathrm{Bool})$, $Y = X$) in which $p_{X|S}(s \mid s) = 1$, $p_X(s) = 1/2$, and $\sum_{y \in \mathrm{Bool}} (p_{X|S}(s \mid s) / p_X(s))\, p_{Y|X}(y \mid s) = 2 \ne 1$, alongside the general identity `Papers.arxiv_2006_06332.sum_weighted_kernel_eq_ratio`.
- **Sharp repair**:
  - `Papers.arxiv_2006_06332.condDistrib_cpfY_sourceChannelLaw` and `Papers.arxiv_2006_06332.condDistrib_cfbY_sourceChannelLaw` prove that under `sourceChannelLaw μ κ`, the true conditional distributions of $Y$ given $(S, X)$ and $(S, T, X)$ equal $\kappa(x)$ $\mu$-almost everywhere.
  - `Papers.arxiv_2006_06332.condMutualInfoRV_convexity_via_true_conditional` establishes the Lemma 1 convexity of $I(X; Y \mid S)$ and $I(X; Y \mid S, T)$ with respect to `kernelMix` directly from this unit-weight conditional law, confirming Lemma 1 as stated in [Convexity.lean](Papers/arxiv_2006_06332/Convexity.lean).
