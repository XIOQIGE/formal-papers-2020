# Formalization of Karagodin & Lifshits (`arXiv:2012.03222v1`)

Complete, `sorry`-free Lean 4 formalization of Nikita Karagodin and Mikhail Lifshits, *On the distribution of the last exit time over a slowly growing linear boundary for a Gaussian process* (`arXiv:2012.03222v1`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Source & Attribution

- **Title**: *On the distribution of the last exit time over a slowly growing linear boundary for a Gaussian process*
- **Author(s)**: Nikita Karagodin, Mikhail Lifshits
- **Copyright**: Copyright © 2020 Nikita Karagodin, Mikhail Lifshits (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.03222 (`arXiv:2012.03222v1`); arXiv math.PR (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Faithfulness

- **First-principles proofs**: Every theorem in `Papers/arxiv-2012.03222/` and every supporting library module in `PaperLib/Probability/` is proved from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Both classical tools cited in the paper — Slepian's comparison inequality and the variable-interval Pickands–Piterbarg extreme-value asymptotic theorem (including positivity of Pickands constants $\mathcal{H}_\alpha > 0$ and the exact evaluations $\mathcal{H}_1 = 1$, $\mathcal{H}_2 = \pi^{-1/2}$ on the canonical `ProbabilityTheory.pickandsConst` carrier) — are proved without extra axioms.
- **Faithfulness**: Theorem 2, Lemma 3, Slepian's inequality, and the full proof architecture of Section 2 are formalized faithfully on canonical `Mathlib`/`PaperLib` Gaussian-process carriers (`ProbabilityTheory.IsGaussianProcess`, `ProbabilityTheory.IsCenteredStationaryGaussianProcess`, `ProbabilityTheory.pickandsConst`). Two subtle hypothesis points in the stated version of Lemma 1 in `main.tex` (`arXiv:2012.03222v1`) and an implicit positivity guard in Lemma 3 are documented with compiling counterexamples and repaired statements in `## Formalization Notes` below and in [`Counterexamples.lean`](Papers/arxiv_2012_03222/Counterexamples.lean); none affects Theorem 2, which assumes Berman's logarithmic covariance decay Eq. (2).
- **Non-Vacuity**: `Papers.arxiv_2012_03222.exists_ornsteinUhlenbeck_main_theorem` instantiates `main_theorem` on the rescaled stationary Ornstein–Uhlenbeck process $Y(t) = v U(Qt)$ with covariance $\rho(t) = v^2 \exp(-Q|t|)$ for arbitrary $v > 0$, $Q > 0$ ($\alpha = 1$, $c = Q / \sqrt{2\pi}$).

## Source Mapping

All paper declarations live inside `namespace Papers.arxiv_2012_03222`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Assumptions Eq. (1), Eq. (2) (`main.tex:158-165`) | `HasLocalCovExpansion`, `HasLogCovDecay` | `Papers/arxiv-2012.03222/Defs.lean` |
| Lemma 1 (Pickands–Piterbarg, repaired; `main.tex:170-183`) | `pickands_piterbarg_lemma`, `pickands_piterbarg_lemma_subexp` (backed by `ProbabilityTheory.pickands_piterbarg_tendsto`, `ProbabilityTheory.pickands_piterbarg_subexp`, `ProbabilityTheory.zero_lt_pickandsConst`, `ProbabilityTheory.pickandsConst_one`, and upstream `ProbabilityTheory.pickandsConst_two`) | `Papers/arxiv-2012.03222/BlockBounds.lean`, `PaperLib/Probability/ExtremeValue/PickandsPiterbarg.lean` |
| Last exit time $T(\varepsilon)$ (`main.tex:191-194`) | `lastExitTime`, `lastExitTime_gt_iff`, `lastExitTime_rescale`, `ae_bddAbove_exitSet`, `ae_nonempty_hitSet` | `Papers/arxiv-2012.03222/Defs.lean`, `Papers/arxiv-2012.03222/BlockBounds.lean` |
| Scaling constants $A_\varepsilon$, $B_\varepsilon$, $\tau$, $\sigma$ (`main.tex:206-211, 234, 244, 346-352`) | `scaleA`, `scaleB`, `thresholdTau`, `cutoffSigma`, `tau_asymp`, `tau_laplace_asymp`, `sigma_laplace_tendsto_zero`, `scale_change_asymp` | `Papers/arxiv-2012.03222/LaplaceSum.lean` |
| Theorem 2 (`main.tex:198-212`) | `main_theorem_unit`, `main_theorem`, `exists_ornsteinUhlenbeck_main_theorem` | `Papers/arxiv-2012.03222/MainTheorem.lean` |
| Interval partition, events $\mathcal{E}_1$–$\mathcal{E}_4$, sandwich & parameter schedule (`main.tex:240-314, 472, 526-530, 691-699`) | `longInterval`, `shortInterval`, `finsetI1`–`finsetI3`, `eventE1`–`eventE4`, `measureReal_eventE2_le_eventE1`, `measureReal_eventE1_le_add_eventE2`, `sParam`, `δParam`, `hParam`, `ℓParam`, `RParam` | `Papers/arxiv-2012.03222/Defs.lean` |
| Negligible-event limits for $\mathcal{E}_1 \setminus \mathcal{E}_2$, $\mathcal{E}_3$, $\mathcal{E}_4$ (`main.tex:322-418`) | `tendsto_eventE1_sub_eventE2`, `tendsto_eventE3_zero`, `tendsto_eventE4_zero` | `Papers/arxiv-2012.03222/BlockBounds.lean` |
| Lemma 3 (`main.tex:374-381, 703-733`) | `laplace_sum_asymp`, `laplace_sum_asymp_rpow`, `laplaceTailIntegral_asymp` | `Papers/arxiv-2012.03222/LaplaceSum.lean` |
| Slepian's lemma & Eq. (11) (`main.tex:425-453`) | `slepian_vector_lemma`, `slepian_vector_nonneg_lemma`, `slepian_process_lemma` (backed by `ProbabilityTheory.slepian_measure_exists_ge`, `ProbabilityTheory.slepian_process_exists_sSup_ge`) | `Papers/arxiv-2012.03222/BlockBounds.lean`, `PaperLib/Probability/Gaussian/Slepian.lean` |
| Upper & lower Slepian comparison bounds on $1 - \mathbb{P}(\mathcal{E}_1)$ (`main.tex:456-701`) | `eventually_one_sub_eventE1_le`, `eventually_le_one_sub_eventE1`, `tendsto_one_sub_eventE1` | `Papers/arxiv-2012.03222/SlepianBounds.lean` |
| Counterexamples to the unnormalized / decay-free forms of Lemma 1 | `counterexample_pickandsPiterbarg_unnormalized_limsup`, `counterexample_pickandsPiterbarg_without_berman_decay` | `Papers/arxiv-2012.03222/Counterexamples.lean` |

## Supporting Reusable Library Modules (`PaperLib/Probability/`)

All reusable Gaussian-process and extreme-value theorems proved for this formalization reside in concrete `PaperLib` leaf modules:

- `PaperLib/Probability/Gaussian/Slepian.lean` — Slepian's comparison inequality for finite Gaussian vectors and continuous-path Gaussian processes.
- `PaperLib/Probability/Gaussian/DyadicChaining.lean` — 1D/2D dyadic chaining, Gaussian orthogonalization, and rectangular supremum tail bounds.
- `PaperLib/Probability/Gaussian/BermanComparison.lean` — Berman's normal comparison inequality and block-independence comparison.
- `PaperLib/Probability/ExtremeValue/StationaryGaussian.lean` — centered continuous-time stationary Gaussian processes (`IsCenteredStationaryGaussianProcess`), rescaling, stationary Ornstein–Uhlenbeck construction, independent-block Gaussian mixtures, and continuity of `CFC.sqrt`.
- `PaperLib/Probability/ExtremeValue/PickandsConstant.lean` — Pickands window functional `pickandsConstWindow`, identification with upstream `pickandsHorizon`/`pickandsConst`, subadditivity, Fekete limit, zero-axiom strict positivity (`zero_lt_pickandsConst`), and exact evaluation $\mathcal{H}_1 = 1$ (`pickandsConst_one`).
- `PaperLib/Probability/ExtremeValue/PickandsGridWindow.lean` — dyadic grid approximations of Pickands window constants and Gaussian max-drift portmanteau bounds.
- `PaperLib/Probability/ExtremeValue/PickandsShortInterval.lean` — short-interval Pickands asymptotics on $[0, S u^{-2/\alpha}]$.
- `PaperLib/Probability/ExtremeValue/PickandsDoubleSum.lean` — near- and far-block bivariate Pickands–Piterbarg double-sum bounds.
- `PaperLib/Probability/ExtremeValue/PickandsSubexp.lean` — sub-exponential variable-interval Pickands–Piterbarg asymptotics (`pickands_piterbarg_subexp`).
- `PaperLib/Probability/ExtremeValue/PickandsPiterbarg.lean` — full variable-interval Pickands–Piterbarg asymptotics under Berman's condition (`pickands_piterbarg_uniform`, `pickands_piterbarg_tendsto`).

## Formalization Notes

Notes 1–2 below concern the stated hypotheses of the auxiliary Pickands–Piterbarg lemma (Lemma 1, `main.tex:170-183`, `arXiv:2012.03222v1`), and Note 3 documents an implicit positivity guard in Lemma 3 (`main.tex:374-381`). None affects Theorem 2, which explicitly imposes Berman's logarithmic covariance decay Eq. (2) and applies Lemma 3 only to positive step sizes.

1. **Variance normalization in Lemma 1 (`main.tex:170-183`, `arXiv:2012.03222v1`)**:
   - The stated lemma pairs Eq. (1) for general variance $v^2 = \rho(0) > 0$ with the unnormalized tail condition $\limsup_{t \to \infty} \rho(t) < 1$. When $v < 1$, this condition holds automatically even for periodic processes whose correlation equals $1$ along arbitrarily large lags.
   - `Papers.arxiv_2012_03222.counterexample_pickandsPiterbarg_unnormalized_limsup` in [`Counterexamples.lean`](Papers/arxiv_2012_03222/Counterexamples.lean) constructs the centered stationary Gaussian process $Y(t) = \frac{1}{2}(Z_1 \cos t + Z_2 \sin t)$ ($v = 1/2$, $Q = 1/2$, $\alpha = 2$, $\rho(t) = \frac{1}{4}\cos t$, $\limsup_{t \to \infty} \rho(t) = 1/4 < 1$) and shows that along $t_n = 2\pi(n + 1)$, $x_n = n + 1$, both $t_n x_n^{2/\alpha} \to \infty$ and the Pickands–Piterbarg right-hand side vanish, while the ratio of $\mathbb{P}(\max_{s \in [0, t_n]} Y(s) \ge x_n)$ to the Pickands–Piterbarg right-hand side tends to $0$ rather than $1$.
   - The intended normalization is $\limsup_{t \to \infty} \rho(t) < v^2$ (coupled with the horizon or decay condition in Note 2).

2. **Exponential-horizon requirement in Lemma 1 (`main.tex:170-183`, `arXiv:2012.03222v1`)**:
   - Even after normalizing to $v = 1$ and $\limsup_{t \to \infty} \rho(t) < v^2$, the stated asymptotic for all $(t, x)$ with $t x^{2/\alpha} \to \infty$ and vanishing right-hand side fails when $t$ grows as $\exp(\gamma (x/v)^2)$ with $\gamma$ above the critical threshold determined by $\limsup_{t \to \infty} \rho(t)/v^2$: a persistent positive long-range correlation causes block maxima to cluster around a common Gaussian shift.
   - `Papers.arxiv_2012_03222.counterexample_pickandsPiterbarg_without_berman_decay` in [`Counterexamples.lean`](Papers/arxiv_2012_03222/Counterexamples.lean) constructs $Y(t) = \frac{1}{\sqrt{2}}\,\xi + \frac{1}{\sqrt{2}}\,U(t)$ ($U$ standard stationary Ornstein–Uhlenbeck, $\xi \sim \mathcal{N}(0, 1)$ independent; $v = 1$, $Q = 1/2$, $\alpha = 1$, $\rho(t) = \frac{1}{2} + \frac{1}{2} e^{-|t|}$, $\limsup_{t \to \infty} \rho(t) = 1/2 < 1$) and proves that along $x_n = n + 1$, $t_n = \exp(0.49\, x_n^2)$, the Pickands–Piterbarg conditions hold while the ratio of $\mathbb{P}(\max_{s \in [0, t_n]} Y(s) \ge x_n)$ to the Pickands–Piterbarg right-hand side tends to $0$ rather than $1$.
   - Two sharp forms are formalized under standard Lean axioms: (i) the full variable-$t$ regime under Berman's condition Eq. (2) (`Papers.arxiv_2012_03222.pickands_piterbarg_lemma` / `ProbabilityTheory.pickands_piterbarg_tendsto`), which is the form used throughout the proof of Theorem 2; and (ii) the sub-exponential regime under $\limsup_{t \to \infty} \rho(t) < v^2$ (`Papers.arxiv_2012_03222.pickands_piterbarg_lemma_subexp` / `ProbabilityTheory.pickands_piterbarg_subexp`), holding uniformly for $t \le \exp(\gamma (x/v)^2)$ with $\gamma < (1 - r)/(2(1 + r))$ where $r = \max(\limsup_{t \to \infty} \rho(t)/v^2, 0) < 1$.

3. **Positivity and one-sided limit in Lemma 3 (`main.tex:374-381`, `arXiv:2012.03222v1`)**:
   - Lemma 3 states the discretized Laplace tail-sum asymptotic as $\varepsilon \to 0$ under $\theta\varepsilon \to \infty$, $a = o(\theta)$, and $\theta a \varepsilon^2 \to 0$, without explicitly writing $a(\varepsilon) > 0$ (and $\varepsilon \to 0^+$).
   - In all intended applications ($a \in \{1, \ell + s, (\ell + s)/\sqrt{1 - \delta^2}\}$), $a(\varepsilon) > 0$ holds automatically; if $a(\varepsilon) < 0$, however, the summation condition $a(\varepsilon) i + b(\varepsilon) \ge \theta(\varepsilon)$ sums over $i \le (\theta - b)/a$ and the asymptotic ratio against $\frac{1}{a\varepsilon}(\theta\varepsilon)^{2/\alpha - 2}\exp(-(\theta\varepsilon)^2/2)$ becomes $-1$ rather than $1$.
   - Both `Papers.arxiv_2012_03222.laplace_sum_asymp` and `Papers.arxiv_2012_03222.laplace_sum_asymp_rpow` in [`LaplaceSum.lean`](Papers/arxiv_2012_03222/LaplaceSum.lean) formalize the asymptotic along the one-sided filter `𝓝[>] 0` with the intended eventual positivity guard `ha_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < a ε`.
