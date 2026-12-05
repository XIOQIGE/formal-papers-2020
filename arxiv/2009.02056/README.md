# On Extropy of Past Lifetime Distribution (`arXiv:2009.02056v1`)

## Source & Attribution

- **Title**: *On extropy of past lifetime distribution*
- **Author(s)**: Osman Kamari, Francesco Buono
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2009.02056 (`arXiv:2009.02056v1`, 2020-09-04); DOI: https://doi.org/10.1007/s11587-020-00488-7
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean module root**: `Papers.arxiv_2009_02056` (`Papers/arxiv_2009_02056/*.lean`)

## Scope

All formalizable definitions, integral formulas, inequalities, examples, remarks, theorems, and characterization results in Sections 1–3 of `arXiv:2009.02056v1` (`kamaribuono.tex`, stopping strictly at `\end{document}`) are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms. Sections 4 and 5 (Conclusion and Acknowledgement) contain narrative remarks and funding acknowledgements only. Four statement discrepancies identified in the compiled manuscript—including a translation-invariance counterexample to Lemma 3.1, with Theorem 3.3 surviving unmodified—are documented with compiling counterexamples and sharp amended formulations in `## Formalization Notes`.

## Module Organization

General extropy and order-statistic infrastructure lives in `PaperLib.InformationTheory.Extropy`:

- `PaperLib.InformationTheory.Extropy.Basic` — Lebesgue extropy $J(\mu) = -\frac{1}{2}\int (\mathrm{d}\mu/\mathrm{d}\lambda)^2\,\mathrm{d}\lambda$, Radon–Nikodym and Lebesgue-density evaluations, affine scaling/translation invariance, uniform and exponential closed forms.
- `PaperLib.InformationTheory.Extropy.PastLifetime` — `pastLifetimeMeasure`, `residualLifetimeMeasure`, `pastExtropy`, `residualExtropy`, `reversedHazardRate`, dynamic integral formulas, Remark 1 limit, functional relation, ODE and $-\frac{1}{4}\tau$ monotonicity characterizations, reversed-hazard reconstruction and uniqueness, and quantile monotonicity.
- `PaperLib.InformationTheory.Extropy.OrderStatistics` — `orderStatMeasure`, `maxOrderStatMeasure`, `minOrderStatMeasure`, CDF and density formulas, conditioning identities, sample-size antitonicity for parallel systems (Theorem 3.1), and the $-\frac{1}{2}\tau$ lower bound (Theorem 3.2).
- `PaperLib.InformationTheory.Extropy.Characterization` — quantile integral formula for sample maxima, even-moment completeness on $(0, 1)$, translation and shared-endpoint uniqueness from extropy of sample maxima, uniqueness from past extropy of sample maxima on bounded-below and nonnegative supports, and sharpness witnesses.

Paper-specific specializations, parametric calculations, counterexamples, and non-vacuity theorems live in `Papers/arxiv_2009_02056/` under `namespace Papers.arxiv_2009_02056`:

- `PastExtropyProperties.lean` — nonnegative-support formulas from Sections 1–2, Definition 1, Theorems 2.1–2.3, Definition 2, Remark 2, and `twoTentMeasure` counterexample.
- `Examples.lean` — Example 1, Example 2, Remark 3, and explicit counterexamples for Examples 1(b) and 1(c).
- `OrderStatistics.lean` — Section 3 conditional past-lifetime CDFs of parallel systems, Theorems 3.1–3.2, rate-parameterized Weibull unimodality, and Examples 3–4 (including Figures 1–3 behavior).
- `Characterization.lean` — Lemma 3.1 (counterexample `uniformMeasure 0 1` vs `uniformMeasure 1 2`, shift characterization, and equal-endpoint repair), Theorem 3.3, and joint non-vacuity witnesses (`expMeasure 1`, `wideTwoTentMeasure`, `weibullMeasure 2 1`, uniform laws).

## Source-to-Lean Correspondence

All paper-local declarations live in `namespace Papers.arxiv_2009_02056`; shared extropy, stochastic-order, and order-statistic primitives are imported from `PaperLib.InformationTheory.Extropy.*` (`InformationTheory` / `ProbabilityTheory`).

| Source Item (`kamaribuono.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Sec. 1, Eq. (2) (`kamaribuono.tex:102-105`) | `InformationTheory.extropy`, `InformationTheory.extropy_nonpos`, `Papers.arxiv_2009_02056.extropy_eq_integral_Ioi_of_nonneg` | Faithful |
| Sec. 1, Eq. (3) (`kamaribuono.tex:131-133`) | `InformationTheory.residualLifetimeMeasure`, `InformationTheory.residualExtropy`, `InformationTheory.residualExtropy_eq_integral_of_eq_withDensity`, `Papers.arxiv_2009_02056.residualLifetimeMeasure_eq_withDensity`, `Papers.arxiv_2009_02056.residualExtropy_eq_integral_shifted_Ioi` | Faithful |
| Sec. 1, Eq. (4) (`kamaribuono.tex:154-158`) | `InformationTheory.pastLifetimeMeasure`, `InformationTheory.pastExtropy`, `InformationTheory.pastExtropy_nonpos`, `Papers.arxiv_2009_02056.pastLifetimeMeasure_eq_withDensity_Ioo_of_nonneg`, `Papers.arxiv_2009_02056.pastExtropy_eq_integral_Ioo_of_nonneg` | Faithful |
| Sec. 1, Remark 1 (`kamaribuono.tex:160-162`) | `InformationTheory.tendsto_pastExtropy_atTop`, `Papers.arxiv_2009_02056.tendsto_pastExtropy_atTop_of_sq` | Faithful |
| Sec. 2, Eq. (5) (`kamaribuono.tex:178-182`) | `InformationTheory.pastExtropy_eq_intervalIntegral_of_eq_withDensity`, `InformationTheory.pastExtropy_nonpos`, `Papers.arxiv_2009_02056.tendsto_pastExtropy_atTop_of_sq` | Faithful |
| Sec. 2, Example 1(a) (`kamaribuono.tex:187-188`) | `Papers.arxiv_2009_02056.pastExtropy_expMeasure_le`, `Papers.arxiv_2009_02056.pastExtropy_expMeasure`, `Papers.arxiv_2009_02056.strictMonoOn_pastExtropy_expMeasure`, `Papers.arxiv_2009_02056.isIncreasingPastExtropyOn_expMeasure` | Faithful |
| Sec. 2, Example 1(b) (`kamaribuono.tex:189`) | `Papers.arxiv_2009_02056.pastExtropy_uniformMeasure_le`, `Papers.arxiv_2009_02056.pastExtropy_uniformMeasure_Ioc`, `Papers.arxiv_2009_02056.pastExtropy_uniformMeasure_ge`, `Papers.arxiv_2009_02056.not_pastExtropy_uniformMeasure_eq_of_gt` | Repaired (see `## Formalization Notes`) |
| Sec. 2, Example 1(c) (`kamaribuono.tex:190`) | `Papers.arxiv_2009_02056.pastExtropy_kumaraswamyMeasure_one_le`, `Papers.arxiv_2009_02056.pastExtropy_kumaraswamyMeasure_one_Ioc`, `Papers.arxiv_2009_02056.pastExtropy_kumaraswamyMeasure_one_ge`, `Papers.arxiv_2009_02056.not_integrableOn_sq_kumaraswamyPDFReal_one_of_le_half`, `Papers.arxiv_2009_02056.not_pastExtropy_kumaraswamyMeasure_one_eq_of_le_half`, `Papers.arxiv_2009_02056.not_pastExtropy_kumaraswamyMeasure_one_eq_of_one_lt` | Repaired (see `## Formalization Notes`) |
| Sec. 2, Example 1(d) (`kamaribuono.tex:191`) | `Papers.arxiv_2009_02056.pastExtropy_paretoMeasure_le`, `Papers.arxiv_2009_02056.pastExtropy_paretoMeasure_of_lt` | Faithful |
| Sec. 2, Functional relation (`kamaribuono.tex:196-198`) | `InformationTheory.cdf_sq_mul_pastExtropy_add_survivalFun_sq_mul_residualExtropy`, `Papers.arxiv_2009_02056.cdf_sq_mul_pastExtropy_add_survivalFun_sq_mul_residualExtropy_of_eq_withDensity` | Faithful |
| Sec. 2, Reversed-hazard rewrite (`kamaribuono.tex:208-211`) | `InformationTheory.reversedHazardRate`, `Papers.arxiv_2009_02056.pastExtropy_eq_neg_reversedHazardRate_sq_div_mul_intervalIntegral` | Faithful |
| Sec. 2, Definition 1 (`kamaribuono.tex:213-215`) | `Papers.arxiv_2009_02056.IsIncreasingPastExtropyOn`, `Papers.arxiv_2009_02056.IsDecreasingPastExtropyOn` | Faithful |
| Sec. 2, Theorem 2.1 (`kamaribuono.tex:217-234`), increasing | `InformationTheory.hasDerivAt_pastExtropy`, `InformationTheory.monotoneOn_pastExtropy_iff`, `Papers.arxiv_2009_02056.isIncreasingPastExtropyOn_iff_le_neg_quarter_reversedHazardRate` | Faithful |
| Sec. 2, Theorem 2.1 (`kamaribuono.tex:217-234`), decreasing | `InformationTheory.antitoneOn_pastExtropy_iff`, `Papers.arxiv_2009_02056.isDecreasingPastExtropyOn_iff_neg_quarter_reversedHazardRate_le`, `Papers.arxiv_2009_02056.not_neg_quarter_reversedHazardRate_le_pastExtropy_twoTentMeasure` | Repaired (see `## Formalization Notes`) |
| Sec. 2, Theorem 2.2 & Eq. (6) (`kamaribuono.tex:236-254`) | `Papers.arxiv_2009_02056.pastExtropy_eq_intervalIntegral_reversedHazardRate`, `Papers.arxiv_2009_02056.pastExtropy_eq_integral_reversedHazardRate`, `InformationTheory.eq_of_reversedHazardRate_ae_eq`, `InformationTheory.pastExtropy_eq_of_reversedHazardRate_ae_eq`, `Papers.arxiv_2009_02056.pastExtropy_eq_of_reversedHazardRate_ae_eq_Ioi` | Faithful |
| Sec. 2, Example 2 (`kamaribuono.tex:256-264`) | `Papers.arxiv_2009_02056.reversedHazardRate_expMeasure`, `Papers.arxiv_2009_02056.integral_reversedHazardRate_Ioi_expMeasure`, `Papers.arxiv_2009_02056.pastExtropy_expMeasure_eq_integral_reversedHazardRate` | Faithful |
| Sec. 2, Definition 2 & Remark 2 (`kamaribuono.tex:268-278`) | `ProbabilityTheory.IsLikelihoodRatioDominated`, `ProbabilityTheory.IsStochasticallyDominated`, `Papers.arxiv_2009_02056.isLikelihoodRatioDominated_of_antitoneOn_div`, `Papers.arxiv_2009_02056.isStochasticallyDominated_iff_survivalFun_le_of_nonneg`, `Papers.arxiv_2009_02056.isStochasticallyDominated_withDensity_of_antitoneOn_div`, `Papers.arxiv_2009_02056.isStochasticallyDominated_iff_forall_integral_antitone`, `Papers.arxiv_2009_02056.isStochasticallyDominated_iff_forall_integral_monotone` | Faithful |
| Sec. 2, Theorem 2.3 (`kamaribuono.tex:280-300`) | `InformationTheory.pastExtropy_eq_neg_div_mul_integral_uniformMeasure`, `Papers.arxiv_2009_02056.pastExtropy_eq_neg_div_mul_integral_quantile_Ioo`, `InformationTheory.monotoneOn_pastExtropy_of_antitoneOn_comp_quantile`, `Papers.arxiv_2009_02056.isIncreasingPastExtropyOn_of_antitoneOn_comp_quantile`, `Papers.arxiv_2009_02056.isIncreasingPastExtropyOn_Ioi_zero_of_antitoneOn_comp_quantile` | Faithful |
| Sec. 2, Remark 3 (`kamaribuono.tex:302-304`) | `Papers.arxiv_2009_02056.cdf_kumaraswamyMeasure_two_one`, `Papers.arxiv_2009_02056.kumaraswamyPDFReal_two_one_quantile`, `Papers.arxiv_2009_02056.strictMonoOn_kumaraswamyPDFReal_two_one_comp_quantile`, `Papers.arxiv_2009_02056.pastExtropy_kumaraswamyMeasure_two_one_Ioc`, `Papers.arxiv_2009_02056.strictMonoOn_pastExtropy_kumaraswamyMeasure_two_one`, `Papers.arxiv_2009_02056.isIncreasingPastExtropyOn_kumaraswamyMeasure_two_one`, `Papers.arxiv_2009_02056.exists_strictMonoOn_comp_quantile_isIncreasingPastExtropyOn` | Faithful |
| Sec. 3, Parallel CDF & past-extropy formula (`kamaribuono.tex:310-313`) | `Papers.arxiv_2009_02056.cdf_pastLifetimeMeasure_of_nonneg`, `Papers.arxiv_2009_02056.cdf_pastLifetimeMeasure_maxOrderStatMeasure_of_nonneg`, `InformationTheory.pastLifetimeMeasure_maxOrderStatMeasure`, `InformationTheory.pastExtropy_maxOrderStatMeasure_eq_intervalIntegral`, `Papers.arxiv_2009_02056.pastExtropy_maxOrderStatMeasure_le_zero` | Faithful |
| Sec. 3, Theorem 3.1 (`kamaribuono.tex:315-318`) | `InformationTheory.antitoneOn_pastExtropy_maxOrderStatMeasure`, `Papers.arxiv_2009_02056.antitoneOn_pastExtropy_maxOrderStatMeasure_of_Icc_zero` | Generalizes |
| Sec. 3, Example 3 & Figs. 1–2 (`kamaribuono.tex:347-363`) | `Papers.arxiv_2009_02056.weibullPDFReal_rate_eq`, `Papers.arxiv_2009_02056.strictMonoOn_weibullPDFReal_rate`, `Papers.arxiv_2009_02056.strictAntiOn_weibullPDFReal_rate`, `Papers.arxiv_2009_02056.isMaxOn_weibullPDFReal_rate`, `Papers.arxiv_2009_02056.antitoneOn_pastExtropy_maxOrderStatMeasure_weibullMeasure_two_one`, `Papers.arxiv_2009_02056.pastExtropy_minOrderStatMeasure_weibull_one_lt_two`, `Papers.arxiv_2009_02056.not_antitoneOn_pastExtropy_minOrderStatMeasure_weibullMeasure_two_one` | Faithful |
| Sec. 3, Theorem 3.2 (`kamaribuono.tex:367-370`) | `InformationTheory.neg_reversedHazardRate_div_two_le_pastExtropy`, `Papers.arxiv_2009_02056.neg_reversedHazardRate_div_two_le_pastExtropy_of_Icc_zero` | Generalizes |
| Sec. 3, Example 4 & Fig. 3 (`kamaribuono.tex:381-388`) | `Papers.arxiv_2009_02056.neg_reversedHazardRate_div_two_le_pastExtropy_weibull_two_one`, `Papers.arxiv_2009_02056.not_neg_reversedHazardRate_div_two_le_pastExtropy_weibull_two_one` | Faithful |
| Sec. 3, Lemma 3.1 (`kamaribuono.tex:392-415`) | `InformationTheory.extropy_maxOrderStatMeasure_eq_integral_quantile`, `InformationTheory.ae_eq_zero_Ioo_of_forall_integral_even_pow_mul_eq_zero`, `Papers.arxiv_2009_02056.eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq`, `Papers.arxiv_2009_02056.eq_of_forall_extropy_maxOrderStatMeasure_eq_of_nonneg`, `Papers.arxiv_2009_02056.counterexample_extropy_maxOrderStatMeasure_eq_of_nonneg` | Refuted & Repaired (see `## Formalization Notes`) |
| Sec. 3, Theorem 3.3 (`kamaribuono.tex:417-422`) | `Papers.arxiv_2009_02056.eq_iff_forall_pastExtropy_maxOrderStatMeasure_eq_of_nonneg`, `Papers.arxiv_2009_02056.eq_iff_forall_pastExtropy_maxOrderStatMeasure_eq`, `InformationTheory.exists_ne_forall_pastExtropy_maxOrderStatMeasure_eq_of_not_bddBelow` | Faithful / Generalizes |

## Joint Non-Vacuity Witnesses

Concrete probability distributions satisfying every hypothesis of the main characterizations simultaneously:

- **`(weibullMeasure 1 1, expMeasure 1)`** (`Papers.arxiv_2009_02056.nonvacuity_expMeasure_theorems`, `Papers.arxiv_2009_02056.nonvacuity_orderStats_characterizations`): unbounded-support positive smooth densities jointly satisfying `isIncreasingPastExtropyOn_iff_le_neg_quarter_reversedHazardRate`, `pastExtropy_eq_intervalIntegral_reversedHazardRate`, `isIncreasingPastExtropyOn_Ioi_zero_of_antitoneOn_comp_quantile`, `eq_of_forall_extropy_maxOrderStatMeasure_eq_of_nonneg`, and `eq_iff_forall_pastExtropy_maxOrderStatMeasure_eq_of_nonneg` (deducing `weibullMeasure 1 1 = expMeasure 1` without prior identification).
- **`wideTwoTentMeasure`** (`Papers.arxiv_2009_02056.nonvacuity_wideTwoTentMeasure_decreasing`): continuous bimodal probability density supported on $[0, 10] \cup [10, 11]$ jointly satisfying every hypothesis of `isDecreasingPastExtropyOn_iff_neg_quarter_reversedHazardRate_le` on $(10 + 1/10, 10 + 1/2)$, where past extropy is strictly decreasing (`pastExtropy(10 + 2/5) < pastExtropy(10 + 1/5)`).
- **`weibullMeasure 2 1`** (`Papers.arxiv_2009_02056.antitoneOn_pastExtropy_maxOrderStatMeasure_weibullMeasure_two_one`, `Papers.arxiv_2009_02056.neg_reversedHazardRate_div_two_le_pastExtropy_weibull_two_one`, `Papers.arxiv_2009_02056.nonvacuity_orderStats_characterizations`): unimodal Weibull law jointly satisfying Theorems 3.1 and 3.2 below $T = \sqrt{2}/2$ and separating the sample minimum counterexample and $t = 3$ refutation.
- **`(uniformMeasure 0 1, uniformMeasure 1 2)`** (`Papers.arxiv_2009_02056.counterexample_extropy_maxOrderStatMeasure_eq_of_nonneg`, `Papers.arxiv_2009_02056.nonvacuity_orderStats_characterizations`): jointly inhabits the translation characterization `eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq` with nonzero shift $C = 1$.

## Formalization Notes

- **Positive conditioning event ($F(t) > 0$) and quantile domain $(0, 1)$:** Section 1 of the paper defines ${}_t X = (t - X \mid X < t)$ for $t > 0$ assuming the conditioning event $\{X < t\}$ has positive probability $F(t) > 0$, whereas totalized Lean conditional measures assign $0$ (and `pastExtropy μ t = 0`) wherever $F(t) = 0$. In Theorem 2.3 (`Papers.arxiv_2009_02056.isIncreasingPastExtropyOn_of_antitoneOn_comp_quantile`), this boundary condition is explicit: monotonicity holds on $\{t : F(t) > 0\}$ (and specializes to $(0, \infty)$ whenever $F(t) > 0$ for all $t > 0$, as in `Papers.arxiv_2009_02056.isIncreasingPastExtropyOn_Ioi_zero_of_antitoneOn_comp_quantile`). Likewise, in Example 1(d), the Pareto closed form holds on $x_0 < t$ where $F(t) > 0$.
- **Support convention in Theorem 3.3:** While Lemma 3.1 requires matching lower support endpoints to rule out nonnegative translates, Theorem 3.3 as stated in `kamaribuono.tex:417-422` holds without modification for nonnegative lifetimes because `{t ≥ 0 : pastExtropy (maxOrderStatMeasure 1 μ) t < 0}` identifies the common lower support infimum. The general theorem `Papers.arxiv_2009_02056.eq_iff_forall_pastExtropy_maxOrderStatMeasure_eq` extends this to arbitrary bounded-below supports, while `InformationTheory.exists_ne_forall_pastExtropy_maxOrderStatMeasure_eq_of_not_bddBelow` shows via the reflected exponential law that boundedness below cannot be dropped.
- **ODE reconstruction in Theorem 2.2:** Both the finite-interval ODE formula (`kamaribuono.tex:247`, `Papers.arxiv_2009_02056.pastExtropy_eq_intervalIntegral_reversedHazardRate`) and the tail-integral formula Eq. (6) (`kamaribuono.tex:250-253`, `Papers.arxiv_2009_02056.pastExtropy_eq_integral_reversedHazardRate`) are formalized, together with full determination of `pastExtropy μ` from `τ` alone on $(0, \infty)$ (`Papers.arxiv_2009_02056.pastExtropy_eq_of_reversedHazardRate_ae_eq_Ioi`).

The notes below record mathematical statement discrepancies identified while formalizing Osman Kamari and Francesco Buono, *On extropy of past lifetime distribution*, in `kamaribuono.tex` (`arXiv:2009.02056v1`, 2020-09-04). Each entry cites the exact location in the compiled LaTeX source, summarizes a compiling Lean counterexample on genuine probability distributions satisfying every standing paper assumption, and identifies the sharp amended theorem.

---

### 1. Example 1(b): Missing Domain Bound $t \le b$ for Uniform Past Extropy

- **Source location:** `kamaribuono.tex:189` (`arXiv:2009.02056v1`, Section 2, Example 1, item b):
  > If $X \sim U(0, b)$, then $J({}_t X) = -\frac{1}{2t}$.
- **Statement discrepancy:** For $X \sim U(0, b)$ with $b > 0$ and standing $t > 0$, one has $F(t) = \min(t/b, 1) > 0$. The formula $-\frac{1}{2t}$ holds on $0 < t \le b$, where ${}_t X \sim U(0, t)$. For $t > b$, however, $\mathbb{P}(X < t) = F(t) = 1$, so ${}_t X = t - X \sim U(t - b, t)$ has constant extropy $J({}_t X) = J(X) = -\frac{1}{2b}$ independent of $t$.
- **Counterexample (`Examples.lean`):** `Papers.arxiv_2009_02056.not_pastExtropy_uniformMeasure_eq_of_gt` proves for $X \sim U(0, 1)$ at $t = 2 > 1$ that $0 < F(2) = 1$ yet
  $$\mathrm{pastExtropy}\;(\mathrm{uniformMeasure}\;0\;1)\;2 = -\frac{1}{2} \neq -\frac{1}{4} = -\frac{1}{2 \cdot 2}.$$
- **Sharp amended statements (`Examples.lean`):**
  - `Papers.arxiv_2009_02056.pastExtropy_uniformMeasure_Ioc`: for $0 < t \le b$, $J({}_t X) = -\frac{1}{2t}$.
  - `Papers.arxiv_2009_02056.pastExtropy_uniformMeasure_ge`: for $b \le t$, $J({}_t X) = -\frac{1}{2b}$.
  - `Papers.arxiv_2009_02056.pastExtropy_uniformMeasure_le`: for $t \le 0$, $\mathrm{pastExtropy}\;(\mathrm{uniformMeasure}\;0\;b)\;t = 0$.

---

### 2. Example 1(c): Missing Shape Bound $\alpha > \frac{1}{2}$ and Domain Bound $t \le 1$ for Power Laws

- **Source location:** `kamaribuono.tex:190` (`arXiv:2009.02056v1`, Section 2, Example 1, item c):
  > If $X$ has power distribution with parameter $\alpha > 0$, i.e. $f(x) = \alpha x^{\alpha - 1}$, $0 < x < 1$, then $J({}_t X) = \frac{-\alpha^2}{2(2\alpha - 1)t}$.
- **Statement discrepancy:** Two conditions are omitted from the stated range $\alpha > 0$:
  1. **Square-integrability requires $\alpha > \frac{1}{2}$:** For $0 < \alpha \le \frac{1}{2}$ and any $t > 0$, $f(x)^2 = \alpha^2 x^{2\alpha - 2}$ has $2\alpha - 2 \le -1$, so $\int_0^{\min(t,1)} f(x)^2\,\mathrm{d}x = +\infty$ and $f_{{}_t X} \notin L^2(0, \infty)$. Moreover, at $\alpha = \frac{1}{2}$ the denominator $2(2\alpha - 1)t$ vanishes, while for $0 < \alpha < \frac{1}{2}$ the right-hand expression $\frac{-\alpha^2}{2(2\alpha - 1)t}$ is strictly positive despite $J({}_t X) \le 0$.
  2. **Upper domain requires $t \le 1$:** Even when $\alpha > \frac{1}{2}$, for $t > 1$ one has $F(t) = 1 > 0$, so $J({}_t X) = J(X) = \frac{-\alpha^2}{2(2\alpha - 1)}$ stabilizes rather than decaying as $1/t$.
- **Counterexamples (`Examples.lean`):**
  - `Papers.arxiv_2009_02056.not_integrableOn_sq_kumaraswamyPDFReal_one_of_le_half`: proves for all $0 < \alpha \le \frac{1}{2}$ and $t > 0$ that `fun x ↦ kumaraswamyPDFReal α 1 x ^ 2` is not Lebesgue integrable on $(-\infty, t)$.
  - `Papers.arxiv_2009_02056.not_pastExtropy_kumaraswamyMeasure_one_eq_of_le_half`: proves at $\alpha = \frac{1}{4}$, $t = \frac{1}{2}$ that $0 < F(1/2)$, $f^2$ is non-integrable, $\mathrm{pastExtropy} \le 0$, yet the paper's formula yields $+\frac{1}{16} > 0$.
  - `Papers.arxiv_2009_02056.not_pastExtropy_kumaraswamyMeasure_one_eq_of_one_lt`: proves at $\alpha = 2 > \frac{1}{2}$ and $t = 2 > 1$ that $0 < F(2) = 1$ yet $\mathrm{pastExtropy} = -\frac{2}{3} \neq -\frac{1}{3}$.
- **Sharp amended statements (`Examples.lean`):**
  - `Papers.arxiv_2009_02056.pastExtropy_kumaraswamyMeasure_one_Ioc`: for $\frac{1}{2} < \alpha$ and $0 < t \le 1$, $J({}_t X) = \frac{-\alpha^2}{2(2\alpha - 1)t}$.
  - `Papers.arxiv_2009_02056.pastExtropy_kumaraswamyMeasure_one_ge`: for $\frac{1}{2} < \alpha$ and $1 \le t$, $J({}_t X) = \frac{-\alpha^2}{2(2\alpha - 1)}$.

---

### 3. Theorem 2.1 (Decreasing Branch): Missing Strict Density Positivity $f(t) > 0$

- **Source location:** `kamaribuono.tex:217-234` (`arXiv:2009.02056v1`, Section 2, Theorem 2.1):
  > $J({}_t X)$ is increasing (decreasing) if and only if $J({}_t X) \le (\ge) \frac{-1}{4}\tau(t)$.
- **Statement discrepancy:** By the differential equation $\frac{\mathrm{d}}{\mathrm{d}t} J({}_t X) = -2\tau(t)\bigl(J({}_t X) + \frac{1}{4}\tau(t)\bigr)$, where $\tau(t) = f(t)/F(t) \ge 0$, the increasing equivalence holds whenever $F(t) > 0$ (if $\tau(t) = 0$, both $\frac{\mathrm{d}}{\mathrm{d}t} J({}_t X) = 0$ and $J({}_t X) \le 0 = -\frac{1}{4}\tau(t)$ hold). In the decreasing branch, however, passing from $-2\tau(t)\bigl(J({}_t X) + \frac{1}{4}\tau(t)\bigr) \le 0$ to $J({}_t X) \ge -\frac{1}{4}\tau(t)$ requires dividing by $\tau(t) > 0$, i.e., $f(t) > 0$. Whenever a continuous nonnegative density vanishes on an interior gap interval $[a, b]$ with $F(a) > 0$, $J({}_t X)$ is constant (hence non-increasing) and strictly negative on $[a, b]$, while $-\frac{1}{4}\tau(t) = 0 > J({}_t X)$.
- **Counterexample (`PastExtropyProperties.lean`):** `Papers.arxiv_2009_02056.not_neg_quarter_reversedHazardRate_le_pastExtropy_twoTentMeasure` exhibits `twoTentMeasure`, defined by the continuous nonnegative square-integrable probability density `twoTentDensity x = max (1 - |2 * x - 1|) 0 + max (1 - |2 * x - 5|) 0` on $[0, 1] \cup [2, 3]$ with zero mass on $(-\infty, 0)$. On $[1, 2]$, $F(t) = \frac{1}{2} > 0$ and $\mathrm{pastExtropy}\;\mathrm{twoTentMeasure}\;t = -\frac{2}{3}$ is constant (so `IsDecreasingPastExtropyOn twoTentMeasure (Set.Icc 1 2)` holds), yet at $t = \frac{3}{2}$, $-\frac{1}{4}\tau(3/2) = 0 > -\frac{2}{3}$.
- **Sharp amended statements (`PastExtropyProperties.lean`, `PaperLib.InformationTheory.Extropy.PastLifetime`):**
  - `Papers.arxiv_2009_02056.isDecreasingPastExtropyOn_iff_neg_quarter_reversedHazardRate_le` and `InformationTheory.antitoneOn_pastExtropy_iff` add `∀ t ∈ D, 0 < f t` to obtain the exact equivalence for the decreasing branch, while `Papers.arxiv_2009_02056.isIncreasingPastExtropyOn_iff_le_neg_quarter_reversedHazardRate` keeps the increasing equivalence free of `0 < f t`.

---

### 4. Lemma 3.1: Nonnegativity Determines Distributions Only Up to Translation

- **Source location:** `kamaribuono.tex:392-415` (`arXiv:2009.02056v1`, Section 3, Lemma 3.1):
  > Let $X$ and $Y$ be non-negative random variables such that $J(X_{n:n}) = J(Y_{n:n})$, $\forall n \ge 1$. Then $X \overset{d}{=} Y$.
- **Statement discrepancy:** Equating $J(X_{n:n}) = J(Y_{n:n})$ for all $n \ge 1$ proves $(F_X^{-1})'(v) = (F_Y^{-1})'(v)$ and hence $F_X^{-1}(v) = F_Y^{-1}(v) + C$ on $(0, 1)$. In the final sentence of the proof (`kamaribuono.tex:414`), the manuscript writes *"But for $v = 0$ we have $F_X^{-1}(0) = F_Y^{-1}(0) = 0$ and so $C = 0$"*. However, nonnegativity $X, Y \ge 0$ does not force the lower endpoints of the supports of $X$ and $Y$ to be $0$. Because both `maxOrderStatMeasure n` and Lebesgue `extropy` are translation-invariant ($J((X + C)_{n:n}) = J(X_{n:n} + C) = J(X_{n:n})$), shifting any nonnegative random variable $X \ge 0$ by any $C > 0$ produces a distinct nonnegative random variable $Y = X + C \ge 0$ with identical sample-maximum extropies for every $n \ge 1$. Note that Theorem 3.3 (`kamaribuono.tex:417-422`) remains true as stated for nonnegative lifetimes because equality of $J({}_t X_{1:1})$ for all $t \ge 0$ determines equality of the lower support endpoints via $\{t \ge 0 : J({}_t X_{1:1}) < 0\}$.
- **Counterexamples (`Characterization.lean`, `PaperLib.InformationTheory.Extropy.Characterization`):**
  - `Papers.arxiv_2009_02056.counterexample_extropy_maxOrderStatMeasure_eq_of_nonneg` proves for `uniformMeasure 0 1` and `uniformMeasure 1 2` that both are nonnegative probability measures satisfying all open-interval continuous positive square-integrable density hypotheses and `extropy (maxOrderStatMeasure n μ) = extropy (maxOrderStatMeasure n ν)` for all $n \ge 1$, yet `μ ≠ ν`.
  - `InformationTheory.exists_ne_forall_extropy_maxOrderStatMeasure_eq` gives the same witness cleanly in terms of measures on $[0, \infty)$.
- **Sharp amended statements (`Characterization.lean`, `PaperLib.InformationTheory.Extropy.Characterization`):**
  - `Papers.arxiv_2009_02056.eq_map_add_const_of_forall_extropy_maxOrderStatMeasure_eq`: under open-interval continuous positive density regularity, equality of `extropy (maxOrderStatMeasure n _)` for all $n \ge 1$ characterizes distributions up to translation (`∃ C : ℝ, ν = μ.map (· + C)`).
  - `Papers.arxiv_2009_02056.eq_of_forall_extropy_maxOrderStatMeasure_eq_of_nonneg` and `InformationTheory.eq_of_forall_extropy_maxOrderStatMeasure_eq`: recover exact equality `μ = ν` when the lower support endpoints coincide (`sInf I₁ = sInf I₂`).
