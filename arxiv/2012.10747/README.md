# Two-Sided Inequalities for the Density Function's Maximum of Weighted Sum of Chi-Square Variables (`arXiv:2012.10747v1`)

Lean 4 formalization of Sergey G. Bobkov, Alexey A. Naumov, and Vladimir V. Ulyanov, *"Two-sided inequalities for the density function's maximum of weighted sum of chi-square variables"* (`arXiv:2012.10747v1`, 2020-12-19, `BNU_Arxiv_2020.tex`).

## Formalization Notes

All five formal theorem and lemma statements in `arXiv:2012.10747v1` (`BNU_Arxiv_2020.tex`: Theorem 1, Theorem 2, Lemma 1, Lemma 2, and Lemma 3) hold unconditionally as stated. During formalization, three local proof-step discrepancies were identified in the compiled Section 4 proofs and repaired in [`Errata.lean`](Papers/arxiv_2012_10747/Errata.lean):

---

### 1. Line 431 (`n = 1` density of $\lambda_1 Z_1^2$)

* **Source location**: `arXiv:2012.10747v1`, `BNU_Arxiv_2020.tex`, Section 4 (Proof of Theorem 1, line 431).
* **Note**: In the $n = 1$ case $W = \lambda_1 Z_1^2$, line 431 displays
  $$p(x) = \frac{1}{\sqrt{2\pi\lambda_1}}\,e^{-x/(2\lambda_1)} \qquad (x > 0),$$
  omitting the factor $x^{-1/2}$. The literal expression is bounded above by $(2\pi\lambda_1)^{-1/2}$ on $(0,\infty)$ (contradicting the observation on line 434 that $p$ is unbounded near $0$) and integrates over $(0,\infty)$ to $\sqrt{2/\pi} < 1$ when $\lambda_1 = 1$, so it is not a probability density.
* **Lean counterexample**: [`Papers.«arxiv_2012_10747».erratum_line431_counterexample_integral`](Papers/arxiv_2012_10747/Errata.lean) proves at $\lambda_1 = 1$ that `∫ x, literalOneWeightPDFReal 1 x = Real.sqrt (2 / Real.pi) < 1` and `∀ x, literalOneWeightPDFReal 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹`.
* **Formalization**: Differentiating the CDF $F(x) = 2\Phi(\sqrt{x/\lambda_1}) - 1$ on line 430 (matching lines 440 and 505) yields the true density
  $$p(x) = \frac{1}{\sqrt{2\pi\lambda_1 x}}\,e^{-x/(2\lambda_1)} \qquad (x > 0),$$
  verified in [`Papers.«arxiv_2012_10747».erratum_line431_repaired`](Papers/arxiv_2012_10747/Errata.lean) (`centralOneWeightPDFReal`), which integrates to $1$ and tends to $+\infty$ as $x \to 0^+$.

---

### 2. Line 634 (characteristic function of $(Z - a)^2$)

* **Source location**: `arXiv:2012.10747v1`, `BNU_Arxiv_2020.tex`, Section 4 (Proof of Theorem 2, line 634).
* **Note**: Line 634 writes
  $$\mathbb{E}\,e^{it(Z - a)^2} = \frac{1}{\sqrt{1 - 2it}}\,\exp\!\left\{a^2\,\frac{it}{1 - it}\right\},$$
  with denominator $1 - it$ instead of $1 - 2it$ in the exponential argument. The modulus formula on the very next display (lines 638–639),
  $$\left|\mathbb{E}\,e^{it(Z - a)^2}\right| = \frac{1}{(1 + 4t^2)^{1/4}}\,\exp\!\left\{-2a^2\,\frac{t^2}{1 + 4t^2}\right\},$$
  requires the denominator $1 - 2it$, because $\mathrm{Re}\!\left(\frac{it}{1 - 2it}\right) = \frac{-2t^2}{1 + 4t^2}$ whereas $\mathrm{Re}\!\left(\frac{it}{1 - it}\right) = \frac{-t^2}{1 + t^2}$.
* **Lean counterexample**: [`Papers.«arxiv_2012_10747».erratum_line634_counterexample`](Papers/arxiv_2012_10747/Errata.lean) evaluates both expressions at $a = 1, t = 1$, proving `‖literalSubSqCharFun 1 1‖ = 5^(-1/4) * exp(-1/2)` whereas `‖charFun ((gaussianReal 0 1).map (fun z ↦ (z - 1)^2)) 1‖ = 5^(-1/4) * exp(-2/5)`, hence inequality.
* **Formalization**: Replacing $1 - it$ by $1 - 2it$ yields the exact characteristic function and modulus identity for all $a, t \in \mathbb{R}$, proved in [`Papers.«arxiv_2012_10747».erratum_line634_repaired`](Papers/arxiv_2012_10747/Errata.lean) via `TauCeti.Probability.charFun_noncentralChiSquaredMeasure`.

---

### 3. Line 737 (tail integral bound in Theorem 2)

* **Source location**: `arXiv:2012.10747v1`, `BNU_Arxiv_2020.tex`, Section 4 (Proof of Theorem 2, lines 735–738).
* **Note**: After weakening $3\log(1 + 4t^2/3)$ to $3\log(1 + t^2)$ on line 663, lines 736–738 estimate
  $$e^{-3B_1/4} \int_{\sqrt{3}/2}^\infty \frac{dt}{(1 + t^2)^{3/4}} < 1.68\,e^{-3B_1/4} < \frac{1.85}{\sqrt{1 + B_1}}.$$
  In fact,
  $$\int_{\sqrt{3}/2}^\infty \frac{dt}{(1 + t^2)^{3/4}} \approx 1.874956 > 1.85 > 1.68,$$
  so both numerical bounds fail for the relaxed integrand (for instance at $B_1 = 0$, i.e. $a = 0$).
* **Lean counterexample**: [`Papers.«arxiv_2012_10747».erratum_line737_counterexample`](Papers/arxiv_2012_10747/Errata.lean) certifies `(1.85 : ℝ) < ∫ t in Set.Ioi (Real.sqrt 3 / 2), (1 + t ^ 2) ^ (-(3 / 4 : ℝ))` using the degree-7 binomial lower bound `one_add_rpow_neg_three_fourths_ge_deg7` on $[1, \infty)$ together with a uniform lower bound on $(\sqrt{3}/2, 1]$, and exhibits unit-normalized parameters (`n = 3`, $\lambda_k = 1/\sqrt{3}$, $a = 0$) violating `< 1.85 / √(1 + B₁)`.
* **Formalization**: Theorem 2 itself remains unconditionally true with the stated constant $2 / \sqrt{A_1 + B_1}$. Retaining the tighter factor $(1 + 4t^2/3)^{-3/4}$ already proved on line 663 reduces the tail integral to
  $$\int_{\sqrt{3}/2}^\infty \frac{dt}{(1 + 4t^2/3)^{3/4}} = \frac{\sqrt{3}}{2}\int_1^\infty \frac{du}{(1 + u^2)^{3/4}} \le 1.553 < 1.68,$$
  and combining this with $e^{-3B_1/4}\sqrt{1 + B_1} \le 1$ recovers the stated Theorem 2 bound unconditionally ([`Papers.«arxiv_2012_10747».erratum_line737_repaired`](Papers/arxiv_2012_10747/Errata.lean), [`Papers.«arxiv_2012_10747».erratum_line737_repaired_theorem2_upper`](Papers/arxiv_2012_10747/Errata.lean), and [`Papers.«arxiv_2012_10747».theorem2_unit_upper`](Papers/arxiv_2012_10747/CharFunBounds.lean)).

## Source & Attribution

* **Title**: Two-sided inequalities for the density function's maximum of weighted sum of chi-square variables
* **Authors / Creators**: Sergey G. Bobkov, Alexey A. Naumov, and Vladimir V. Ulyanov
* **Copyright**: Copyright © 2020 Sergey G. Bobkov, Alexey A. Naumov, and Vladimir V. Ulyanov (retained by the original authors under CC BY 4.0)
* **Source**: [https://arxiv.org/abs/2012.10747](https://arxiv.org/abs/2012.10747) (`arXiv:2012.10747v1`, submitted 2020-12-19; source TeX file `BNU_Arxiv_2020.tex`)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: Provided on an "AS-IS" basis without warranties or conditions of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Adaptation / Modification Notice**: This Lean 4 formalization (`Papers/arxiv-2012.10747.lean`, `Papers/arxiv-2012.10747/**/*.lean`, and `README.md`) is an AI-generated derivative work adapted from `arXiv:2012.10747v1`, translating and formalizing the mathematical definitions, theorem/lemma statements, and proofs in Lean 4, together with formal proof notes and repairs for three intermediate formulas in Section 4.
* **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Coverage**: All five mathematical statements in Sections 2–4 of `arXiv:2012.10747v1` are formalized faithfully on genuine finite-dimensional product Gaussian probability spaces (`Measure.pi`, `gaussianReal 0 1`) and Lebesgue Radon–Nikodym essential density suprema (`ProbabilityTheory.densityEssSup` in `ℝ≥0∞` and `ProbabilityTheory.densityMax` in `ℝ`):
  * **Theorem 1**: proved both in real-valued form for all `2 ≤ n` (`theorem1_central_weightedChiSq`) and in extended-nonnegative form for all `1 ≤ n` including divergence $M_\infty(W_0) = \infty$ at $n = 1$ (`theorem1_central_weightedChiSq_essSup`), with certified constant bounds `c₀ > 0.013` and `c₁ < 1.129`.
  * **Theorem 2**: unconditional lower bound in `ℝ≥0∞` for all `1 ≤ n` (`theorem2_weightedChiSq_lower_essSup`), unconditional lower bound in `ℝ` for all `2 ≤ n` (`theorem2_weightedChiSq_lower`), and two-sided bounds for all `1 ≤ n` under $\lambda_1^2 \le A_1 / 3$ (`theorem2_weightedChiSq_twoSided`, deriving $n \ge 3$ automatically).
  * **Lemma 1** (Statulyavichus' inequality and uniform attainment): proved in `PaperLib.Probability.Density.Statulyavichus` (`one_div_twelve_le_densityEssSup_sq_mul_evariance`, `one_div_twelve_le_densityMax_sq_mul_variance`, `densityMax_sq_mul_variance_uniformMeasure`).
  * **Lemma 2**: proved in `weightedChiSq_lower_essSup` and `weightedChiSq_lower`.
  * **Lemma 3**: proved for general $m \ge 1$ (`norm_charFun_centralWeightedChiSq_le`) together with the $m = 4$ bound $M(W) \le 1/2$ (`centralWeightedChiSq_m4_le_half`) and certified $m = 3$ bound $M(W) < 0.723$ (`centralWeightedChiSq_m3_lt`).
  * **Expository prose excluded**: Section 1 of the preprint consists of informal background discussion citing earlier infinite-dimensional Hilbert-space comparison papers (`GNSU19`, `NSTU18`, `christoph1996`); no separate theorem is stated there. The informal remark preceding Theorem 2 regarding infinite-dimensional Hilbert-space norms (and the prose note following Theorem 2 on the complementary case $\lambda_1^2 > A_1 / 3$) are likewise expository, whereas the remark's implication $\lambda_1^2 \le A_1 / 3 \implies n \ge 3$ is formalized as `three_le_of_antitone_sq_le_sumSq_div_three`.
* **Domain & convention notes**: Real-valued `densityMax` returns `0` when the underlying density is unbounded ($n = 1$), so real-valued `densityMax` bounds are stated for `2 ≤ n` alongside unconditional extended-real `densityEssSup` statements for `1 ≤ n`. See `## Formalization Notes` for three intermediate proof discrepancies in Section 4 (all main statements remain unconditionally true).

## Module Map

| Source section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| Entrypoint (`BNU_Arxiv_2020.tex`) | [`Papers/arxiv-2012.10747.lean`](Papers/arxiv_2012_10747/) | Re-exports all paper modules |
| Weighted sums, $A_1, A_2, B_1$, $c_0, c_1$, moments, PDFs | [`WeightedChiSqDefs.lean`](Papers/arxiv_2012_10747/WeightedChiSqDefs.lean) | `weightedChiSq`, `weightedChiSqA1`, `weightedChiSqA2`, `weightedChiSqB1`, `theorem1LowerConst_gt`, `theorem1UpperConst_lt`, `variance_weightedChiSq`, `hasPDF_weightedChiSq` |
| Convolution monotonicity & formulas | [`Convolution.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Density/Convolution.lean) | `conv_withDensity_measure_eq`, `densityEssSup_conv_le`, `IndepFun.densityEssSup_add_le_left`, `conv_withDensity_ofReal_Ioi_eq` |
| Statulyavichus' inequality (Lemma 1) | [`Statulyavichus.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Density/Statulyavichus.lean) | `one_div_twelve_le_densityEssSup_sq_mul_evariance`, `one_div_twelve_le_densityMax_sq_mul_variance`, `densityMax_sq_mul_variance_uniformMeasure` |
| Lemma 2, Lemma 3, CF inversion (Theorem 2) | [`CharFunBounds.lean`](Papers/arxiv_2012_10747/CharFunBounds.lean) | `charFun_map_sub_sq_gaussianReal`, `weightedChiSq_lower`, `norm_charFun_centralWeightedChiSq_le`, `centralWeightedChiSq_m4_le_half`, `centralWeightedChiSq_m3_lt`, `theorem2_unit_upper` |
| `n = 1, 2` densities (eq. `(5)`), `n ≥ 3` kernel (eq. `(6)`) | [`DensityFormulas.lean`](Papers/arxiv_2012_10747/DensityFormulas.lean) | `centralOneWeightPDFReal`, `twoWeightCentralPDFReal`, `densityMax_central_two`, `densityEssSup_weightedChiSq_ne_top`, `convLowPDFReal`, `hasLaw_convLow_withDensity` |
| Theorem 1, Theorem 2, witnesses | [`MainTheorems.lean`](Papers/arxiv_2012_10747/MainTheorems.lean) | `theorem1_central_weightedChiSq`, `theorem1_central_weightedChiSq_essSup`, `theorem2_weightedChiSq_lower`, `theorem2_weightedChiSq_twoSided`, `theorem1_witness_five`, `theorem2_witness_three` |
| Proof discrepancies & repairs (L431, L634, L737) | [`Errata.lean`](Papers/arxiv_2012_10747/Errata.lean) | `erratum_line431_counterexample_integral`, `erratum_line431_repaired`, `erratum_line634_counterexample`, `erratum_line634_repaired`, `erratum_line737_counterexample`, `erratum_line737_repaired` |
