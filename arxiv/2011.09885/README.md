# An $L^4$ Maximal Estimate for Quadratic Weyl Sums (`arXiv:2011.09885v4`)

Lean 4 formalization of Alex Barron, *"An $L^4$ maximal estimate for quadratic Weyl sums"*
(`arXiv:2011.09885v4`, *International Mathematics Research Notices*, DOI:
https://doi.org/10.1093/imrn/rnab182).

## Formalization Notes

Source paper: Alex Barron, *"An $L^4$ maximal estimate for quadratic Weyl sums"*, `arXiv:2011.09885v4`
(DOI: `10.1093/imrn/rnab182`, *International Mathematics Research Notices*).

All main results of `arXiv:2011.09885v4`—including Theorem 1.1, Proposition 1.1, Proposition 3.1,
and Corollaries 3.1–3.3—hold as stated under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Three intermediate lemmas require minor technical adjustments to their literal
formulations; each is proved without weakening downstream results and documented below.

### 1. Section 2, Lemma 2.1 (`main.tex` lines 141–142)

- **Compiled statement in `arXiv:2011.09885v4`**: For any $1 / 2 < \alpha < 1$ and $\eta > 0$, if
  $|w_N(x_0, t_0)| \asymp N^\alpha$ then $|w_N(x, t)| \asymp N^\alpha$ on any
  $N^{-2 + \alpha - \eta} \times N^{-3 + \alpha - \eta}$ rectangle $Q$ containing $(x_0, t_0)$.
- **Formalization adjustment (`Papers/arxiv_2011_09885/Defs.lean`)**: As a small-$N$ asymptotic
  shortcut, the literal lower bound $|w_N(x, t)| \ge (c / 2) N^\alpha$ over the unshrunk rectangle
  of dimensions $N^{-2 + \alpha - \eta} \times N^{-3 + \alpha - \eta}$ can fail at $N = 2$:
  taking $\alpha = 1$, $(x_0, t_0) = (0, 0)$, and $0 < \eta \le 1$, the point
  $(1 / 8, 1 / 8)$ lies in $[0, 2^{-1 - \eta}] \times [0, 2^{-2 - \eta}]$ while
  $w_2(1 / 8, 1 / 8) = e^{2\pi i (1/4)} + e^{2\pi i (3/4)} = 0$.
- **Preservation of downstream arguments**: Without weakening the asymptotic lemma or any
  application, `Defs.lean` provides:
  1. `Papers.arxiv_2011_09885.norm_quadWeylSum_locally_const_asymp`: the exact two-sided bound
     `(c / 2) * N^α ≤ ‖w_N(p)‖ ≤ (C + c / 2) * N^α` on $N^{-2 + \alpha - \eta} \times
     N^{-3 + \alpha - \eta}$ rectangles for all $N \ge N_0(\eta, c)$;
  2. `Papers.arxiv_2011_09885.norm_quadWeylSum_locally_const_of_radius`: the explicit-radius
     version valid for all $N \ge 1$ under $|x - x_0| \le (c / (16\pi)) N^{-2 + \alpha}$ and
     $|t - t_0| \le (c / (16\pi)) N^{-3 + \alpha}$; and
  3. `Papers.arxiv_2011_09885.norm_quadWeylSum_locally_const_upper`: the upper bound valid for
     all $N \ge 1$ and $\eta \ge 0$.

### 2. Section 4, Lemma 4.1 (`main.tex` lines 289–291)

- **Compiled statement in `arXiv:2011.09885v4`**: Lines 289–291 define
  $$S_N(x, t) = \sum_{h=1}^{N} \frac{1}{h} \left|\sum_{n=1}^{N} e^{2\pi i h n / N} e^{2\pi i (x n + t n^2)}\right| = \sum_{h=1}^{N} \frac{1}{h} |w_N(x + h / N, t)|$$
  and state in Lemma 4.1 (citing Chen and Shparlinski `[CS3]`, Lemma 2.2) that for all
  $(x, t) \in \mathbb{T}^2$ and any $1 \le N \le M$,
  $$|w_N(x, t)| \lesssim |S_M(x, t)|.$$
- **Discrepancy and compiling counterexamples (`Papers/arxiv_2011_09885/Errata.lean`)**:
  1. *Omission of the $h = 0$ mode*: In the literal sum $S_M$ (`Papers.arxiv_2011_09885.barronCompletionSum`),
     the $h = M$ shift satisfies $w_M(x + 1, t) = w_M(x, t)$, so $|w_M(x, t)|$ carries weight $1 / M$
     rather than $O(1)$. Evaluating at $N = M \ge 1$ and $(x, t) = (0, 0)$ gives $|w_M(0, 0)| = M$,
     whereas $w_M(h / M, 0) = 0$ for every $1 \le h \le M - 1$ and hence $S_M(0, 0) = 1$
     (`Papers.arxiv_2011_09885.barronCompletionSum_zero_zero`). Consequently no uniform constant
     $C \in \mathbb{R}$ satisfies $\|w_N(x, t)\| \le C \, S_M(x, t)$ for all $1 \le N \le M$ and
     $(x, t) \in \mathbb{R}^2$
     (`Papers.arxiv_2011_09885.not_exists_norm_quadWeylSum_le_mul_barronCompletionSum`).
  2. *Asymmetric harmonic weight near $h = M - 1$*: Even after adjoining $|w_M(x, t)|$ separately,
     the discrete Fourier kernel $\frac{1}{M} \sum_{n=1}^N e^{-2\pi i h n / M}$ has magnitude
     $\asymp \min(h, M - h)^{-1}$ rather than $h^{-1}$. At $M = 2 K$ ($K \ge 2$), $N = K$,
     $x = 1 / M$, and $t = 0$, one has $w_M(1 / M, 0) = 0$ and
     $S_M(1 / M, 0) = M / (M - 1) \le 2$ (`Papers.arxiv_2011_09885.barronCompletionSum_inv_zero`),
     whereas $\|w_K(1 / (2K), 0)\| = \csc(\pi / (2K)) \ge K / 2$
     (`Papers.arxiv_2011_09885.norm_quadWeylSum_half_inv_ge`), refuting
     $\|w_N(x, t)\| \le C (\|w_M(x, t)\| + S_M(x, t))$ uniformly over $1 \le N \le M$
     (`Papers.arxiv_2011_09885.not_exists_norm_quadWeylSum_le_mul_add_barronCompletionSum`).
- **Repair (`Papers/arxiv_2011_09885/Defs.lean` & `Papers/arxiv_2011_09885/Dimension.lean`)**:
  Replacing $S_M(x, t)$ by the symmetric cyclic completion sum
  $$S_M^{\mathrm{cyc}}(x, t) = \|w_M(x, t)\| + \frac{1}{2} \sum_{h=1}^{M-1} \frac{1}{\min(h, M - h)} \|w_M(x + h / M, t)\|$$
  (`Papers.arxiv_2011_09885.cyclicCompletionSum`) restores the uniform pointwise bound
  $\|w_N(x, t)\| \le S_M^{\mathrm{cyc}}(x, t)$ for all $1 \le M$, $N \le M$, and
  $(x, t) \in \mathbb{R}^2$ (`Papers.arxiv_2011_09885.norm_quadWeylSum_le_cyclicCompletionSum`),
  while the weight sum still satisfies $\sum_{h=1}^{M-1} \min(h, M - h)^{-1} \le 2(1 + \log M)$
  (`AddCircle.sum_inv_min_le_two_mul_one_add_log`). Thus the dyadic stopping-time argument in
  Section 4.1 and Proposition 1.1 go through without change.

### 3. Section 4.1, Lemma 4.3 (`main.tex` lines 303–304)

- **Compiled statement in `arXiv:2011.09885v4`**: Fix $\varepsilon > 0$ and suppose $f$ satisfies
  the fixed-$N$ estimate $\left\|\sup_{t \in (0, 1)} |e^{i t \Delta} P_N f|\right\|_{L^4(\mathbb{T})}
  \lesssim N^{1 / 2 + \varepsilon} \|P_N f\|_{L^2(\mathbb{T})}$. Lemma 4.3 then states
  $\left\|\sup_{t \in (0, 1)} |e^{i t \Delta} f|\right\|_{L^4(d\mu_\gamma)}
  \lesssim C_{\mu_\gamma}^{1 / 4} \|f\|_{H^s(\mathbb{T})}$ for $s > 1 / 2 - \gamma / 4$.
- **Formalization adjustment (`Papers/arxiv_2011_09885/Dimension.lean`)**: Two standard
  quantifier/dimension hypotheses are made explicit for $0 < \gamma \le 1$:
  1. For a fixed $\varepsilon > 0$ (`Papers.arxiv_2011_09885.fractalMax_sobolev_of_dyadic`), the
     Littlewood–Paley / Frostman summation requires a uniform dyadic $L^4(\mathbb{T})$ bound
     across scales $M \ge 1$ and shifts the Sobolev regularity threshold to
     $s > 1 / 2 - \gamma / 4 + \varepsilon$.
  2. When the estimate holds for every $\varepsilon > 0$ (`AddCircle.SchrodingerMaximalConjectureAt 4`),
     `Papers.arxiv_2011_09885.fractalMax_sobolev_of_conjecture` recovers the sharp threshold
     $s > 1 / 2 - \gamma / 4$.
  In addition, `Papers.arxiv_2011_09885.quadWeylMaxCircle_shift_fractal_L4_le` and
  `Papers.arxiv_2011_09885.quadWeylMaxCircle_shift_fractal_sobolev_le` prove the unconditional
  fractal $L^4(\mu)$ bounds for translated quadratic Weyl sums used in Proposition 1.1.

## Source & Attribution

- **Title**: *An $L^4$ maximal estimate for quadratic Weyl sums*
- **Author(s)**: Alex Barron
- **Copyright**: Copyright © 2021 Alex Barron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09885 (`arXiv:2011.09885v4`); DOI: https://doi.org/10.1093/imrn/rnab182; International Mathematics Research Notices
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, and corollary of `arXiv:2011.09885v4`—together with its cited
number-theoretic and harmonic-analytic prerequisites (general-modulus linear-quadratic Gauss sum
bounds, Bourgain's dispersive Weyl sum estimate, Moyua–Vega's local-in-time $L^4$ maximal theorem,
1D Borel Frostman's lemma, de la Vallée Poussin fractal maximal transfer, and Jarník's regular and
odd-denominator Hausdorff dimension theorems)—is proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom megatheorems.

The open periodic 1D Schrödinger maximal conjecture discussed in Section 1 (display `(1.3)`)
is defined as a `Prop` predicate (`AddCircle.SchrodingerMaximalConjecture` and
`AddCircle.SchrodingerMaximalConjectureAt`) in
`PaperLib/Analysis/HarmonicAnalysis/PeriodicSchrodinger/Basic.lean`; its constant-coefficient
quadratic Weyl sum case (`1 ≤ p ≤ 4`) is proved unconditionally under standard Lean axioms in
`Papers.arxiv_2011_09885.schrodingerMaximalConjectureAt_weyl_const`, while general-data Sobolev
transfer consequences assuming the open conjecture take `AddCircle.SchrodingerMaximalConjectureAt 4`
as an explicit hypothesis (`Papers.arxiv_2011_09885.fractalMax_sobolev_of_conjecture`).

Intermediate technical adjustments in Section 2 (Lemma 2.1), Section 4 (Lemma 4.1), and
Section 4.1 (Lemma 4.3) are documented in `## Formalization Notes`, with machine-checked
counterexamples to the literal Lemma 4.1 completion formula in
`Papers/arxiv_2011_09885/Errata.lean`.

## Module Map

### Paper Modules (`Papers/arxiv_2011_09885/`, `namespace Papers.arxiv_2011_09885`)

- `Papers/arxiv_2011_09885/Defs.lean`: Maximal quadratic Weyl functions (`quadWeylMax`,
  `quadWeylMaxCircle`), axis-parallel rectangles and one-dimensional collections
  (`IsAxisParallelRect`, `IsOneDimRectCollection`, `sum_setIntegral_le_two_mul_integral_sup`),
  the locally constant perturbation lemma (Lemma 2.1: `norm_quadWeylSum_locally_const_of_radius`,
  `norm_quadWeylSum_locally_const_asymp`, `norm_quadWeylSum_locally_const_upper`), superlevel and
  divergence sets (`weylLargeSet`, `weylSuperlevelSet`, `weylMaxDivergenceSet`,
  `weylMaxDivergenceSetReal`), and completion sums (`barronCompletionSum`, `cyclicCompletionSum`).
- `Papers/arxiv_2011_09885/Rectangles.lean`: Dispersive rational-approximation refinement
  (Lemma 2.3: `tApprox_of_norm_quadWeylSum_ge`, `tApprox_log_dyadic_of_norm_quadWeylSum_ge`),
  Farey approximation uniqueness (`unique_farey_approx_of_tRange`), and small-denominator rectangle
  bounds via Moyua–Vega (Section 2.2: `smallq_rectangles_L4_le`).
- `Papers/arxiv_2011_09885/LargeQ.lean`: Congruence-class decomposition
  (`quadWeylSum_congruence_decomp`), periodicity folding (Lemma 2.4: `qPeriod_folding_lemma`),
  and parabolic rescaling (Section 2.3: `largeq_single_q_L4_le`).
- `Papers/arxiv_2011_09885/MaximalEstimate.lean`: Strong scale induction proving Theorem 1.1
  (`weylMaximal_L4`, `weylMaximal_L4_circle`), $L^p([0, 1])$ bounds for `0 < p ≤ 4`
  (`weylMaximal_Lp`), measurable time-selection $L^4$ bounds (`weylSum_measurable_time_L4`), and
  `schrodingerMaximalConjectureAt_weyl_const`.
- `Papers/arxiv_2011_09885/Corollaries.lean`: Proposition 3.1 (`mainWeylProp`,
  `card_oneDim_rect_le_of_large_weyl`), large-value level-set measure bounds (Corollary 3.1:
  `measure_weylLargeSet_le`, `measure_weylSuperlevelSet_le`), scale-`(N, 1)` Strichartz-type
  bounds and sharpness (Corollary 3.2: `weylCor_L4_le`, `weylCor_scale_one_L4_le`,
  `weylCor_sharp_lower`), and arithmetic-progression Weyl sum bounds (Corollary 3.3:
  `arithProg_weylMaximal_L4`, `arithProg_weylMaximal_L4_l2_normalized`).
- `Papers/arxiv_2011_09885/LowerBounds.lean`: Odd-denominator major-arc lower bound
  (Proposition 4.4: `weylLower_of_odd`), Section 1 sharpness lower bounds
  (`not_exists_quadWeylMax_Lp_bound_of_gt_four`,
  `not_exists_quadWeylMax_Lp_bound_of_lt_three_quarters`), Jarník dimension bridges (Theorem 4.1
  `jarnik_dimH_circle`, Theorem 4.2 `oddJarnik_dimH_circle`), and the Hausdorff dimension lower
  bound (`dimH_weylMaxDivergenceSet_ge`).
- `Papers/arxiv_2011_09885/Dimension.lean`: Repaired cyclic completion bounds (Lemma 4.1:
  `norm_quadWeylSum_le_cyclicCompletionSum`, `quadWeylMaxCircle_le_cyclicCompletionMaxCircle`),
  Borel Frostman lemmas (Lemma 4.2: `frostman_lemma_Icc`, `frostman_lemma_circle`), fractal
  maximal transfer (Lemma 4.3: `fractalMax_sobolev_of_dyadic`, `fractalMax_sobolev_of_conjecture`,
  `quadWeylMaxCircle_shift_fractal_L4_le`, `quadWeylMaxCircle_shift_fractal_sobolev_le`), dyadic
  stopping-time upper bound (`dimH_weylMaxDivergenceSet_le`), and Proposition 1.1
  (`dimH_weylMaxDivergenceSet`, `dimH_weylMaxDivergenceSetReal`).
- `Papers/arxiv_2011_09885/Errata.lean`: Counterexamples to the unweighted/asymmetric completion
  formula in Lemma 4.1 (`not_exists_norm_quadWeylSum_le_mul_barronCompletionSum`,
  `not_exists_norm_quadWeylSum_le_mul_add_barronCompletionSum`).

### Shared Prerequisite Modules (`PaperLib/`)

- `PaperLib/NumberTheory/GaussSum/GeneralQuadratic.lean`: General-modulus linear-quadratic Gauss
  sum bound `‖linQuadGaussSum p₁ p₂ q‖ ≤ √(2q)` and quadratic Weyl sum properties/major-arc lower
  bound (`GaussSum.quadWeylSum`, `GaussSum.norm_quadWeylSum_ge_of_odd`).
- `PaperLib/NumberTheory/DiophantineApproximation/Metric/OddJarnik.lean`: Continued-fraction
  convergent denominator parity and Jarník's regular and odd-denominator Hausdorff dimension
  theorems on `ℝ` and `UnitAddCircle`.
- `PaperLib/Analysis/HarmonicAnalysis/PeriodicSchrodinger/{Basic,BourgainDispersive,MoyuaVega,CyclicCompletion,FractalTransfer,SobolevTransfer}.lean`:
  1D periodic linear Schrödinger evolution, `AddCircle.SchrodingerMaximalConjecture`, Bourgain's
  dispersive Weyl sum estimate, Moyua–Vega's local-in-time $L^4$ maximal estimate, cyclic discrete
  Fourier completion, 1D Borel Frostman's lemma on `UnitAddCircle`, and de la Vallée Poussin /
  dyadic Sobolev fractal maximal transfer.
