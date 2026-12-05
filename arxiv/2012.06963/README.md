# The Arithmetic Fourier Transform (`arXiv:2012.06963v1`)

Lean 4 formalization of Joel L. Schiff, *"The Arithmetic Fourier Transform"* (`arXiv:2012.06963v1`, compiled source in `main.tex`).

## Source & Attribution

- **Title**: *The Arithmetic Fourier Transform*
- **Author(s)**: Joel L. Schiff
- **Copyright**: Copyright © 2020 Joel L. Schiff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.06963 (`arXiv:2012.06963v1`); arXiv math.CV (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, propositions, lemmas, theorems, and corollaries in Sections 2–9 of `arXiv:2012.06963v1` are formalized inside `namespace Papers.arxiv_2012_06963` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms. Every major hypothesis bundle is accompanied by an explicit non-degenerate domain witness.

- **Unconditional verification**: Littlewood's Riemann Hypothesis equivalence (`riemannHypothesis_iff_mertens_rpow`) is proved unconditionally as an equivalence between `_root_.RiemannHypothesis` and the Mertens bound `M(x) = O(x^{1/2 + ε})`. The prime-number-theorem estimates needed for Wintner's irrational expansions (Theorems 3–4) and Davenport's sawtooth identity (Section 8) are proved unconditionally under standard Lean axioms in `PaperLib.NumberTheory.MoebiusAsymptotics.*`.
- **Statement discrepancies and repairs**: Two literal statement discrepancies in `arXiv:2012.06963v1` (the unsubtracted shifted-spectrum Remark in Section 6 and the minus-sign discontinuity condition in Theorem 8 `(ii)` of Section 8) are documented under `## Formalization Notes` below together with compiling counterexamples and sharp repaired theorems.
- **Non-theorem prose**: Section 1 (historical introduction), Section 10 (references), and qualitative commentary on numerical simulations and VLSI signal-processing hardware (Sections 5, 6, and 9) contain no formalizable mathematical claims.

## Paper Modules (`Papers/arxiv_2012_06963/`)

| Module | Paper Section(s) | Key Formalized Results |
| :--- | :--- | :--- |
| [`MoebiusInversion.lean`](Papers/arxiv_2012_06963/MoebiusInversion.lean) | Section 2 | Möbius function properties and values (`6`, `8`, `30`), primitive roots-of-unity identity, divisor sum, $1/\zeta(s)$ Dirichlet series, Littlewood RH equivalence, Theorem 1, Wintner's $2^{v(n)}$ and $n^\varepsilon$ extensions, $\sum \|c_n\| < \infty$ counterexample (`exists_summable_not_moebius_inversion`), geometric witness |
| [`Sampling.lean`](Papers/arxiv_2012_06963/Sampling.lean) | Sections 3–4 | `samplingAvg`, `samplingAvgC`, Lemma 1 (`lemma1_sum_roots_of_unity`), Riemann-integrable sampling limit, Proposition 1 (`proposition1_samplingAvg_error_sharp`, `proposition1_samplingAvg_error`) |
| [`WintnerAFT.lean`](Papers/arxiv_2012_06963/WintnerAFT.lean) | Sections 3–4 | `fourierCosCoeff`, `fourierSinCoeff`, `aftMode`, Theorem 2 (`theorem2_wintner_aft`), Bruns's cosine AFT, Wintner's sine AFT, `cos(2πx)` witness |
| [`IrrationalAFT.lean`](Papers/arxiv_2012_06963/IrrationalAFT.lean) | Section 4 | Theorems 3–4 (`theorem3_wintner_irrational`, `theorem4_wintner_irrational_fourier`), direct deduction of $\sum \mu(n)/n = 0$ (`tendsto_moebius_div_of_theorem3`) |
| [`AnalyticHardyAFT.lean`](Papers/arxiv_2012_06963/AnalyticHardyAFT.lean) | Sections 5–6 | Theorem 5 (`theorem5_analytic_closed_disk_aft`), Corollary 1 (`corollary1_analytic_open_disk_aft`), Corollary 2 (`corollary2_z_transform_aft`), Bruns unit-circle formula, Theorem 6 (`theorem6_hardy_one_aft`) |
| [`HardyErrorBounds.lean`](Papers/arxiv_2012_06963/HardyErrorBounds.lean) | Section 6 | Complex Proposition 1 (`proposition1_samplingAvgC_error_sharp`), Corollary 3 (`corollary3_hardy_one_aft_error_sharp`, `corollary3_hardy_one_aft_error`, `corollary3_hardy_one_aft_error_angular`) |
| [`RadialHardyAFT.lean`](Papers/arxiv_2012_06963/RadialHardyAFT.lean) | Section 6 (second half) | Hardy–Littlewood radial Lipschitz transfer, uniform $O(k^{-2} n^{-2})$ disk bound, radial proof of Theorem 6 (`theorem6_hardy_one_aft_via_radial`), Section 6 Remark counterexample (`remark_section6_unshifted_counterexample`), sharp shifted-spectrum AFT (`theorem6_shifted_spectrum_aft`), `monomial 1 2` witness |
| [`MuRegularAFT.lean`](Papers/arxiv_2012_06963/MuRegularAFT.lean) | Section 7 | `IsPanharmonic` (eq. (15)), `IsMuRegular`, reduction to holomorphicity at $\mu = 0$, Theorem 7 Duffin Fourier–Bessel expansion (`theorem7_duffin_series`), $c_{-n} = \overline{c_{n-1}}$, $I_0$ mean-value property (`muRegular_mean_value`), recursive AFT eq. (16) (`theorem7_aft_recursive`), witness on $B(0, 2)$ |
| [`StepAndSignalAFT.lean`](Papers/arxiv_2012_06963/StepAndSignalAFT.lean) | Sections 8–9 | Davenport's uniform sawtooth formula (`davenport_sawtooth_uniform`), converse PNT link (`tendsto_moebius_div_of_davenport`), literal Theorem 8 `(ii)` refutation (`even_step_literal_mid_diff_eq_zero`, `normBasicEvenStep_pi_div_three_not_literal_mid_diff`), eq. (20) and repaired Theorem 8 (`theorem8_even_step_aft`), Section 9 Tufts–Sadasiv delay-line filter AFT (`section9_tufts_sadasiv_aft_hasSum`, `section9_tufts_sadasiv_aft_finset`), `N = 2` witness |

Root umbrella: [`Papers/arxiv_2012_06963.lean`](Papers/arxiv_2012_06963/).

## Library Foundations (`PaperLib/`)

Reusable paper-independent background formalized under standard Lean axioms on canonical `Mathlib` and `TauCeti` types:

- [`PaperLib/Analysis/Complex/DiskSpace/RadialLipschitz.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/DiskSpace/RadialLipschitz.lean): Hardy–Littlewood radial Lipschitz transfer on `Complex.DiskHardySpace` and Taylor coefficient $O(n^{-2})$ bounds.
- [`PaperLib/NumberTheory/Equidistribution/RiemannIntegrable.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Equidistribution/RiemannIntegrable.lean): Weyl equidistribution mod $1$ for Riemann-integrable functions and irrational rotations.
- [`PaperLib/NumberTheory/MoebiusAsymptotics/`](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/NumberTheory/MoebiusAsymptotics/): `Basic.lean` (Mertens function bounds and $\sum \mu(n)/n = 0$), `LittlewoodRH.lean` (Littlewood's Riemann Hypothesis equivalence), `ExpSum.lean`, `SiegelWalfisz.lean`, `UniformExpSum.lean`, `SawtoothApproximation.lean`, and `DavenportSeries.lean` (Davenport's uniformly convergent sawtooth expansion).

## Formalization Notes

During formalization of `arXiv:2012.06963v1` (`main.tex`), two literal statement discrepancies under the paper's standing assumptions were identified, witnessed with compiling counterexamples under standard Lean axioms, and proved in sharp repaired form:

### 1. Section 6 Remark: Unsubtracted Shifted-Spectrum Extension

- **Compiled location**: `main.tex:626` (`arXiv:2012.06963v1`), Section 6, Remark.
- **Printed claim**: For $f' \in \mathrm{Lip}_1$ on $|z| = 1$ with Fourier coefficients satisfying $c_n = 0$ for $n < -k$ ($k > 0$), considering $g(z) = z^k f(z)$ yields similar AFT formulae for $c_n$, $n \ge -k$.
- **Observation**: Theorem 6 requires the zero-mean normalization $c_0(g) = 0$. For $g(z) = z^k f(z)$, the zeroth Fourier coefficient is $c_0(g) = c_{-k}(f)$, which need not vanish even when $c_n(f) = 0$ for all $n < -k$ and $c_0(f) = 0$. Whenever $c_{-k}(f) \neq 0$, the unsubtracted AFT series for $g$ acquires a non-decaying term $\mu(j) c_{-k}$ at each index $j \ge 1$ and diverges; moreover, $n = -k$ corresponds to $c_0(g)$ outside the $1$-based AFT index range.
- **Counterexample**: `Papers.arxiv_2012_06963.remark_section6_unshifted_counterexample` in [`RadialHardyAFT.lean`](Papers/arxiv_2012_06963/RadialHardyAFT.lean) constructs $F(t) = e^{-2\pi i t}$ and $k = 1$, which satisfies $1$-periodicity, $C^1$ Lipschitz derivative, $c_m(F) = 0$ for $m < -1$, and $c_0(F) = 0$, yet $c_{-1}(F) = 1 \neq 0$, so $g_{\mathrm{unsub}}(t) = e^{2\pi i t} F(t) = 1$ has mean $1$ and unsubtracted AFT $j$-th term $\mu(j)$ at $n = 0$ ($n + k = 1$), whose series is not summable and has divergent partial sums.
- **Sharp repair**: `Papers.arxiv_2012_06963.shifted_spectrum_hardy_one_lift` and `Papers.arxiv_2012_06963.theorem6_shifted_spectrum_aft` in [`RadialHardyAFT.lean`](Papers/arxiv_2012_06963/RadialHardyAFT.lean) recover $c_{-k}(f) = \int_0^1 e^{2\pi i k t} F(t)\,dt$ directly and apply Theorem 6 to the mean-zero shifted function $e^{2\pi i k t} F(t) - c_{-k}(f)$ for all $n > -k$.

### 2. Section 8, Theorem 8 `(ii)`: Sign Typo in Discontinuity Midpoint Condition

- **Compiled location**: `main.tex:768`–`771` (`arXiv:2012.06963v1`), Section 8, Theorem 8 `(ii)`.
- **Printed claim**: At a discontinuity $\theta$, $f(\theta) = \frac{1}{2}(f(\theta+) - f(\theta-))$.
- **Observation**: Combined with evenness, $2\pi$-periodicity, and zero mean `(i)`, the printed minus-sign equation forces $f(\theta) = 0$ for every $\theta \in \mathbb{R}$, so the literal class contains only the zero function. Furthermore, the paper's own normalized basic step functions $f_b$ (`main.tex:785`–`795`) satisfy the midpoint average $f_b(\pm b) = \frac{1}{2} - \frac{b}{\pi} = \frac{1}{2}(f_b(b-) + f_b(b+))$ rather than the printed difference.
- **Counterexample**: `Papers.arxiv_2012_06963.even_step_literal_mid_diff_eq_zero` and `Papers.arxiv_2012_06963.normBasicEvenStep_pi_div_three_not_literal_mid_diff` in [`StepAndSignalAFT.lean`](Papers/arxiv_2012_06963/StepAndSignalAFT.lean) prove that any zero-mean even $2\pi$-periodic step function satisfying the literal minus-sign condition vanishes identically, and exhibit $f_{\pi/3} = \mathrm{normBasicEvenStep}(\pi/3)$, which satisfies evenness, $2\pi$-periodicity, zero mean, and $\pi^{-1} \int_{-\pi}^{\pi} f_{\pi/3}(\theta)\cos\theta\,d\theta = \sqrt{3}/\pi \neq 0$, yet violates the literal minus-sign formula at $\theta = \pi/3$ ($f_{\pi/3}(\pi/3) = 1/6 \neq -1/2$).
- **Sharp repair**: `Papers.arxiv_2012_06963.IsEvenPeriodicMidpointStep` and `Papers.arxiv_2012_06963.theorem8_even_step_aft` (witnessed on $f_{\pi/3}$ by `Papers.arxiv_2012_06963.normBasicEvenStep_pi_div_three_witness`) in [`StepAndSignalAFT.lean`](Papers/arxiv_2012_06963/StepAndSignalAFT.lean) state and prove Theorem 8 under the intended midpoint condition $f(\theta) = \frac{1}{2}(f(\theta-) + f(\theta+))$.
