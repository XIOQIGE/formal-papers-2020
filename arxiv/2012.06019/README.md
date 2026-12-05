# A New Non-Negative Distribution with Both Finite and Infinite Support (`arXiv:2012.06019v1`)

Lean 4 formalization of Matthew Roughan, *"A new non-negative distribution with both finite and
infinite support"*, `arXiv:2012.06019v1`.

## Formalization Notes

The notes below record three minor statement discrepancies identified during the Lean 4 formalization
of Matthew Roughan, *"A new non-negative distribution with both finite and infinite support"*,
`arXiv:2012.06019v1` (<https://arxiv.org/abs/2012.06019>). All other definitions, identities, and
theorems in the compiled TeX source (`paper.tex`) hold as stated.

---

### 1. Endpoint Inclusion on Moment-Finiteness Intervals (Section 3.5, Remark)

* **Source location**: `paper.tex`, Section 3.5, Remark, lines
  433–435 (`arXiv:2012.06019v1`).
* **Source statement**:
  > *"The increasing nature of the sequence means that there are intervals `[1-1/n, 1-1/(n+1))`
  > where all moments up to `n` are finite, and the `(n+1)`th moment is infinite."*
* **Note**: Because Theorem 3.1 uses Chebyshev's inequality `Q_s(1 - p)^m p ≤ E[Y_s^m]`, it
  directly establishes divergence only for the strict inequality `s < 1 - 1/m`. At the critical
  value `s = 1 - 1/n` (`n ≥ 1`), however, the singular asymptotic
  `Li_s(1 - p) ~ Γ(1 - s) p^(s - 1)` as `p → 0⁺` (`s < 1`) implies
  `Li_s(1 - p)^n ~ Γ(1/n)^n p^(-1)`, whose integral over `(0, 1)` diverges logarithmically. Thus at
  the left endpoint `s = 1 - 1/n` (for instance `s = 0` when `n = 1`, which Section 3.4 itself shows
  has infinite expectation) the `n`th moment is infinite, whereas at the right endpoint
  `s = 1 - 1/(n + 1)` all moments of orders `1, …, n` have exponent `k(s - 1) = -k/(n + 1) > -1` and
  are finite while the `(n + 1)`th moment is infinite.
* **Lean counterexample**: `Papers.arxiv_2012_06019.not_integrable_pow_polylogQuantileMeasure_at_threshold`
  in `Papers/arxiv-2012.06019/Moments.lean` proves for every integer `n ≥ 1` that
  `1 - 1 / (n : ℝ) ∈ Set.Ico (1 - 1 / (n : ℝ)) (1 - 1 / ((n + 1 : ℕ) : ℝ))` while
  `¬ Integrable (fun x : ℝ ↦ x ^ n) (polylogQuantileMeasure (1 - 1 / (n : ℝ)))` and
  `∫⁻ x, ENNReal.ofReal (x ^ n) ∂polylogQuantileMeasure (1 - 1 / (n : ℝ)) = ⊤`.
* **Sharp amended statement**: `Papers.arxiv_2012_06019.integrable_pow_polylogQuantileMeasure_iff` proves
  that for every integer `m ≥ 1` and real `s`, the `m`th moment of `polylogQuantileMeasure s` is
  finite if and only if `1 - 1 / (m : ℝ) < s`, and
  `Papers.arxiv_2012_06019.integrable_moments_up_to_iff_mem_Ioc` proves that moments `1, …, n` are finite
  while moment `n + 1` is infinite if and only if
  `s ∈ Set.Ioc (1 - 1 / (n : ℝ)) (1 - 1 / ((n + 1 : ℕ) : ℝ))`.

---

### 2. Bose–Einstein Integral Prefactor and Unit-Argument Convergence (Section 4, Equation (3))

* **Source location**: `paper.tex`, Section 4, Equation (3),
  lines 448–454 (`arXiv:2012.06019v1`).
* **Source statement**:
  > *"For instance, when `Re(s) > 0` we can define it using the integral
  > `Li_s(z) = (1 / z) ∫_0^∞ t^(s-1) / (e^t / z - 1) dt`, except for a pole at `z = 1` for
  > `Re(s) < 2`..."*
* **Note**: The standard Bose–Einstein integral writes either
  `(1 / Γ(s)) ∫_0^∞ t^(s-1) / (e^t / z - 1) dt` or `(z / Γ(s)) ∫_0^∞ t^(s-1) / (e^t - z) dt`. In
  Equation (3), the denominator `e^t / z - 1` is paired with prefactor `1 / z` in place of
  `1 / Γ(s)`; for `0 < s` and `z ∈ (0, 1)`, the printed `1 / z` expression equals `Li_s(z)` if and
  only if `Γ(s) = z` (for example, at `s = 2` and `z = 1/2`, it equals `2 Li_2(1/2) ≠ Li_2(1/2)`).
  In addition, at `z = 1` the integrand `t^(s-1) / (e^t - 1)` behaves like `t^(s-2)` near `t = 0⁺`:
  although the integrand is unbounded near `t = 0⁺` when `s < 2`, that singularity is integrable
  for `1 < s < 2`, so the integral converges to `Γ(s) ζ(s)` for all `s > 1` and diverges if and only
  if `0 < s ≤ 1`.
* **Lean counterexamples**: `Papers.arxiv_2012_06019.boseEinstein_inv_z_prefactor_eq_iff` and
  `Papers.arxiv_2012_06019.boseEinstein_inv_z_prefactor_ne_polylog_two_half` in
  `Papers/arxiv-2012.06019/Relationships.lean` prove that at `s = 2` (`s ≥ 2 > 0`) and
  `z = 1 / 2 ∈ (0, 1)`,
  `Real.polylog 2 (1 / 2) ≠ (1 / (1 / 2 : ℝ)) * ∫ t in Set.Ioi 0, t ^ (2 - 1) / (Real.exp t / (1 / 2) - 1)`.
* **Sharp amended statements**: `Real.polylog_eq_inv_Gamma_mul_setIntegral_Ioi` (in
  `PaperLib/Analysis/SpecialFunctions/RealPolylog.lean`) proves
  `Real.polylog s z = (Real.Gamma s)⁻¹ * ∫ t in Set.Ioi 0, t ^ (s - 1) / (Real.exp t / z - 1)` for
  `0 < s` and `z ∈ (0, 1)`; `Papers.arxiv_2012_06019.polylog_eq_div_Gamma_mul_setIntegral_sub` proves the
  equivalent `(z / Real.Gamma s)` form over `Real.exp t - z`;
  `Real.integrableOn_boseEinsteinZetaKernel_iff` characterizes convergence at `z = 1` by `1 < s`;
  and `Papers.arxiv_2012_06019.polylog_one_eq_inv_Gamma_mul_boseEinsteinZeta` proves the `z = 1` integral
  identity for all `1 < s`.

---

### 3. Typographical Omission in the Closed Form of `Li_{-3}(z)` (Section 4)

* **Source location**: `paper.tex`, Section 4,
  unnumbered `Li_{-3}(z)` display, line 472 (`arXiv:2012.06019v1`).
* **Source statement**:
  > `Li_{-3}(z) = z (1+ +z^2) / (1 - z)^4`.
* **Note**: The linear Eulerian term `4 z` between the two plus signs was omitted
  typographically; differentiating `Li_{-2}(z) = z (1 + z) / (1 - z)^3` via
  `Li_{-3}(z) = z Li_{-2}'(z)` yields `z (1 + 4 z + z^2) / (1 - z)^4`.
* **Lean counterexamples**: `Papers.arxiv_2012_06019.polylog_neg_three_ne_printed_formula` and
  `Papers.arxiv_2012_06019.polylog_neg_three_half_ne_ten` in `Papers/arxiv-2012.06019/Relationships.lean`
  prove `Real.polylog (-3) z ≠ z * (1 + z ^ 2) / (1 - z) ^ 4` for every `z ∈ (0, 1)` (in particular,
  at `z = 1 / 2`, `Real.polylog (-3) (1 / 2) = 26 ≠ 10`).
* **Sharp amended statements**: `Real.polylog_neg_three_eq` (in
  `PaperLib/Analysis/SpecialFunctions/RealPolylog.lean`) proves
  `Real.polylog (-3) z = z * (1 + 4 * z + z ^ 2) / (1 - z) ^ 4` for all `|z| < 1`, and
  `Papers.arxiv_2012_06019.quantile_polylogQuantileMeasure_neg_three` specializes this to the quantile
  function of `polylogQuantileMeasure (-3)` on `(0, 1)`.

## Source & Attribution

* **Title**: *A new non-negative distribution with both finite and infinite support*
* **Author**: Matthew Roughan (ARC Centre of Excellence for Mathematical & Statistical Frontiers,
  School of Mathematical Sciences, University of Adelaide)
* **Copyright**: Copyright © 2020 Matthew Roughan (retained under CC BY 4.0)
* **Source**: https://arxiv.org/abs/2012.06019 — formalized version: `arXiv:2012.06019v1`
  (submitted 2020-12-10)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind, as
  set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2012.06019/` (and
  `Papers/arxiv-2012.06019.lean`) together with `README.md` are an AI-generated
  formalization adapted from `arXiv:2012.06019v1`, translating the paper's mathematical definitions,
  identities, limit statements, and proofs into machine-checked Lean 4 declarations and recording
  three minor statement discrepancies in `## Formalization Notes`. No endorsement by or affiliation with the
  original author is implied.

## Mathematical Scope & Verification

All definitions, lemmas, theorems, closed forms, distributional bridges, and asymptotic relations in
`arXiv:2012.06019v1` are formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero conditional
conjecture hypotheses.

Informal asymptotic expressions in the paper written as `\Li_s(z) → Γ(1 - s)(-ln z)^(s - 1)` near
`z = 1⁻` and `lim_{s → -∞} Li_s(z) = Γ(1 - s)(-ln z)^(s - 1)` denote asymptotic equivalence
(ratio tending to `1`) and are formalized via `Asymptotics.IsEquivalent` (`~[nhdsWithin 1 (Iio 1)]`
and `~[Filter.atBot]`), alongside rescaled cumulative distribution convergence. Three minor
statement discrepancies in Section 3.5 (Remark) and Section 4 (Equations (3) and `Li_{-3}(z)`) are
documented with counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2012.06019v1`) | Mathematical Content | Lean 4 Module(s) |
|:--- |:--- |:--- |
| Section 1 (Equation (1)) & Section 2.2 (Equation (2)) | Real polylogarithm series `Real.polylog`, convergence on `[0, 1]`, Euler derivative and radial integrals, low-weight closed forms, midpoint values, `z → 1⁻` zeta/infinity dichotomy, Bose–Einstein integral, Karamata `z → 1⁻` and Poisson-summation `s → -∞` asymptotics | `PaperLib.Analysis.SpecialFunctions.RealPolylog`, `Papers.arxiv_2012_06019.Distribution` |
| Section 2.1 | Symmetric Tukey-`λ` quantile `tukeyLambdaQuantile` and law `tukeyLambdaMeasure`, reflection symmetry, support transition at `λ = 0`, logistic (`λ = 0`) and uniform (`λ = 1, 2`) specializations, mean threshold `λ > -1`, shape identifiability | `PaperLib.Probability.Distributions.TukeyLambda` |
| Section 3, Sections 3.1–3.3, Figure 1 | `polylogQuantileMeasure s`, almost-sure positivity, location-scale transport, inverse-transform simulation from `U(0, 1)`, support dichotomy `[0, ζ(s)]` (`s > 1`) vs `[0, ∞)` (`s ≤ 1`), continuous strictly increasing CDF and unique 1D root search, quantile-density reciprocity, Lebesgue PDF `polylogQuantilePDFReal` with `f(0) = 1` and `x → 0⁺` limit `1`, `withDensity` and `HasPDF` | `Papers.arxiv_2012_06019.Distribution` |
| Section 3.4, Section 3.5, Figure 2 | Quantile-integral expectation identity (Lemma 3.1), expectation series `∑_{k=1}^∞ 1 / (k^s (k + 1))` for `s > 0` and `∞` for `s ≤ 0`, `p`-series comparison bounds, infinite-support/finite-mean regime `(0, 1]`, zeta shift recurrence `E[Y_s] = ζ(s + 1) - E[Y_{s+1}]`, Chebyshev tail bound, Theorem 3.1 and sharp `m`th-moment threshold `s > 1 - 1/m`, half-open moment windows `(1 - 1/n, 1 - 1/(n+1)]`, variance threshold `s > 1/2`, `s = 1` and `s → +∞` moment/variance benchmarks | `Papers.arxiv_2012_06019.Moments` |
| Section 4 | Bose–Einstein integral representations (`1 / Γ(s)` and `z / Γ(s)` forms, `z = 1` convergence for `s > 1`), integer-weight quantiles `s ∈ {1, 0, -1, -2, -3}`, exact exponential law `expMeasure 1` at `s = 1`, exact beta-prime law `betaPrimeMeasure 1 1` at `s = 0` (CDF, PDF, mode `(α - 1)/(β + 1)`, `x⁻¹` survival tail), `s → +∞` weak and CDF convergence to `uniformMeasure 0 1`, `s → -∞` matched GEV law `polylogMatchedGEVMeasure` with infinite mean for `s ≤ 0`, medians at `s ∈ {1, 2, 0, -3}`, stochastic ordering and shape injectivity | `Papers.arxiv_2012_06019.Relationships` |
| Umbrella | Re-exports all paper modules and the Tukey-`λ` comparison module | `Papers.arxiv_2012_06019` (`Papers/arxiv-2012.06019.lean`) |
