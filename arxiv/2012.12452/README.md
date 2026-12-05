# Formalization of `arXiv:2012.12452v2`: Yang–Mills Monopoles in Extremal Reissner–Nordström Black Hole Metric

## Source & Attribution

- **Title**: *Yang–Mills monopoles in extremal Reissner–Nordström black hole metric*
- **Author(s)**: Xiangqin Zhang, Yisong Yang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2012.12452 (`arXiv:2012.12452v2`); DOI: https://doi.org/10.1063/5.0046290; Journal of Mathematical Physics
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all mathematical definitions, equations, analytical constructions, closed-form
solutions, energy identities, variational existence and uniqueness theorems, trial-family maximality,
oscillatory polar constructions, and validated numerical bounds in
`black-hole-ym.tex` (`arXiv:2012.12452v2`) in `namespace Papers.arxiv_2012_12452`.

- **Repaired source discrepancies and explicit guards**: Three minor local statement discrepancies
  identified in `black-hole-ym.tex` (in Section 2 Eq. `(2.4)`, Section 5 Eqs. `(5.18)`/`(5.20)`,
  and Section 6 line 681) and an explicit `|W(x)| ≤ 1` hypothesis guard for Section 4 Eq. `(4.5)`
  are documented and proved in repaired form; see [Formalization Notes](#formalization-notes).
- **Minor typographic and numerical rounding notes**:
  - In Section 3 (`black-hole-ym.tex:296`), the sentence introducing the singular interior solution
    prints `w_3 in (3.6)` instead of `(3.8)` (`intW3` is defined faithfully in `StaticDefs.lean`).
  - In Section 3 (`black-hole-ym.tex:366`, Eq. `(3.22)`), the printed 10-digit values `E(w₁)/(2π) ≈ 3.273953196`
    and `E(w₂)/(2π) ≈ 0.3220989496` differ in their last decimal digits from the exact values
    `3.2739531933...` and `0.32209894927...`. `NumericalBounds.lean` proves both tight rational
    enclosures (`intTruncEnergy_neg_one_intW1_near`, `intTruncEnergy_neg_one_intW2_near`) and
    agreement within `10⁻⁵` of the printed displays (`intTruncEnergy_neg_one_intW1_near_paper`,
    `intTruncEnergy_neg_one_intW2_near_paper`), along with exact closed forms for `E(W₂)`
    (`extStaticEnergy_extW2`), `E(W_h)`, and `E_{<-1}(w₂)` (`intTruncEnergy_neg_one_intW2_eq`).

---

## Module Architecture

Root umbrella export: [`Papers/arxiv-2012.12452.lean`](Papers/arxiv_2012_12452/).

| Module | Paper Coverage | Main Declarations & Highlights |
| :--- | :--- | :--- |
| [`Spacetime.lean`](Papers/arxiv_2012_12452/Spacetime.lean) | Sec. 2 `(2.1)–(2.4)` | RN & extremal RN metrics, Lorentz frame, Christoffel/Riemann jets, `rnKretschmann_eq`, `ernKretschmann_eq`, `rnKretschmann_ne_xxK_witness`, `tendsto_ernKretschmann_atTop` |
| [`ConformalCharts.lean`](Papers/arxiv_2012_12452/ConformalCharts.lean) | Sec. 2 `(2.5)–(2.7)`, `(2.18)–(2.20)` | Exterior/interior conformal charts `extToRN`/`intToRN`, weights `extC`/`intS`, Jacobians, metric pullbacks, `integrable_inv_extC_sq` |
| [`StaticDefs.lean`](Papers/arxiv_2012_12452/StaticDefs.lean) | Sec. 2–5 `(2.17)`, `(2.23)`, `(3.1)–(3.22)`, `(4.1)–(4.7)`, `(5.1)`, `(5.22)`, `(5.25)` | `IsExtStaticSol`, `IsHalfLineStaticSol`, `IsIntStaticSol`, exact profiles `extW1`/`extW2`/`extW3` and `intW1`/`intW2`/`intW3`, trial family `trialWh`, energies, infima `etaInf`, `eta0Inf`, `halfLineInf`, `sigma0Inf` |
| [`GaugeCurvature.lean`](Papers/arxiv_2012_12452/GaugeCurvature.lean) | Sec. 2 `(2.8)–(2.10)` | Pauli / `su2Gen` generators (`SU(2)`), monopole gauge field `ymGaugeConn`, non-Abelian curvature `ymCurvatureMat` & `ymCurvatureComp_ymGaugeConn` |
| [`ActionAndWaveDefs.lean`](Papers/arxiv_2012_12452/ActionAndWaveDefs.lean) | Sec. 2 `(2.11)–(2.20)` | 4D Yang–Mills action density `ymActionDensity4D`, `(θ, φ)` reduction to `extReducedLag` & `intReducedLag`, `IsExtWaveSol`, `IsIntWaveSol`, rectangular first variation |
| [`WaveEquations.lean`](Papers/arxiv_2012_12452/WaveEquations.lean) | Sec. 2 `(2.14)`, `(2.20)–(2.21)` | Variational equivalence `isExtWaveSol_iff_firstVariation_eq_zero`, `isIntWaveSol_iff_firstVariation_eq_zero`, static reductions |
| [`StressEnergy.lean`](Papers/arxiv_2012_12452/StressEnergy.lean) | Sec. 3 `(3.8)–(3.10)`, `(3.13)–(3.14)` | Stress–energy tensor `ymStressEnergy`, Hamiltonian densities `extHamiltonianDensity`/`intHamiltonianDensity`, `(θ, φ)` static integrals |
| [`ExactSolutionHelpers.lean`](Papers/arxiv_2012_12452/ExactSolutionHelpers.lean) | Sec. 3 helpers | `ratCosh` ODE formulas, logarithmic zero solver, improper integrability, inverse-square energy blow-up criterion |
| [`ExactExteriorSolutions.lean`](Papers/arxiv_2012_12452/ExactExteriorSolutions.lean) | Sec. 3 `(3.1)–(3.2)`, `(3.11)–(3.12)`; Sec. 4 `(4.10)`, `(4.13)` | Verification of `extW1`, `extW2`, `trialWh`, singular `extW3` (`extStaticEnergyENN_extW3 = ⊤`), `extStaticEnergy_extW1 = 8π / 5`, exact `extStaticEnergy_extW2` |
| [`ExactInteriorSolutions.lean`](Papers/arxiv_2012_12452/ExactInteriorSolutions.lean) | Sec. 3 `(3.4)–(3.7)`, `(3.13)–(3.16)` | Verification of `intW1`, `intW2`, singular `intW3`, full-interior divergence, regularized finite-energy threshold `intTruncEnergyENN_intW3_lt_top_iff`, `E_{<-1}(w₂) < E_{<-1}(w₁)` |
| [`EnergyAndVirial.lean`](Papers/arxiv_2012_12452/EnergyAndVirial.lean) | Sec. 4 `(4.1)–(4.10)`, Fig. 1 | `etaInf_eq_zero`, `not_exists_admEta_minimizer`, intermediate-state energy peaks at `x = 0`, global `|W| ≤ 1` bounds, virial identity `extStaticEnergy_virial_identity`, `integral_elastic_lt_potential` |
| [`VariationalExistence.lean`](Papers/arxiv_2012_12452/VariationalExistence.lean) | Sec. 5 `(5.1)–(5.9)` | Symmetry reduction `η₀ = 2π I₀`, `[0, 1]` clamping, `[0, a]` `L²` weak compactness, diagonal extraction, du Bois–Reymond `C²` bootstrap `exists_weak_limit_halfLineSol` |
| [`TrialMaximality.lean`](Papers/arxiv_2012_12452/TrialMaximality.lean) | Sec. 5 `(5.22)–(5.25)`, Fig. 2 | `sigma0Inf_le_eight_pi_div_five`, polynomial energy coefficients of `trialWh`, strict concavity & unique strict maximality `strictMaxOn_extStaticEnergy_trialWh` at `W₂` |
| [`Oscillatory.lean`](Papers/arxiv_2012_12452/Oscillatory.lean) | Sec. 6 `(6.1)–(6.11)` | Exterior and interior polar ODE systems, parity, existence of prescribed-zero oscillatory solutions, line 681 counterexamples `extPolar_at_half_pi_ne_zero` & `exists_extPolar_at_half_pi_counterexample` |
| [`NumericalBounds.lean`](Papers/arxiv_2012_12452/NumericalBounds.lean) | Sec. 3 `(3.9)`, `(3.14)`, `(3.19)–(3.22)`; Sec. 4 `(4.10)` | Validated rational bounds for `extSingPos`, `intSingX0`, `intThresholdRadiusCoeff`, `intTruncEnergy (-1) intW1/intW2`, and exact `W₂` elastic/potential energy integrals |
| [`HalfLineAsymptotics.lean`](Papers/arxiv_2012_12452/HalfLineAsymptotics.lean) | Sec. 5 `(5.7)`, `(5.11)–(5.13)`, `(5.19)` | Gronwall `|W| < 1` bounds, `deriv_pos`, tail integral formula `(5.11)`, `tendsto_atTop_one`, `exists_halfLine_minimizer`, `C^∞` odd extension, fifth-order expansion `(5.19)`, `line516_tail_limit_witness` |
| [`PositiveUniqueness.lean`](Papers/arxiv_2012_12452/PositiveUniqueness.lean) | Sec. 5 `(5.15)–(5.21)` | Difference ODE `(5.16)`, Picone identity `(5.17)`, counterexamples `literal_5_17_counterexample` & `literal_5_19_counterexample`, repaired `(5.18)`/`(5.20)`/`(5.21)`, `IsHalfLineStaticSol.eqOn_extW1_of_pos` |
| [`UniquenessAndMaximality.lean`](Papers/arxiv_2012_12452/UniquenessAndMaximality.lean) | Sec. 4 `(4.7)–(4.8)`; Sec. 5 `(5.10)`, `(5.15)` | Exact infima `halfLineInf_eq_four_fifths` & `eta0Inf_eq_eight_pi_div_five`, global minimizer uniqueness `eq_extW1_of_isAdmEta0_minimizer`, `existsUnique_isAdmEta0_minimizer`, `eta0Inf_lt_extStaticEnergy_extW2` |

---

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2012_12452'
lake exe axioms --module 'Papers.arxiv_2012_12452'
```

## Formalization Notes

This section records minor statement discrepancies and explicit hypothesis guards identified while
formalizing Xiangqin Zhang and Yisong Yang, *Yang–Mills monopoles in extremal Reissner–Nordström
black hole metric* (`arXiv:2012.12452v2`, DOI `10.1063/5.0046290`), from `black-hole-ym.tex`. Every
item below is local and repairable under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and all repaired statements and downstream results are formalized in full in
`Papers.arxiv_2012_12452`.

---

### 1. Gravitational Metric Reference in Kretschmann Invariant `(2.4)` (Section 2, lines 172–175)

- **Source passage (`black-hole-ym.tex:172-175`, `arXiv:2012.12452v2`)**:
  Equation `(2.4)` displays
  $$K = R_{\alpha\beta\mu\nu} R^{\alpha\beta\mu\nu} = \frac{8M^2}{r^8}(7M^2 - 12Mr + 6r^2)$$
  and describes it as *"composed from the Riemann tensor induced by the gravitational metric form
  (2.1)"* (the general Reissner–Nordström metric `rnMetric M Q`).
- **Discrepancy and counterexample**:
  For general `(M, Q)`, the Kretschmann scalar of `(2.1)` is
  $$\frac{8}{r^8}(6M^2 r^2 - 12 M Q^2 r + 7 Q^4),$$
  which reduces to `(2.4)` only at the extremal specialization `(2.2)`–`(2.3)` (`Q = M`,
  `ernMetric M`). Evaluating at `M = 1`, `Q = 0` (Schwarzschild) and `(t, r, θ, φ) = (0, 3, π/2, 0)`
  gives `48 / 3^6` rather than the `(2.4)` value `8 · (7 - 36 + 54) / 3^8`, disproved in
  `Papers.arxiv_2012_12452.rnKretschmann_ne_xxK_witness` (`Spacetime.lean`).
- **Sharp repair and downstream results**:
  `Papers.arxiv_2012_12452.rnKretschmann_eq` proves the exact general `(M, Q)` Kretschmann scalar
  under `(2.1)`, `Papers.arxiv_2012_12452.ernKretschmann_eq` proves `(2.4)` under the extremal
  metric `(2.3)`, and `Papers.arxiv_2012_12452.tendsto_ernKretschmann_atTop` proves the `r → 0⁺`
  curvature singularity.

---

### 2. Unit-Bound Hypothesis Guard for Potential-Density Maximization `(4.5)` (Section 4, lines 403–407)

- **Source passage (`black-hole-ym.tex:403-407`, `arXiv:2012.12452v2`)**:
  For the intermediate-state condition `W(0) = 0`, the text remarks that the potential part
  `(1 - W(x)²)² / (4 C(x)²)` of the energy density `(4.5)` is maximized at `x = 0`.
- **Formalization guard**:
  For an arbitrary function `W` satisfying only `W(0) = 0`, `(1 - W(x)²)² / (4 C(x)²)` can exceed
  `1 / 4` when `|W(x)| > 1` (for example, `W(x) = 3x` at `x = 1`). Accordingly,
  `EnergyAndVirial.lean::potentialDensity_le_at_zero` explicitly includes the hypothesis
  `W x ∈ Icc (-1) 1` (`|W(x)| ≤ 1`). This bound is satisfied automatically by all global exterior
  static monopole solutions via `IsExtStaticSol.abs_le_one`, and is proved unconditionally for
  `W₁` and `W₂` (`potentialDensity_extW1_le_at_zero`, `extEnergyDensity_extW1_lt_at_zero`,
  `extEnergyDensity_extW2_lt_at_zero`).

---

### 3. Omitted `W₁²` Factor in Picone Wronskian Denominators `(5.18)` and `(5.20)` (Section 5, lines 570–574 and 580–583)

- **Source passage (`black-hole-ym.tex:570-574,580-583`, `arXiv:2012.12452v2`)**:
  After deriving the Picone identity `(5.17)` containing `W₁² (h')² / C²` and substituting
  `h = w / W₁` (where `w = W₁ - W₂`), displays `(5.18)` (lines 570–574) and `(5.20)` (lines
  580–583) print `(w' W₁ - w W₁')² / C²`, omitting `W₁²` in the denominator.
- **Discrepancy and counterexamples**:
  Since `h' = (w' W₁ - w W₁') / W₁²`, the term `W₁² (h')² / C²` equals
  `(w' W₁ - w W₁')² / (C² W₁²)`. Taking the positive half-line static solution `W₁(x) = tanh(x / 2)`
  and the smooth profile `W₂(x) = tanh²(x / 2)` (satisfying `W₂(0) = 0` and `W₂(∞) = 1`),
  `Papers.arxiv_2012_12452.literal_5_17_counterexample` refutes the literal pointwise identity
  `(5.18)` at `x = 1`, and `Papers.arxiv_2012_12452.literal_5_19_counterexample` refutes the
  literal integral identity `(5.20)` on `(0, ∞)` (`PositiveUniqueness.lean`).
- **Sharp repair and downstream results**:
  `Papers.arxiv_2012_12452.picone_quotient_identity_repaired_5_17` and
  `Papers.arxiv_2012_12452.repaired_picone_integral_5_19` restore the `W₁²` factor in the
  Wronskian denominator and recover `(5.21)` (`diff_energy_integral_eq_zero_5_20`) as well as
  unconditional positive-solution uniqueness `IsHalfLineStaticSol.eqOn_of_pos` and
  `IsHalfLineStaticSol.eqOn_extW1_of_pos`, yielding global minimizer uniqueness
  `eqOn_extW1_of_isAdmHalfLine_minimizer` and `eq_extW1_of_isAdmEta0_minimizer`.

---

### 4. Zero Set of Odd/Polar Oscillatory Solutions (Section 6, line 681)

- **Source passage (`black-hole-ym.tex:681`, `arXiv:2012.12452v2`)**:
  For the polar-coordinate representation `W = ρ cos ω`, `W' = ρ sin ω` with initial condition
  `ρ(0) = a > 0`, `ω(0) = b`, and `n` crossings `x₁ < ... < xₙ` in `(0, 4nπ]` where `ω(xᵢ)` is an
  odd multiple of `π / 2`, line 681 states: *"and if $b$ is an odd multiple of $\frac{\pi}{2}$, then
  $b, x_1, \dots, x_n$ are the zeros of $W$."*
- **Discrepancy and counterexamples**:
  When `b = ω(0)` is an odd multiple of `π / 2`, the additional zero of `W` occurs at `x = 0`
  (`W(0) = a cos b = 0`), not at `x = b`. In particular, for `b = π / 2` and `0 < ρ ≤ 1 / 2` on
  `[0, π / 2]`, the angular slope bound `-3 / 2 ≤ ω' ≤ -1 / 4` implies `ω(π / 2) ∈ (-π / 2, π / 2)`,
  so `W(π / 2) > 0`. This is proved conditionally on the polar bounds in
  `Papers.arxiv_2012_12452.extPolar_at_half_pi_ne_zero` and unconditionally realized in
  `Papers.arxiv_2012_12452.exists_extPolar_at_half_pi_counterexample` (`Oscillatory.lean`).
- **Sharp repair and downstream results**:
  `Papers.arxiv_2012_12452.extPolar_zeros_of_small_rho` and
  `Papers.arxiv_2012_12452.exists_extOscillatorySol_with_prescribed_zeros` prove that when
  `IsOddHalfPiMultiple (ω 0)`, the zero set of `W` on `[0, xₙ₋₁]` (with `0`-indexed `Fin n`) is
  precisely `{0, x₀, ..., xₙ₋₁}` of cardinality `n + 1` (and `{x₀, ..., xₙ₋₁}` of cardinality `n`
  otherwise).
