# `arxiv-2007.03082` — Flows in near algebras with applications to harnesses

Complete, `sorry`-free Lean 4 formalization of Włodzimierz Bryc, Jacek Wesołowski, and Agnieszka
Zięba, *Flows in near algebras with applications to harnesses* (`arXiv:2007.03082v3`), building on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record discrepancies verified during Lean 4 formalization of the staged source
`main.tex` (`arXiv:2007.03082v3`, lines 1–1886 up to `\end{document}`). All mathematical statements
are faithful to the intended arguments; where a statement required a repaired domain, missing
side condition, or corrected formula, the exact discrepancy and its Lean counterpart are recorded
below.

### 1. Substantive Statement Discrepancies

#### 1.1 Proposition 3.10 (`main.tex:819-834`): Singular `H_0 = H + Id` at `β = 0`

- **Source text (`main.tex:827-832`)**: States that two-way flows in the double near algebra of
  linear operators are characterized by invertibility of `b_{rs} = (1-r)(1-s)H + rs G + Id` for
  all `0 ≤ r < s`, with `x_{sru} = ((u-s)/(u-r) B_{ru}⁻¹ B_{su}, ...)` where
  `B_{αβ} = (1-α)(1-β)H + αβ H_β G H_β⁻¹ + Id` and `H_β = (1-β)H + Id`. In fact, `B_{u,0}` and
  `B_{r,0}` evaluate `H_0⁻¹ = (H + Id)⁻¹` even though `b_{rs}` can be invertible for all
  `0 ≤ r < s` while `H + Id` is singular (for instance `H = -1, G = 1`, where `b_{rs} = r + s > 0`
  yet `H_0 = 0`; proved in `endPair_H_zero_not_isUnit_of_neg_one`).
- **Lean formalization**: Preserves the full equivalence in `isTwoWayFlow_pair_iff_exists_b` and
  `isTwoWayFlow_endPair_iff_exists_b` ([`EndPairFlows.lean`](Papers/arxiv_2007_03082/EndPairFlows.lean)) by defining `B_{αβ}`
  piecewise via `endPairB`: at `β = 0`, `B_{α,0} = (1 - α) • H + 1` (`endPairB_zero`), avoiding
  the undefined `H_0⁻¹` factor while agreeing everywhere else with the paper's formula.

#### 1.2 Proposition 3.11 (`main.tex:900-912`): Omitted non-degeneracy of `V`

- **Source text (`main.tex:900-911`)**: Characterizes when `h = β • e_⋊ + γ • e_⋉` in any double
  near algebra `V` is a flow generator (equivalently yields a two-way flow via Eq. (3.25)) by
  `γ ∈ [-1, 0]` and `β + γ ≥ 0`. In a trivial one-element double near algebra (`V = {0}`,
  `e_⋉ = e_⋊ = 0`), however, every scalar pair `(β, γ)` trivially satisfies `IsFlowGenerator h`
  (including `β = γ = -5`), so the necessity direction requires `V` to be non-trivial (`e_⋉ ≠ e_⋊`
  over `ℝ`).
- **Lean formalization**: Adds the non-degeneracy typeclass hypothesis `[Nontrivial V]` to
  `isFlowGenerator_smul_rone_add_smul_lone_iff`, `isTwoWayFlow_mem_span_exists`,
  `isTwoWayFlow_iff_of_mem_span`, and `isTwoWayFlow_and_mem_span_iff` in
  [`ScalarSpanFlows.lean`](Papers/arxiv_2007_03082/ScalarSpanFlows.lean).

#### 1.3 Theorem 4.2 part (1): `0 ≤ r < s < u` fails at `r = 0` (`main.tex:1242-1266`)

- **Source text (`main.tex:1233-1266`)**: Eq. (4.12) and linear independence of `X_r, X_s` are
  assumed only on `0 < r < s < u`, while Theorem 4.2 part (1) (`main.tex:1248`) claims the
  conditional-expectation representation Eq. (4.1) with Eq. (4.13) for all `0 ≤ r < s < u`.
- **Counterexample**: Under hypotheses restricted to `0 < r < s < u`, `X_0` is only constrained by
  `E[X_0] = 0` and can carry an independent Rademacher component unrelated to `(X_t)_{t > 0}`.
  Specifically, let `ξ₀, ξ₁, ξ₂` be independent Rademacher (`±1`) random variables on
  `(Bool × Bool × Bool, 8⁻¹ • Measure.count)`, set `X_0 = ξ₀`, and set `X_t = ξ₁ + t · ξ₂` for
  `t > 0`. Then `(X_t)_{t ≥ 0}` satisfies every hypothesis of Theorem 4.2 part (1) on
  `0 < r < s < u` with `A = B = 0` (since `(X_s - X_r)/(s - r) = ξ₂ = (X_u - X_s)/(u - s)` for
  `0 < r < s < u`), yet `X_1 = 2 X_2 - X_3` is `F_{0,2}`-measurable, so
  `E[X_1 | F_{0,2}] = X_1` is independent of `X_0`. By contrast, Eq. (4.13) at `(r, s, u) = (0, 1, 2)`
  assigns `X_0` the strictly positive coefficient `(2 - 1) b(1, 2) / ((2 - 0) b(0, 2)) > 0` for all
  `α ≥ 0, ρ ∈ [0, 1]` (reducing to `(X_0 + X_2)/2` when `α = ρ = 0`), contradicting
  `E[X_1 | F_{0,2}] = X_1` upon comparing `(true, true, true)` and `(false, true, true)`.
- **Lean formalization**: Refuted constructively by `errata_tw_g_harnesik_r_eq_zero_false` in
  [`BrownianWitnesses.lean`](Papers/arxiv_2007_03082/BrownianWitnesses.lean); Theorems `linear_regression_dichotomy` and
  `linear_regression_generalized_bounded` in [`LinearRegressions.lean`](Papers/arxiv_2007_03082/LinearRegressions.lean) are
  stated on their sharp valid domain `0 < r < s < u`.

### 2. Display & Typographical Discrepancies

#### 2.1 Inverse factor missing and tuple order swapped in Eq. (4.38) (`main.tex:1640-1656`)

- **Source text (`main.tex:1640-1656`)**: In Case A of Theorem 4.4, display Eq. (4.38) reads
  `(σ_p, τ_p*, γ_p*, η_p, θ_p*, χ_p*) = (1 + p σ)(σ, τ, η, θ, γ, 1)`, whereas `main.tex:1651-1653`
  gives `(σ_p, τ_p*, γ_p*, η_p, θ_p*) = χ_p*(σ, τ, γ, η, θ)` and `χ_p*(1 + p σ) = 1`. Similarly,
  Case B prose (`main.tex:1690`) writes `χ = σ = 1` where Case B has `χ = 0, σ = 1`.
- **Resolution**: Corrected to `(1 + p σ)⁻¹ (σ, τ, γ, η, θ, 1)` (i.e., `χ_p*(1 + p σ) = 1` and
  component order `(σ, τ, γ, η, θ, 1)` matching Eq. (4.37)), and `χ = 0, σ = 1` in Case B.
  Formalized accurately in [`QuadraticHarnesses.lean`](Papers/arxiv_2007_03082/QuadraticHarnesses.lean).

#### 2.2 Indicator condition `χ_p = 1_{ρ=0}` in Proof of Lemma 4.7 (`main.tex:1561-1567`)

- **Source text (`main.tex:1561-1567`)**: Defines `ρ = χ_p / (χ_p + τ_p)` and then writes
  "Here `χ_p = 1_{ρ=0}` takes only two values `0, 1`".
- **Resolution**: Typo for `χ_p = 1_{ρ > 0}` (when `ρ = 0`, `χ_p = 0` and `τ_p = 1`). Formalized
  accurately in [`QuadraticHarnessShift.lean`](Papers/arxiv_2007_03082/QuadraticHarnessShift.lean).

#### 2.3 Sign typo in variance expansion in Proof of Lemma 4.7 (`main.tex:1602`)

- **Source text (`main.tex:1602`)**: Writes
  `Var(X_s | F_{r,u}) = E(X_s^2 | F_{r,u}) + [E(X_s | F_{r,u})]^2`, while Eq. (4.27) and
  Eq. (4.26a) use the subtraction `E(X_s^2 | F_{r,u}) - [E(X_s | F_{r,u})]^2`.
- **Resolution**: Formalized using the standard conditional-variance subtraction identity in
  [`QuadraticHarnessShift.lean`](Papers/arxiv_2007_03082/QuadraticHarnessShift.lean) and
  [`QuadraticHarnesses.lean`](Papers/arxiv_2007_03082/QuadraticHarnesses.lean).

#### 2.4 Minor notation & indexing typos in prose and intermediate displays

- **Proposition 3.11 (`main.tex:904`)**: Writes `0 ≤ r < s < t` where `0 ≤ r < s < u` matches
  `x_{sru}` in Eq. (3.25); formalized with `0 ≤ r < s < u` in
  [`ScalarSpanFlows.lean`](Papers/arxiv_2007_03082/ScalarSpanFlows.lean).
- **Proof of Proposition 4.1 (`main.tex:1210,1219`)**: Statement parts (1)–(2) (`main.tex:1124,1129`)
  write `s ↦ a_{ts}`, while two lines in the proof prose (`main.tex:1210,1219`) still write `a_{st}`.
  Formalized consistently as `fun s ↦ a t s` in [`Harnesses.lean`](Papers/arxiv_2007_03082/Harnesses.lean).
- **Theorem 4.4 / Eq. (4.26a) (`main.tex:1420`)**: Side condition prints `0 < r < u` (the
  conditional variance `Var(X_s | F_{r,u})` holds for `0 < r < s < u`; positive denominator
  `c(r, u) > 0` holds for `0 < r < u`). Both are stated explicitly in `quadratic_harness_variance`
  in [`QuadraticHarnesses.lean`](Papers/arxiv_2007_03082/QuadraticHarnesses.lean).
- **Proof of Lemma 4.7 (`main.tex:1484-1485,1512-1526`)**: Lists `1, X_s, X_t, X_s X_t, X_s^2,
  X_t^2` for `0 < r < s < t < u`, while Eq. (4.29) equates coefficients of
  `(1, X_r, X_u, X_r X_u, X_r^2, X_u^2)` given `F_{r,u}`-measurability, and the unnumbered display
  at `main.tex:1512-1526` (`main.tex:1520`) writes `A_{t,s,u}` with commas for `A_{tsu}`. Both are
  handled consistently in [`QuadraticHarnessShift.lean`](Papers/arxiv_2007_03082/QuadraticHarnessShift.lean).

## Source & Attribution

- **Title**: *Flows in near algebras with applications to harnesses*
- **Author(s)**: Włodzimierz Bryc, Jacek Wesołowski, Agnieszka Zięba
- **Copyright**: Copyright © 2020 Włodzimierz Bryc, Jacek Wesołowski, Agnieszka Zięba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.03082 (`arXiv:2007.03082v3`); DOI: https://doi.org/10.4064/cm8549-1-2022; *Colloquium Mathematicum* 170 (2022), 211–238 (`main.tex`, lines 1–1886 up to `\end{document}`, no external figures or ancillary files)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Architecture & Module Inventory

### Shared Mathematical Infrastructure (`PaperLib`)

- [`PaperLib/Algebra/Nearring/LeftNearAlgebra.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Nearring/LeftNearAlgebra.lean):
  universe-polymorphic `LeftNearAlgebra` carrier, `Algebra.toLeftNearAlgebra`,
  `LeftNearAlgebra.mulOppositeNearring` (`Nearring Vᵐᵒᵖ`), null elements `LeftNearAlgebra.IsNull`,
  null-shifted unit lemmas (`unitOneAddOfIsNull`, `unitAddOfIsNull`), and the canonical
  `AffineProd`, `Pair`, and `projFstEnd` models.

### Paper Formalization (`Papers/arxiv_2007_03082/`)

All paper declarations reside strictly inside `namespace Papers.arxiv_2007_03082` across the
17 modules under [`Papers/arxiv_2007_03082/`](.):

1. **Section 2 — One-way flows in left near algebras**:
   - [`OneWayFlows.lean`](Papers/arxiv_2007_03082/OneWayFlows.lean): null-shifted reciprocal identity
     (`smul_inv_add_smul_inv_add_smul_eq_one`), parametric generator theorem for one-way flows
     (`IsOneWayFlow`, `isOneWayFlow_iff_existsUnique_generator`), affine-product and
     endomorphism-pair characterizations (`isOneWayFlow_pair_iff_existsUnique`,
     `isOneWayFlow_endPair_iff_existsUnique`), and non-constant rank-1 witness
     (`isOneWayFlow_projFstEnd`).
2. **Section 3.0 — Double near algebras and two-way flows**:
   - [`DoubleNearAlgebras.lean`](Papers/arxiv_2007_03082/DoubleNearAlgebras.lean): `DoubleMonoid`, `DoubleNearAlgebra`,
     `LeftView`/`RightView` bridges to `LeftNearAlgebra`, unit groups `LUnit`/`RUnit`, and
     null-shifted reciprocal laws.
   - [`TwoWayFlows.lean`](Papers/arxiv_2007_03082/TwoWayFlows.lean): `IsTwoWayFlow`, `affineTwoWayFlow`, `quadCurve`,
     uniqueness of flow generators (`existsUnique_generator_of_isTwoWayFlow`), and partial converse
     (`isPartialTwoWayFlow_of_generator`).
   - [`FlowGenerators.lean`](Papers/arxiv_2007_03082/FlowGenerators.lean): `IsFlowGenerator`, sufficient condition
     (`isFlowGenerator_of_suff`), and full flow-generator characterization
     (`isTwoWayFlow_iff_isFlowGenerator`).
3. **Section 3.1 — Flows in endomorphism pairs and scalar span**:
   - [`EndPairFlows.lean`](Papers/arxiv_2007_03082/EndPairFlows.lean): double near algebra structure on
     `LeftNearAlgebra.Pair L`, affine evaluation (`pairEval`), unit characterizations, and operator
     two-way flow classification (`isTwoWayFlow_pair_iff_exists_b`,
     `isTwoWayFlow_endPair_iff_exists_b`).
   - [`ScalarSpanFlows.lean`](Papers/arxiv_2007_03082/ScalarSpanFlows.lean): canonical embedding `spanMap` of
     `LeftNearAlgebra.Pair ℝ` into `span ℝ {rone, lone}` and scalar-span two-way flow
     classification (`isFlowGenerator_smul_rone_add_smul_lone_iff`,
     `isTwoWayFlow_and_mem_span_iff`).
4. **Section 3.2 — Quadratic-harness double near algebra**:
   - [`QuadraticHarnessDNA.lean`](Papers/arxiv_2007_03082/QuadraticHarnessDNA.lean): 8-dimensional `QHDNA` (`ℝ⁶ × ℝ²`)
     double near algebra, inverses, `QHDNA.lowerPair`, counterexample (`kontrprzykladGen`,
     `not_isTwoWayFlow_kontrprzykladFamily`), and the quadratic-harness two-way flow theorem
     (`isTwoWayFlow_qhdna_iff`).
5. **Section 4.1 — Past-future conditioning and quadratic-regression harnesses**:
   - [`CondRegressions.lean`](Papers/arxiv_2007_03082/CondRegressions.lean): `pastFutureSigma`, `pastSigma`,
     `nullCompleteSigma`, pull-out/tower calculus, `IsHarness`, `IsStandardQuadraticHarness`,
     `AELinearIndep`, and the harness martingale theorem (`IsHarness.condExp_pastSigma_ae_eq_self`).
   - [`Harnesses.lean`](Papers/arxiv_2007_03082/Harnesses.lean): non-extendable positive-time affine flow
     (`affine_flow_pos_not_extendable`), shift-flow reduction
     (`harness_quadratic_regression_shift`), and bounded/unbounded regression dichotomy
     (`harness_quadratic_regression_bounded`, `harness_quadratic_regression_unbounded`).
   - [`BrownianWitnesses.lean`](Papers/arxiv_2007_03082/BrownianWitnesses.lean): real-time pre-Brownian extension
     (`extendNNRealProcess`), `canonicalBrownianProcess` under `BrownianReal.canonicalLaw`, full
     non-vacuity witness (`canonicalBrownian_satisfies_quadReg`), and `r = 0` counterexample
     (`errata_tw_g_harnesik_r_eq_zero_false`).
6. **Section 4.2 — Generalized linear regressions**:
   - [`LinearRegressions.lean`](Papers/arxiv_2007_03082/LinearRegressions.lean): slope-difference flow reduction
     (`linear_regression_shift`), bounded/unbounded dichotomy (`linear_regression_dichotomy`,
     `linear_regression_generalized_bounded`, `linear_regression_generalized_unbounded`), and
     bounded/unbounded Brownian non-vacuity witnesses (`canonicalBrownian_satisfies_linearReg`,
     `scaledCanonicalBrownian_satisfies_linearReg_unbounded`).
7. **Section 4.3 — Classification of standard quadratic harnesses**:
   - [`QuadraticHarnessScale.lean`](Papers/arxiv_2007_03082/QuadraticHarnessScale.lean): variance polynomials `qhDenom` /
     `qhQuadForm` and multiplicative perturbation API (`scaleProcess`).
   - [`QuadraticHarnessShift.lean`](Papers/arxiv_2007_03082/QuadraticHarnessShift.lean): positive-time `QHDNA` flow
     reduction (`quadratic_harness_qhdna_flow`) and shifted conditional-variance parametrization
     (`quadratic_harness_lemma_p`).
   - [`QuadraticHarnesses.lean`](Papers/arxiv_2007_03082/QuadraticHarnesses.lean): global conditional-variance
     classification (`quadratic_harness_variance`), coefficient extraction
     (`quadratic_harness_coeffs_of_condVar`), `χ ∈ {0, 1}` dichotomy
     (`quadratic_harness_chi_dichotomy`), and near-zero unboundedness
     (`quadratic_harness_unbounded_near_zero`).
   - [`CanonicalBrownianVar.lean`](Papers/arxiv_2007_03082/CanonicalBrownianVar.lean): joint non-vacuity witness on
     `canonicalBrownianProcess` (`canonicalBrownian_satisfies_quadraticHarnessVariance`).
   - [`QMinusOneBrownian.lean`](Papers/arxiv_2007_03082/QMinusOneBrownian.lean): Kolmogorov projective-limit construction
     of the `q = -1` Brownian Markov process (`qMinusOneLaw`, `qMinusOneBrownian`), variance
     identities, and failure of 6-element linear independence
     (`not_aeLinearIndep_six_qMinusOneBrownian`).
   - [`ChiZeroNonUniqueness.lean`](Papers/arxiv_2007_03082/ChiZeroNonUniqueness.lean): explicit non-uniqueness witness at
     `χ = 0` via multiplicative perturbations of `qMinusOneBrownian`
     (`exists_nonunique_quadratic_harness_chi_zero`).
