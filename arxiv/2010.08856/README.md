# Nonmonotonic Confining Potential and Eigenvalue Density Transition for Generalized Random Matrix Model (`arXiv:2010.08856v1`)

Lean 4 formalization of Swapnil Yadav, Kazi Alam, K. A. Muttalib, and Dong Wang,
*Nonmonotonic confining potential and eigenvalue density transition for generalized random matrix
model* (`arXiv:2010.08856v1`, *Phys. Rev. E* 103, 042137 (2021)).

All proofs in `Papers.arxiv_2010_08856` are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Numerical plot sweeps (`1 < θ < 2`, Figs. 2–12) and heuristic
physical discussion in Section 6 and Appendix C (`d ≠ 3`) provide motivating context in the source
paper and lie outside deductive theorem proving; all analytical definitions, identities, schematic
Joukowsky diagram mappings (Fig. 1 and Fig. 13), Riemann–Hilbert reductions, variational theorems,
phenomenological potential analyses, and transport-moment derivations are formalized, together with
explicit counterexamples and sharp repairs for seven local statement discrepancies documented in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Nonmonotonic confining potential and eigenvalue density transition for generalized random matrix model*
- **Author(s)**: Swapnil Yadav, Kazi Alam, K. A. Muttalib, Dong Wang
- **Copyright**: Copyright © 2020 Swapnil Yadav, Kazi Alam, K. A. Muttalib, Dong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.08856 (`arXiv:2010.08856v1`); DOI: https://doi.org/10.1103/PhysRevE.103.042137; Phys. Rev. E 103, 042137 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Canonical Foundations

- **Axioms**: Verified exclusively under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- **Canonical carriers reused**:
  - `ProbabilityTheory.cauchyTransform` and `MeasureTheory.resolventTransform`
    (`stieltjesTransform`, Schwarz reflection, analyticity, and Stieltjes–Perron inversion).
  - `MeasureTheory.logEnergy` and `MeasureTheory.logPotential` (`gammaLogEnergy`,
    `gammaELPotential`, `SatisfiesGammaEL`, `SatisfiesGammaELStrict`).
  - `TauCeti.Probability.marchenkoPastur` (bridged to `laguerreMeasure β` in
    `LaguerreEquilibrium.lean` and `HardEdgeSynthesis.lean`).
  - `Matrix.unitaryGroup (Fin N) ℂ` and normalized Haar probability measure
    (`TransportQ1D.lean`).

## Module Map

- [`Papers/arxiv_2010_08856.lean`](Papers/arxiv_2010_08856/): Top-level module entry point
  re-exporting all formalization modules.
- [`Defs.lean`](Papers/arxiv_2010_08856/Defs.lean): Core definitions for the `γ`-ensemble and Laguerre `β`-ensemble JPDs
  (Eqs. (1.1), (A1)), channel conductance and conductance distribution `P(g)` (Eqs. (1.2), (6.1)),
  logarithmic energy and Euler–Lagrange conditions (Eqs. (2.1)–(2.2)), hard- and soft-edge Joukowsky
  maps and contours (Eqs. (2.3)–(2.4), (B1)–(B3)), complex transforms (Eq. (2.5)), and Cauchy
  principal value and integral/density operators (Eqs. (2.14)–(2.17), (B13)–(B16)).
- [`JoukowskyContours.lean`](Papers/arxiv_2010_08856/JoukowskyContours.lean): Hard-edge and soft-edge Joukowsky
  differentiability, asymptotics, contour reality, conjugate symmetry, positive-root geometry
  (Fig. 1 and Fig. 13), and disproofs/repairs of Eqs. (2.4), (B2), and (B3).
- [`RiemannHilbertIntegralEq.lean`](Papers/arxiv_2010_08856/RiemannHilbertIntegralEq.lean): Complex transform asymptotics
  (`N(0) = θ`, `N_s(-1) = 0`, `N(s) → 1`), Riemann–Hilbert jump reduction (Eqs. (2.8), (2.12),
  (B7), (B11)), unit-circle Sokhotski–Plemelj radial limits (Eq. (2.9)), conjugate-symmetric
  contour reductions, and repaired Eqs. (2.14)–(2.17) / (B13)–(B16).
- [`LaguerreEquilibrium.lean`](Papers/arxiv_2010_08856/LaguerreEquilibrium.lean): Appendix A.1 Laguerre `β`-ensemble
  equilibrium density (Eq. (A2)), normalization, `x^(-1/2)` origin asymptotic, `marchenkoPastur 1`
  pushforward, hyperbolic/Chebyshev logarithmic potential integrals, and full Euler–Lagrange
  variational proof (`laguerreMeasure_satisfiesGammaELStrict`).
- [`ThetaOneRiemannHilbert.lean`](Papers/arxiv_2010_08856/ThetaOneRiemannHilbert.lean): Appendix A.2 exact `θ = 1`
  Riemann–Hilbert reduction (`M_+(s₁) = M_+(s₂)`), exact linear effective potentials `f(x) = x`
  (Eq. (A5)) and `f(x) = 4 x / (1 + γ)`, explicit unit-circle `circleIntegral` verification of Eqs.
  (2.10)–(2.11), and soft-edge `θ = 1` inverse branch.
- [`CauchyPVInversion.lean`](Papers/arxiv_2010_08856/CauchyPVInversion.lean): Closed-form `θ = 1` kernels `φ(x, y)` and
  `χ(x, y)`, symmetric Cauchy principal value convergence, totalization guard for non-Lebesgue-integrable
  `f * χ`, verification of repaired Eqs. (2.14), (2.17), (B13), (B16), and disproofs of the
  literal printed equations for `γ ≠ 1`.
- [`PhenomenologicalModel.lean`](Papers/arxiv_2010_08856/PhenomenologicalModel.lean): Sections 3–5 confining potentials
  (`linearPotential`, `quadraticPotential`, `claeysRomanoPotential`), phenomenological 3D
  disordered-conductor model `Γ(a, γ)` (strict monotonicity and blowup at `γ_c = e / (1 + e)`) and
  `phenomPotential` (Eqs. (5.1)–(5.2), unique global minimum, nonmonotonicity, separation from
  Section 1 line 89), and metallic/insulating `channelConductance` bounds.
- [`TransportQ1D.lean`](Papers/arxiv_2010_08856/TransportQ1D.lean): Appendix C MPK transfer matrix polar decomposition,
  time-reversal and flux conservation, transmission matrix unitary identities and disproof of line
  761 (Eq. (C2)), generalized DMPK operator (`generalizedDMPKOp`, Eq. (C4)), and Haar-unitary Q1D
  moments `K_{ab}^{Q1D} = (1 + δ_{ab}) / (N + 1)` and `γ_{ab}^{Q1D} = 1` (Eq. (C5)).
- [`HardEdgeSynthesis.lean`](Papers/arxiv_2010_08856/HardEdgeSynthesis.lean): Schematic Fig. 1 and Fig. 13 critical points,
  endpoint limits, and branch-cut rays `(5)`–`(6)`; analyticity and Stieltjes–Perron inversion for
  `stieltjesTransform` and `thetaStieltjesTransform` on `ℍ_θ \ [a, b]` (Eq. (2.5)); unscaled
  `marchenkoPastur 1` Euler–Lagrange theorem; Section 6 conductance distribution `P(g)` (Eq. (6.1))
  and transmission-variable bridge (Eq. (1.2)); and intended-domain non-vacuity and Eq. (B3)
  witnesses.
- [Formalization Notes](#formalization-notes): Formal verification notes and Lean counterexamples/repairs for local
  statement discrepancies in `arXiv:2010.08856v1`.

## Formalization Notes

All items below document local statement discrepancies observed in the compiled LaTeX source
`betaensembles_version3.tex` (`arXiv:2010.08856v1`, *Phys. Rev. E*
103, 042137 (2021)). Each discrepancy admits a sharp repair verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), together with explicit counterexamples proving the
literal printed form fails on genuine inputs.

1. **Section 2, Eq. (2.4) (, `betaensembles_version3.tex:128-132`, `arXiv:2010.08856v1`) — Angular domain `0 < φ < 2π` for `r(φ)`**:
   - *Printed statement*: Defines the hard-edge contour `ν` via
     `r(φ) = tan(φ / (1 + θ)) / (sin φ - cos φ * tan(φ / (1 + θ)))` for `0 < φ < 2π`, asserting
     all resulting points `r(φ) e^{iφ}` map to the real line under `J_c`.
   - *Discrepancy*: When `θ > 1` and `φ ∈ (π, 2π)`, `r(φ)` becomes negative (for instance at
     `θ = 2, φ = 5π/3`) and `J_c(r(φ) e^{iφ})` is not real-valued (for instance at
     `θ = 2, φ = 5π/4`). The upper branch `ν₁` is parameterized by `0 < φ < π` (where `r(φ) > 0`
     for all `θ ≥ 1`) and the lower branch `ν₂` is its complex conjugate `r(|φ|) e^{iφ}` for
     `-π < φ < 0` (`r(-φ) = r(φ)`).
   - *Formalization*: Disproved for `0 < φ < 2π` in
     `Papers.arxiv_2010_08856.refute_hardEdgeContour_radius_nonneg_on_Ioo_two_pi` and
     `Papers.arxiv_2010_08856.refute_hardEdgeContour_real_on_Ioo_two_pi`
     (`Papers/arxiv_2010_08856/JoukowskyContours.lean`); repaired on `(-π, 0) ∪ (0, π)` in
     `Papers.arxiv_2010_08856.hardEdgeContourRadius_pos`,
     `Papers.arxiv_2010_08856.hardEdgeJoukowsky_contour_pos`, and
     `Papers.arxiv_2010_08856.hardEdgeJoukowsky_contourPoint_neg`.

2. **Appendix B, Eq. (B2) (, `betaensembles_version3.tex:611-614`, `arXiv:2010.08856v1`) — Spurious `-1` in `y(φ)`**:
   - *Printed statement*: Setting `(s + 1) / s = r e^{iφ}`, Eq. (B2) prints
     `y(φ) = (-r sin φ - 1) / (r² - 2r cos φ + 1)`.
   - *Discrepancy*: Inverting `(s + 1) / s = r e^{iφ}` gives
     `s = (r e^{iφ} - 1)⁻¹ = ((r cos φ - 1) - i r sin φ) / (r² - 2r cos φ + 1)`, so the `-1` in
     the numerator of `y(φ)` is extraneous and fails whenever `r e^{iφ} ≠ 1`.
   - *Formalization*: Disproved in
     `Papers.arxiv_2010_08856.refute_softEdgeContourYPrinted_general` and
     `Papers.arxiv_2010_08856.refute_softEdgeContourYPrinted`
     (`Papers/arxiv_2010_08856/JoukowskyContours.lean`); repaired via `softEdgeContourY` in
     `Papers.arxiv_2010_08856.inv_sub_one_eq_softEdgeContourXY`.

3. **Appendix B, Eq. (B3) (`betaensembles_version3.tex:615-619`, `arXiv:2010.08856v1`) — Missing `c₁ / c₀` coefficient in the quadratic equation for `r(φ)`**:
   - *Printed statement*: Eq. (B3) writes
     `r²(φ) + [(c₁ / c₀) cos φ - sin φ / tan(φ / θ) - 2 cos φ] r(φ) + (1 - c₁ / c₀) = 0`.
   - *Discrepancy*: Expanding `Im((c₁ s + c₀) e^{iφ / θ}) = 0` with `s = (r e^{iφ} - 1)⁻¹` yields
     `r² + [(c₁ / c₀) cos φ - (c₁ / c₀)(sin φ / tan(φ / θ)) - 2 cos φ] r + (1 - c₁ / c₀) = 0`:
     the `sin φ / tan(φ / θ)` term is missing the prefactor `c₁ / c₀`. On the intended regime
     `0 < c₁ < c₀`, `1 < θ`, `φ ∈ (0, π)`, positive solutions of the printed equation do not
     lie on `Im J_{c₁,c₀}(s) = 0`, and at `φ = π` the printed quadratic has no nonnegative roots.
   - *Formalization*: Disproved in
     `Papers.arxiv_2010_08856.refute_softEdgeContourQuadraticPrinted`,
     `Papers.arxiv_2010_08856.refute_softEdgeContourQuadraticPrinted_pi_no_pos_root`
     (`Papers/arxiv_2010_08856/JoukowskyContours.lean`), and on the exact intended domain
     `0 < c₁ < c₀`, `1 < θ` in
     `Papers.arxiv_2010_08856.refute_softEdgeContourQuadraticPrinted_intendedDomain`
     (`Papers/arxiv_2010_08856/HardEdgeSynthesis.lean`); repaired via `softEdgeContourQuadratic` in
     `Papers.arxiv_2010_08856.softEdgeJoukowsky_contour_im_eq_zero_iff`,
     `Papers.arxiv_2010_08856.softEdgeCritical_roots_pos`, and
     `Papers.arxiv_2010_08856.softEdgeContourQuadratic_eventually_roots_pos`.

4. **Section 2, Eq. (2.14) (, `betaensembles_version3.tex:221-225`) and Appendix B, Eq. (B13) (, `betaensembles_version3.tex:717-721`, `arXiv:2010.08856v1`) — Incorrect `γ` prefactors in the integral equation for `f`**:
   - *Printed statement*: Both equations print
     `f(y; γ) = V'(y) y / γ - ((1 - γ) / γ) [1 + (2π)⁻¹ ∫ f(x; γ) φ(x, y) dx]`.
   - *Discrepancy*: Substituting `N₊(s₁) + N₋(s₂) = f(y; γ) + 2 [1 + (2π)⁻¹ ∫ f(x; γ) φ(x, y) dx]`
     into `(1 - γ)[N₊(s₁) + N₋(s₂)] + 2γ f(y; γ) = 2 V'(y) y` (Eq. (2.12) / Eq. (B11)) collects
     `(1 - γ + 2γ) f = (1 + γ) f`, giving exact prefactors `2 / (1 + γ)` and `2(1 - γ) / (1 + γ)`
     rather than `1 / γ` and `(1 - γ) / γ` (the printed form matches only at `γ = 1`, and is
     inconsistent with Appendix A.2 line 571 and line 584 where `(1 + γ) f(x) = 2 V'(x) x`).
   - *Formalization*: Disproved for every `γ > 0`, `γ ≠ 1` at `θ = 1` in
     `Papers.arxiv_2010_08856.refute_hardEdgeIntegralRHSPrinted_thetaOne` and
     `Papers.arxiv_2010_08856.refute_integralEqRHSPrinted_thetaOne_soft`
     (`Papers/arxiv_2010_08856/CauchyPVInversion.lean`); repaired via `integralEqRHSOp` /
     `hardEdgeIntegralRHSOp` in `Papers.arxiv_2010_08856.integralEqRHSOp_of_rh_jump`,
     `Papers.arxiv_2010_08856.integralEqRHSOp_sub_printed`
     (`Papers/arxiv_2010_08856/RiemannHilbertIntegralEq.lean`), and
     `Papers.arxiv_2010_08856.hardEdgeIntegralRHSOp_thetaOne_linearTwo`,
     `Papers.arxiv_2010_08856.hardEdgeIntegralRHSOp_thetaOne_laguerre`,
     `Papers.arxiv_2010_08856.integralEqRHSOp_thetaOne_soft`
     (`Papers/arxiv_2010_08856/CauchyPVInversion.lean`).

5. **Section 2, Eq. (2.17) (, `betaensembles_version3.tex:236-243`) and Appendix B, Eq. (B16) (, `betaensembles_version3.tex:732-739`, `arXiv:2010.08856v1`) — Spurious `1 / γ` factor in the density formula (and Cauchy PV regularization)**:
   - *Printed statement*: Prints `σ(y; γ) = (-1 / (2π² γ y)) ∫_b^a x V'_eff(x; γ) χ(x, y) dx`
     (with `a = 0` in Eq. (2.17)).
   - *Discrepancy*: For the equivalent Muttalib--Borodin ensemble (`γ = 1`) with effective potential
     `V'_eff(x; γ) = f(x; γ) / x`, Stieltjes inversion yields `(2π² y)⁻¹ ∫_a^b f(x; γ) χ(x, y) dx`
     without dividing by `γ`; the printed `1 / γ` factor causes `∫ σ = γ⁻¹ ≠ 1` whenever `γ ≠ 1`.
     Additionally, `x ↦ f(x) χ(x, y)` has a `1 / (x - y)` singularity and fails to be Lebesgue
     integrable (`not_intervalIntegrable_thetaOne_chi`), requiring the symmetric Cauchy principal
     value `cauchyPVIntegral`.
   - *Formalization*: Disproved for all `γ > 0`, `γ ≠ 1` in
     `Papers.arxiv_2010_08856.refute_hardEdgeDensityPrinted_thetaOne` and
     `Papers.arxiv_2010_08856.refute_densityInversionPrinted_thetaOne_soft`
     (`Papers/arxiv_2010_08856/CauchyPVInversion.lean`); repaired via `densityInversionPVOp` and
     `hardEdgeDensityPVOp` (with algebraic scaling relation on `densityInversionOp`) in
     `Papers.arxiv_2010_08856.contour_hardEdgeKernelChi_eq`,
     `Papers.arxiv_2010_08856.contour_hardEdgeKernelChi_of_deletedIntegrable`,
     `Papers.arxiv_2010_08856.densityInversionOp_eq_mul_printed`,
     `Papers.arxiv_2010_08856.hardEdgeDensityPVOp_thetaOne_linearTwo`,
     `Papers.arxiv_2010_08856.hardEdgeDensityPVOp_thetaOne_linearTwo_integral_eq_one`, and
     `Papers.arxiv_2010_08856.densityInversionPVOp_thetaOne_soft`.

6. **Section 1 (`betaensembles_version3.tex:89`) vs. Section 5 Eq. (5.2) (, `betaensembles_version3.tex:405`, `arXiv:2010.08856v1`) — Logarithmic potential discrepancy**:
   - *Printed statement*: Section 1 (`line 89`) summarizes the phenomenological potential as
     `V(x) = Γ x - (1/2) ln(sinh² √x)`, whereas Fig. 7 (`line 346`) and Eq. (5.2) (`line 405`)
     write `V(x, γ) = Γ x - (1/2) ln(sinh(2√x))`.
   - *Discrepancy*: For all `Γ` and every `x > 0`, the two formulas differ strictly by
     `(1/2) ln(2 coth √x) > 0`.
   - *Formalization*: Exact separation proved in
     `Papers.arxiv_2010_08856.phenomPotentialIntro_sub_phenomPotential`,
     `Papers.arxiv_2010_08856.phenomPotential_lt_intro`, and
     `Papers.arxiv_2010_08856.phenomPotential_ne_intro`
     (`Papers/arxiv_2010_08856/PhenomenologicalModel.lean`).

7. **Appendix C (`betaensembles_version3.tex:761`, `arXiv:2010.08856v1`) — Transmission identity `t t† = v* (1 + λ)⁻¹ v`**:
   - *Printed statement*: From the MPK polar decomposition `M` (`lines 755-758`), Appendix C (`line 761`)
     states `t t† = v* (1 + λ)⁻¹ v`.
   - *Discrepancy*: Here `v*` denotes entrywise conjugation (`v.map (starRingEnd ℂ)`), not conjugate
     transpose `v†`, so `v* (1 + λ)⁻¹ v` need not even be Hermitian for non-symmetric unitary `v`,
     whereas `t t†` is always Hermitian. Moreover, the left/right unitary factors give
     `t† t = v† (1 + λ)⁻¹ v` and `t t† = u (1 + λ)⁻¹ u†` (both sharing eigenvalues `(1 + λ_a)⁻¹`
     and Landauer trace `∑_a (1 + λ_a)⁻¹`).
   - *Formalization*: Disproved for all `2 × 2` matrices `t` via explicit unitary `v` in
     `Papers.arxiv_2010_08856.printedTransmissionRHS_counterexample_not_isHermitian` and
     `Papers.arxiv_2010_08856.printedTransmissionRHS_counterexample_ne_mul_conjTranspose`
     (`Papers/arxiv_2010_08856/TransportQ1D.lean`); repaired in
     `Papers.arxiv_2010_08856.transmissionMatrix_conjTranspose_mul`,
     `Papers.arxiv_2010_08856.transmissionMatrix_mul_conjTranspose`,
     `Papers.arxiv_2010_08856.trace_transmissionMatrix_mul_conjTranspose`, and
     `Papers.arxiv_2010_08856.trace_transmissionMatrix_conjTranspose_mul`.
