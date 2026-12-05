# Killing Tensor Fields of Third Rank on a Two-Dimensional Riemannian Torus

Complete Lean 4 formalization of Vladimir A. Sharafutdinov's paper *Killing tensor fields of third rank on a two-dimensional Riemannian torus* (`arXiv:2011.09603v1`, 2020-11-18), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Vladimir A. Sharafutdinov, *Killing tensor fields of third rank on a two-dimensional Riemannian torus*, `arXiv:2011.09603v1` (`2020-11-18`, `main.tex`).

- **Compiled numbering & identifier correspondence**: In the compiled paper, shared theorem numbering gives Theorem 1.1, Theorem 1.2, Proposition 1.3, Proposition 1.4, Theorem 1.5, Proposition 2.1, and Lemma 4.1 (and in Sections 2–3, Eqs. (2.1)–(2.10) and Eqs. (3.1)–(3.56)). The Lean declarations `proposition_1_1`, `proposition_1_2`, and `theorem_1_3` formalize Proposition 1.3, Proposition 1.4, and Theorem 1.5, respectively.
- **Theorem 1.2 (fixed-parameter standing convention)**: `theorem_1_2` and `theorem_1_2_pseudodiff` make explicit the standing assumption used in Section 3 of the paper that `λ` and `λ + λ₀` solve Eq. (1.6) / Eq. (1.8) with the same fixed constants `(a₁, a₂, c₁, c₂)` (or `(a, c)`), with `(c₁, c₂) ≠ (0, 0)` (respectively `c ≠ 0`) and `λ₀ ≠ 0`.
- **Proposition 1.3 (periodicity and regularity)**: `proposition_1_1` and `proposition_1_1_fourier` make explicit the standing `Γ`-periodicity hypothesis required for the zero-mean inverse Laplacian `Δ⁻¹` in Eq. (1.7), hold at `C³` regularity, and allow arbitrary complex `c : ℂ`.
- **Proposition 1.4 (equiangular spectral lines for real-valued metrics)**: `proposition_1_2` constructs the three equiangular lines `L₀`, `L₁`, `L₂` (at angle `π / 3`) outside the universal quantifier over real-valued `C³` `Γ`-periodic functions `lam : ℂ → ℝ`, reflecting the paper's convention that metric factors are real-valued.

## Source & Attribution

- **Title**: *Killing tensor fields of third rank on a two-dimensional Riemannian torus*
- **Author(s)**: Vladimir A. Sharafutdinov
- **Copyright**: Copyright © 2020 Vladimir A. Sharafutdinov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.09603 (`arXiv:2011.09603v1`, 2020-11-18); arXiv math.DG (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled theorem, proposition, lemma, and core structural construction in `main.tex` is formalized and proved under standard Lean axioms:

- **Section 1 (General Killing tensors & geodesic first integrals)**: symmetric covariant tensor fields `S^m`, symmetrized tensor product `σ(f ⊗ h)`, Levi-Civita inner derivative `d = σ ∇`, graded Leibniz rule, Killing tensor equation (`df = 0`), musical equivalence with Killing vector fields, Killing property of the metric tensor, irreducibility, velocity polynomials on `TM`, and equivalence between Killing tensor fields and polynomial first integrals of the geodesic flow.
- **Section 2 (Proposition 2.1 & Theorem 1.1)**: global isothermal Riemannian torus `(ℂ / Γ, λ |dz|²)` constructed via lattice quotient descent on `TauCeti` Riemannian manifolds; explicit isothermal coordinate formulas for the Levi-Civita connection, inner derivative, Hessian, and Laplace–Beltrami operator; self-contained proof of Proposition 2.1 characterizing third-rank Killing tensor fields via the traceless Hessian equation Eq. (2.1); Cauchy–Riemann reduction (Eqs. (2.2)–(2.5)) proving Theorem 1.1 in both its quadratic Fourier system form Eq. (1.6) and nonlocal pseudodifferential Wirtinger form Eq. (1.8) (with their standalone equivalence between Eq. (1.6) and Eq. (1.8) proved at `C²` regularity); and integer-basis normalization Eqs. (2.6)–(2.10).
- **Section 3 (Propositions 1.3–1.4 & Theorem 1.2)**: constant-shift characterization Proposition 1.3, three-line spectral characterization Proposition 1.4, similarity invariance, primitive dual-lattice normalization, two-line and three-line reductions to the trilinear sequence system, Theorem 1.2, and the geometric Killing vector field corollaries stated in the abstract.
- **Sections 4–5 (Lemma 4.1 & Theorem 1.5)**: symmetry transformations Eq. (4.1), subsystems Eqs. (4.2)–(4.5), Lemma 4.1, and Theorem 1.5 in both `ℤ → ℂ` and subtype `{n : ℤ // n ≠ 0} → ℂ` formulations.

## Module Map

All declarations live in `namespace Papers.arxiv_2011_09603`.

| Module | Main Contents | Source Correspondence |
|:--- |:--- |:--- |
| `Papers.arxiv_2011_09603.KillingTensors` | `SymmetricTensorField`, `symmMul`, `innerDeriv`, `innerDeriv_symmMul`, `IsKillingTensor`, `IsIrreducibleKillingTensor` | Section 1, Eq. (1.1) |
| `Papers.arxiv_2011_09603.GeodesicIntegrals` | `velocityPolynomial`, `hasDerivAt_velocityPolynomial_of_isGeodesicCurve`, `isKillingTensor_iff_velocityPolynomial_const_along_geodesics` | Section 1 (geodesic first integrals) |
| `Papers.arxiv_2011_09603.LatticeFourier` | `dualLattice2Pi`, `fourierCoeffLattice`, `hasSum_fourierCoeffLattice`, `smooth_synthesis_of_summable`, `latticeSpectrum`, `IsOneDimensionalPeriodic` | Section 1, Eq. (1.5), Eqs. (1.9)–(1.11) |
| `Papers.arxiv_2011_09603.FourierKilling` | `SatisfiesFourierKillingSystem`, `invLaplacian`, `SatisfiesPseudodiffKillingEq`, `satisfiesFourierKillingSystem_iff_int`, `proposition_1_1`, `proposition_1_2` | Eqs. (1.6)–(1.8), Eq. (1.12), Eqs. (2.6)–(2.10), Propositions 1.3–1.4 |
| `Papers.arxiv_2011_09603.IsothermalTorus` | `IsothermalPlane`, `IsothermalRiemannianTorus`, covering descent, isothermal Levi-Civita/Hessian/Laplacian formulas, `tracelessHessianPlane`, `sourceTensorTc`, `exists_nonzero_killingField_of_isOneDimensionalPeriodic`, `exists_reducible_rank3_killingTensor_of_isOneDimensionalPeriodic` | Sections 1–2, Eqs. (1.2)–(1.4), Eq. (1.9), Eq. (2.1) |
| `Papers.arxiv_2011_09603.Proposition21` | `exists_smooth_potential_of_closed`, `mkPlaneSymmetricTensorField₃`, `proposition_2_1` | Section 2, Proposition 2.1 |
| `Papers.arxiv_2011_09603.TrilinearSystem` | `IsTrilinearSolution`, `IsHermitianSeq`, `HasL1Decay`, `IsOneDimSeqSolution`, `lemma_4_1`, `theorem_1_3`, `theorem_1_3_subtype`, `exists_nontrivial_trilinearSolution` | Sections 1, 4–5, Eqs. (1.13)–(1.15), Eqs. (4.1)–(4.5), Lemma 4.1, Theorem 1.5 |
| `Papers.arxiv_2011_09603.Theorem12` | `exists_normalized_basis_with_unit_real`, `three_line_lattice_params`, `theorem_1_2`, `theorem_1_2_pseudodiff` | Section 3, Eqs. (3.2)–(3.56), Theorem 1.2 |
| `Papers.arxiv_2011_09603.Theorem11` | `theorem_1_1`, `theorem_1_1_pseudodiff`, `exists_nonzero_killingField_of_shifted_killing_eq`, `exists_nonzero_killingField_of_shifted_pseudodiff_eq`, `nonvacuity_isothermalTorus_witness` | Abstract, Section 2 (Eqs. (2.2)–(2.5)), Theorem 1.1 |
