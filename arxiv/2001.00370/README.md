# Stability Analysis for Multispecies Convection-Diffusion-Reaction in Poroelastic Tissue (`arXiv:2001.00370`)

Lean 4 formalization of the mathematical model, dispersion-relation factorization, linear
stability analysis, and time-discrete mixed finite element formulation of
De Oliveira Vilaca, Gomez-Vargas, Kumar, Ruiz-Baier, and Verma (`arXiv:2001.00370`).

## Source & Attribution

- **Title**: *Stability analysis for a new model of multispecies convection-diffusion-reaction in poroelastic tissue*
- **Author(s)**: Luis Miguel de Oliveira Vilaca, Bryan Gomez-Vargas, Sarvesh Kumar, Ricardo Ruiz-Baier, Nitesh Verma
- **Copyright**: Copyright © 2020 Luis Miguel de Oliveira Vilaca, Bryan Gomez-Vargas, Sarvesh Kumar, Ricardo Ruiz-Baier, Nitesh Verma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.00370 (`arXiv:2001.00370`); DOI: https://doi.org/10.1016/j.apm.2020.04.014; Applied Mathematical Modelling, 84, 425-446, 2020
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all analytical definitions, stability criteria, and discrete variational
and matrix results in Sections 1–3 of `z-for-arxiv.tex` under
standard Lean axioms, together with explicit Lean counterexamples and sharp repairs for the seven
statement or typographical discrepancies documented in [Formalization Notes](#formalization-notes).
The MATLAB parameter-sweep contour and dispersion plots in Section 2.5
(`fig:lin_ex8`–`fig:lin_ex11`) and the FEniCS finite-element numerical simulations in Section 4
(`Tests 1–5`, `fig:ex03`–`fig:ex05`) are numerical experiments and plots rather than formal
mathematical theorems; the analytical `β₂ = 0.6319` positivity claim from Section 2.5
(`baseline_beta2_6319_pos_witness`) and the baseline parameters shared with Section 4 are
formalized.

## Module Architecture

- [Papers/arxiv_2001_00370.lean](Papers/arxiv_2001_00370/): Top-level export module importing
  all nine sub-modules below.
- [Model.lean](Papers/arxiv_2001_00370/Model.lean) (*Section 1*): Constitutive three-field Biot stress and total pressure
  equivalence (`cauchyStress_eq_biotStressField`, `massStorageRate_eq`), modified Schnakenberg
  kinetics (`schnakenbergF`, `schnakenbergG`), homogeneous equilibrium
  (`homogeneous_steadyState_equilibrium`), steady-state chemical Jacobian trace/determinant,
  Robin and mixed boundary predicates, and baseline parameters.
- [Dispersion.lean](Papers/arxiv_2001_00370/Dispersion.lean) (*Section 2.1*): Transverse shear polynomial
  `P₁(φ; k²) = ρ φ² + μ k²` with pure-imaginary root characterization
  (`shearDispersionPoly_roots_re_zero`), fifth-order polynomial `P₂(φ; k²)`, the `(d + 4) × (d + 4)`
  linearized Fourier–Laplace symbol matrix `symbolMatrix`, isotropic `Υ = I` coefficients, and
  verification of the missing `c₀` factor in printed `A₂`.
- [SymbolFactorization.lean](Papers/arxiv_2001_00370/SymbolFactorization.lean) (*Section 2.1*): Arbitrary-dimension
  (`1 ≤ d`) determinant factorization `det_symbolMatrix_eq`:
  `det(symbolMatrix) = P₁(φ; ‖k‖²)^(d - 1) * P₂(φ; ‖k‖², ∑ j, hatU j * k j)` via Householder
  orthogonal similarity.
- [HomogeneousStability.lean](Papers/arxiv_2001_00370/HomogeneousStability.lean) (*Sections 2.2–2.3*): `k² = 0` reduction
  to the chemical Jacobian, exact homogeneous stability criterion `(2.2)`
  (`homogeneousStability_iff`, `chemicalJacobian_isHurwitzStable_iff`), refutation of the `ρ = 0`
  homogeneous stability claim (`rho_zero_homogeneous_instability_counterexample`), and full
  degree-5 (`degree5_routhHurwitz_iff`, `(2.3)`–`(2.6)`) and degree-3 (`degree3_routhHurwitz_iff`,
  `(2.7)`) Routh–Hurwitz equivalences.
- [UncoupledStability.lean](Papers/arxiv_2001_00370/UncoupledStability.lean) (*Sections 2.3 and 2.5*): Affine dominance
  identities expressing `A₁, A₂, A₃` in terms of `A₀` (`uncoupled_coeff_pos_of_A0_nonneg`), sharp
  necessary-and-sufficient criterion for `∃ k² > 0, A₀(k²) < 0`, proof of necessity and explicit
  counterexample to sufficiency of `(2.8) ∧ (2.9)` (`cond28_and_cond29_not_sufficient`),
  `β₁`-invariance (`beta1_invariance_turing_threshold`), and baseline Turing/positivity witnesses
  (`baseline_turing_instability_witness`, `baseline_beta2_6319_pos_witness`).
- [DegenerateCases.lean](Papers/arxiv_2001_00370/DegenerateCases.lean) (*Section 2.4*): Exact dispersion formulas,
  uncoupled factorizations, and coupled instability witnesses for `β₁ = 0`, `β₃ = 0`, and
  `β₂ = 0`, refutation of the `(1 + β₂)²` macro typo in `A₁^(3)` and the `w₁₀`-omitted
  `θ^(2)`, refutation of the claimed `β₂ = 0` instability equivalence, and sharp repair
  `beta2_zero_turing_a0_iff`.
- [DiscreteScheme.lean](Papers/arxiv_2001_00370/DiscreteScheme.lean) (*Section 3*): Time-discrete mixed FEM variational
  formulation (`DiscreteCoupledStep`), block bilinear form (`poroelasticBlockForm`), strict
  coercivity (`isCoercive_poroelasticBlockForm`, `isCoercive_speciesStepForm`), and single-step
  existence and uniqueness via Lax–Milgram (`existsUnique_discreteCoupledStep`).
- [DiscreteMatrix.lean](Papers/arxiv_2001_00370/DiscreteMatrix.lean) (*Section 3*): Galerkin Gram/stiffness matrices,
  repaired five-block linear system `repairedBlockMatrix` and `repairedRhsVector`, exact
  equivalence with the variational step (`discreteCoupledStep_iff_repairedBlockMatrix_mulVec`),
  and nonsingularity/unique solvability (`isUnit_det_repairedBlockMatrix`).
- [DiscreteWitness.lean](Papers/arxiv_2001_00370/DiscreteWitness.lean) (*Section 3*): Six counterexample theorems refuting
  each typographical discrepancy in the printed basis-expanded matrix assembly, the four-block
  exact-Jacobian Newton tangent algebraic system (`newtonTangentMatrix_mulVec_iff`), and
  concrete Euclidean coercivity and invertibility witnesses including baseline parameters
  (`baseline_witness_invertible`).

## Verification

Verified with scoped Lean builds and checks:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2001_00370`
- `lake exe axioms --module Papers.arxiv_2001_00370`

## Formalization Notes

Compiled source: `z-for-arxiv.tex` (`arXiv:2001.00370`,
*Applied Mathematical Modelling* 84 (2020), 425–446; DOI `10.1016/j.apm.2020.04.014`).
Every discrepancy below was verified in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Missing `c₀` Factor in Isotropic `A₂(k²)` (`z-for-arxiv.tex:454-455`)

- **Source statement**: In the Section 2.1 specialization to isotropic active stress
  `Υ = I`, the `γ k²` active-stress bracket of `A₂(k²)` (`z-for-arxiv.tex:454-455`) omits
  the specific storage factor `c₀` that multiplies the corresponding `γ` bracket in the
  general dispersion coefficient (`z-for-arxiv.tex:435`).
- **Formalization & verification**: `Papers.arxiv_2001_00370.coeffA2Iso` retains the exact
  factor `c₀`, `Papers.arxiv_2001_00370.coeffA2_iso_eq` proves that `coeffA2` specializes
  identically to `coeffA2Iso` when `hatUK = i k²`, and
  `Papers.arxiv_2001_00370.coeffA2_iso_missing_c0_discrepancy` proves at the paper's
  baseline parameters (`k² = 1`, `γ = 10⁻⁴`, `θ₁ = -1`, `θ₂ = 0`) that the formula printed
  without `c₀` differs strictly from `coeffA2Iso`.

### 2. Quasistatic (`ρ = 0`) Homogeneous Stability Claim (`z-for-arxiv.tex:488`)

- **Source statement**: Section 2.2 (`z-for-arxiv.tex:488`) states: *"Additionally, we
  observe that the system is homogeneously stable irrespective of the parameter values, by
  simply imposing that `ρ = 0`, i.e., removing the acceleration term in the momentum
  equilibrium."*
- **Mathematical discrepancy**: Although setting `ρ = 0` causes `P₂(φ; 0)` to vanish
  identically (`Papers.arxiv_2001_00370.dispersionEvalP2_rho_zero_kSq_zero`), the
  spatially homogeneous ODE is governed by the `2 × 2` steady-state chemical Jacobian
  (`Papers.arxiv_2001_00370.chemicalJacobian`), whose stability condition `(2.2)`
  (`β₃ - β₂ < (β₂ + β₃)³`) does not depend on `ρ`. When `(2.2)` fails, the `ρ = 0`
  dispersion cubic at small `k² > 0` inherits the instability.
- **Disproof theorem**: `Papers.arxiv_2001_00370.rho_zero_homogeneous_instability_counterexample`
  constructs positive parameters (`ρ = 0`, `β₁ = 1`, `β₂ = 1/100`, `β₃ = 1/5`, and baseline
  poromechanical constants) where `P₂(φ; 0) ≡ 0`, yet `¬ (chemicalJacobian β₁ β₂ β₃).IsHurwitzStable`,
  the chemical Jacobian has a strictly positive real eigenvalue, and at `k² = 1/100` the
  quasistatic cubic has `A₂ < 0` and admits a strictly positive real root `φ > 0`.

### 3. Insufficiency of Conditions `(2.8)` and `(2.9)` for Turing Instability (`z-for-arxiv.tex:539-540, 552`)

- **Source statement**: Section 2.3 introduces `(2.8)` (`D₂(β₃ - β₂) - D₁(β₂ + β₃)³ > 0`) and
  `(2.9)` (`36 B² E² - 128 D₁ D₂ E³ > 0`, where `B = β₁ betaDC` and `E = β₁² (β₂ + β₃)²`),
  interpreting the positive discriminant `(2.9)` of `a₀'(k²)` together with `(2.8)` as the
  patterning condition for `a₀(k²) < 0`.
- **Mathematical discrepancy & repair**: `Papers.arxiv_2001_00370.exists_kSq_pos_uncoupledCoeffA0_neg_iff`
  proves the sharp criterion: `∃ k² > 0, A₀(k²) < 0` holds if and only if `(2.8)` holds and
  `4 D₁ D₂ (β₂ + β₃)² < betaDC²` (equivalently `B² > 4 D₁ D₂ E`), whereas `(2.9)` only
  enforces `B² > (32/9) D₁ D₂ E`. Thus `(2.8) ∧ (2.9)` is necessary
  (`Papers.arxiv_2001_00370.cond28_and_cond29_necessary`) but not sufficient.
- **Disproof theorem**: `Papers.arxiv_2001_00370.cond28_and_cond29_not_sufficient`
  exhibits positive parameters (`D₁ = 1`, `D₂ = 19`, `β₁ = 1`, `β₂ = 1/4`, `β₃ = 3/4`)
  satisfying `(2.2)`, `(2.8)`, and `(2.9)` simultaneously while `A₀(k²) ≥ 0` for all
  `k² ≥ 0` and `A₀(k²) > 0` for all `k² > 0`.

### 4. Omitted Steady-State Factor `w₁₀` in `θ^(2)` (`z-for-arxiv.tex:609`)

- **Source statement**: Equation `(2.10)` (`z-for-arxiv.tex:609`) writes
  `θ^(2) = -2 τ (1, 0)ᵀ` for `r^(2)(w) = w₁²`, whereas `z-for-arxiv.tex:445` defines
  `θ_j = (∂_w σ_act(w₀))_j` with `σ_act(w) = -τ r(w)`.
- **Formalization**: The exact partial derivative at `w₀` is `(-2 τ (β₂ + β₃), 0)`
  (`Papers.arxiv_2001_00370.exactActiveGrad2`), and
  `Papers.arxiv_2001_00370.thetaCoupling2_vs_exact_deriv_ne` proves it differs from
  `Papers.arxiv_2001_00370.thetaCoupling2` whenever `τ ≠ 0` and `β₂ + β₃ ≠ 1`.

### 5. Typographical Exponent `(1 + β₂)²` vs `(1 + β₂²)` in `A₁^(3)` (`z-for-arxiv.tex:149, 661`)

- **Source statement**: The macro `\AICIIbT` (`z-for-arxiv.tex:149`), used in `A₁^(3)(k²)`
  at `z-for-arxiv.tex:661`, prints `(1 + β₂)²` in place of `(1 + β₂²)`.
- **Formalization & check**: `Papers.arxiv_2001_00370.coeffA1_beta3_zero` proves the
  exact `β₃ = 0` identity using `(1 + β₂²)`, and
  `Papers.arxiv_2001_00370.coeffA1_beta3_zero_printed_discrepancy` proves the printed
  expression differs from `uncoupledCoeffA1 ... (β₃ := 0)` by
  `2 β₁ β₂ (κ / η) (2 μ + λ) (k²)² ≠ 0`.

### 6. Claimed Instability Equivalence at `β₂ = 0` (`z-for-arxiv.tex:673-676`)

- **Source statement**: Section 2.4 (`z-for-arxiv.tex:673-676`) states: *"For `β₂ = 0`, the
  system can enter an instability region if and only if `0 < β₃ < √(min(1, D₂ / D₁))`."*
- **Mathematical discrepancy & repair**:
  - `Papers.arxiv_2001_00370.beta2_zero_claimed_cond_incompatible_with_hom` shows that for
    `0 < β₃`, the claimed bound forces `β₃ < 1`, directly contradicting homogeneous stability
    `(2.2)` (`1 < β₃` at `β₂ = 0`, `Papers.arxiv_2001_00370.beta2_zero_hom_iff`).
  - `Papers.arxiv_2001_00370.beta2_zero_claimed_iff_disproof` refutes both directions in
    the uncoupled regime:
    1. *Failure of necessity (even alongside `(2.2)`)*: `D₁ = 1, D₂ = 25, β₁ = 1, β₃ = 2`
       satisfies `(2.2)` and violates `β₃ < √(min(1, D₂ / D₁)) = 1`, yet at `k² = 1/2` has
       `A₀ < 0`, fails Hurwitz stability for both `ρ > 0` and `ρ = 0`, and admits a positive
       real root `φ > 0`.
    2. *Failure of sufficiency for `A₀ < 0` Turing patterning*: `D₁ = 1, D₂ = 1, β₁ = 1, β₃ = 1/2`
       satisfies `0 < β₃ < √(min(1, D₂ / D₁)) = 1`, yet `A₀(k²) ≥ 0` for all `k² ≥ 0`
       (`A₀(k²) > 0` for all `k² > 0`), and at `ρ = 0, k² = 1` the dispersion cubic is
       strictly Hurwitz stable (note that `β₃ < 1` violates homogeneous stability `(2.2)`,
       so unstable modes still arise at sufficiently small `k² > 0`).
  - *Sharp repair*: `Papers.arxiv_2001_00370.beta2_zero_turing_a0_iff` proves that for
    positive parameters at `β₂ = 0`, `∃ k² > 0, A₀(k²) < 0` holds if and only if
    `2 √(D₁ D₂) β₃ < D₂ - D₁ β₃²` (equivalently `β₃ < (√2 - 1) √(D₂ / D₁)`), and
    `Papers.arxiv_2001_00370.beta2_zero_turing_with_hom_iff` combines this sharp Turing
    criterion with homogeneous stability `1 < β₃`.

### 7. Typographical Discrepancies in Printed Section 3 Block Matrix Assembly (`z-for-arxiv.tex:805-852`)

In expanding the variational equations `(3.1)`–`(3.6)` (`z-for-arxiv.tex:774-795`) into
basis-indexed equations (`z-for-arxiv.tex:804-810`), elementary matrix entries
(`z-for-arxiv.tex:828-833`), and the block system `A X^{n+1} = H^n` (`z-for-arxiv.tex:835-852`),
six typographical discrepancies appear in print (each refuted against `(3.1)`–`(3.6)` in
`DiscreteWitness.lean` and repaired in `DiscreteMatrix.lean` via `repairedBlockMatrix` and
`repairedRhsVector`):

1. Missing factor `2` in front of `∑ (φ_j, φ_i) U_j^n` on line 805 (present in `δ_{tt}` and
   in `2 \tilde{A}_1 U_j^n` on line 848) — `Papers.arxiv_2001_00370.erratum_missing_factor_two_contradicts_momentum`.
2. Sign `-Δt` instead of `+Δt` on the diffusion terms `a_4` and `a_5` on lines 809–810 —
   `Papers.arxiv_2001_00370.erratum_negative_diffusion_sign_contradicts_species`.
3. `c₀ + α / λ` instead of `c₀ + α² / λ` in `\tilde{a}_{2,ij}` on line 829 (matching `(3.6)`
   and line 806) — `Papers.arxiv_2001_00370.erratum_alpha_storage_entry_contradicts_fluid_mass`.
4. `J_{2,i} = Δt J_{f_h^{n+1}}` instead of `Δt J_{g_h^{n+1}}` on line 833 —
   `Papers.arxiv_2001_00370.erratum_J2_copied_from_Jf_contradicts_species2`.
5. Placement of the load vector `F` inside row 1 of `A` on line 836 and swapped `(P, Φ)`
   columns (`B_1^T` vs `O`) relative to `(U, P, Φ, W)` on lines 841–845 —
   `Papers.arxiv_2001_00370.erratum_F_in_matrix_A_and_swapped_cols_contradicts_momentum`.
6. Replacement of `W_{2,j}^n` by `W_{1,j}^n` in row 4 of `H` (line 851) together with
   collapsing the two decoupled species blocks into `\tilde{A}_4 + A_4 + \tilde{A}_5 + A_5`
   on `(W_{1,j}, W_{2,j})` (line 839) —
   `Papers.arxiv_2001_00370.erratum_W1_in_W2_row_and_collapsed_species_contradicts_species`.
