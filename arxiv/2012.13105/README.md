# Time-Dependent Unbounded Hamiltonian Simulation with Vector Norm Scaling

Lean 4 formalization of *Time-dependent unbounded Hamiltonian simulation with vector norm scaling*
(`arXiv:2012.13105v1`) by Dong An, Di Fang, and Lin Lin.

## Formalization Notes

The notes below record two minor transcription discrepancies identified while formalizing the compiled
source `main.tex` (`arXiv:2012.13105v1`) of Dong An, Di Fang, and
Lin Lin, *Time-dependent unbounded Hamiltonian simulation with vector norm scaling*. Both occur in
intermediate integral error-kernel formulas; every downstream operator-norm, vector-norm, and
complexity theorem in Sections 4–6 holds verbatim as stated.

### 1. Inner integral upper limit in `E_{g,1}(h)`

- **Compiled source location (`arXiv:2012.13105v1`)**: `main.tex`, lines 453 and 1489
  ( and its proof in Appendix B).
- **Note**: In the Taylor expansion of
  $E_{g,1}(h) = \mathrm{i} f_1(h)\bigl[\exp(\operatorname{ad}_{\mathrm{i}\int_0^h f_2(s')\,ds'\,H_2})(H_1) - H_1\bigr]$,
  the printed expression uses upper limit $h$ inside the exponential conjugation,
  $$E_{g,1}^{\mathrm{printed}}(h) = \int_0^h f_1(h) f_2(s) \exp\!\left(\operatorname{ad}_{\mathrm{i}\int_0^h f_2(s')\,ds'\,H_2}\right)([H_1, H_2])\,ds,$$
  whereas applying the fundamental theorem of calculus to
  $s \mapsto \exp(\operatorname{ad}_{\mathrm{i}\int_0^s f_2(s')\,ds'\,H_2})(H_1)$ yields upper
  limit $s$:
  $$E_{g,1}(h) = \int_0^h f_1(h) f_2(s) \exp\!\left(\operatorname{ad}_{\mathrm{i}\int_0^s f_2(s')\,ds'\,H_2}\right)([H_1, H_2])\,ds.$$
- **Lean counterexample**: `Papers.arxiv_2012_13105.exists_counterexample_errorKernelGen1Printed`
  in `Papers/arxiv_2012_13105/ErrorRepFirstOrder.lean`, on `EuclideanSpace ℂ (Fin 2)` with
  self-adjoint Pauli operators $H_1 = \sigma_x$, $H_2 = \sigma_z$, constant controls
  $f_1 \equiv 1$, $f_2 \equiv 1$, and $h = \pi/2$, showing both
  $E_{g,1}^{\mathrm{printed}}(\pi/2) \neq E_{g,1}(\pi/2)$ and failure of the resulting integral
  representation for $U_{g,1}(h, 0) - U(h, 0)$.
- **Formalized statement**: `Papers.arxiv_2012_13105.error_rep_gen1` in
  `Papers/arxiv_2012_13105/ErrorRepFirstOrder.lean` proves the exact identity with inner upper
  limit $s$. Because $\exp(\operatorname{ad}_{\mathrm{i}\int_0^s f_2 H_2})$ is unitary for every
  $s$, all downstream norm bounds in Sections 4–6 are unaffected.

### 2. Transcription slips in the expanded kernel `E_{s,2}(h)`

- **Compiled source location (`arXiv:2012.13105v1`)**: `main.tex`, lines 1548–1564
  (, referenced by  at line 466 and derived in
  Appendix B at lines 1616–1657).
- **Note**: Three algebraic transcription slips appear in the 17-term expanded display for
  $E_{s,2}(h)$:
  1. In lines 1551 and 1557, the conjugated operator is printed as $H_1$ rather than the
     commutator $[H_1, H_2]$ (originating from differentiating
     $\exp(\operatorname{ad}_{-\mathrm{i} s f_2(s/2) H_2})(H_1)$).
  2. In lines 1554 and 1559, the overall prefactors on the
     $\exp(\operatorname{ad}_{\mathrm{i}(s/2) f_1(s/2) H_1})([H_1, H_2])$ integrals differ from
     the exact Taylor expansion of
     $f_2(h)\exp(\operatorname{ad}_{\mathrm{i}(h/2) f_1(h/2) H_1})(H_2)$: the exact coefficients
     are $-(f_2'(s) f_1(s/2) + \tfrac{1}{2} f_2(s) f_1'(s/2))(h - s)$ (replacing line 1554) and
     $-(\tfrac{1}{2} f_2'(s) f_1'(s/2) + \tfrac{1}{8} f_2(s) f_1''(s/2)) s(h - s)$ (replacing
     line 1559).
  3. In lines 1555, 1560, and 1562, the three $[H_2, [H_1, H_2]]$ integrals carry a $+\mathrm{i}$
     sign instead of $-\mathrm{i}$ (since
     $\frac{d^2}{ds^2} \exp(\operatorname{ad}_{-\mathrm{i} g(s) H_2})(H_1)$ produces
     $(-\mathrm{i})^2 [H_2, [H_2, H_1]] = +[H_2, [H_1, H_2]]$, which after multiplication by
     $-\mathrm{i} f_1(s/2)$ carries $-\mathrm{i}$).
- **Lean counterexamples**:
  - `Papers.arxiv_2012_13105.exists_counterexample_errorKernelStd2Printed` in
    `Papers/arxiv_2012_13105/ErrorRepStdSecond.lean`, on `EuclideanSpace ℂ (Fin 2)` with
    $H_1 = H_2 = I$ and $f_1(t) = t$, $f_2(t) = 1$, where the exact kernel vanishes identically
    while the printed kernel retains $(h^2 / 4) I \neq 0$, giving a counterexample to both the kernel equality and
    the resulting integral representation.
  - `Papers.arxiv_2012_13105.exists_counterexample_errorKernelStd2Printed_const` in
    `Papers/arxiv_2012_13105/ErrorRepStdSecond.lean`, with constant controls $f_1 \equiv f_2 \equiv 1$
    and self-adjoint Pauli operators $H_1 = \sigma_x$, $H_2 = \sigma_z$ at $h = \pi/2$, isolating
    the sign discrepancy in line 1555.
- **Amended statements**: `Papers.arxiv_2012_13105.error_rep_std2` and
  `Papers.arxiv_2012_13105.error_rep_std2_expanded` in
  `Papers/arxiv_2012_13105/ErrorRepStdSecond.lean` prove the exact integral representation and
  17-term Taylor expansion. Moreover,  Part 3 holds verbatim with all
  printed preconstants $\alpha_{s,2}, \beta_{s,2}, \gamma_{s,2}$ via a symmetric midpoint
  decomposition (`Papers.arxiv_2012_13105.error_trotterstep_std2` in
  `Papers/arxiv_2012_13105/OperatorNormBounds.lean`).

## Source & Attribution

- **Title**: *Time-dependent unbounded Hamiltonian simulation with vector norm scaling*
- **Author(s)**: Dong An, Di Fang, Lin Lin
- **Copyright**: Copyright © 2020 Dong An, Di Fang, Lin Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.13105 (`arXiv:2012.13105v1`); DOI: https://doi.org/10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, assumptions, lemmas, theorems, and corollaries in Sections 2–6 and
Appendices B–D of `arXiv:2012.13105v1` are formalized inside `namespace Papers.arxiv_2012_13105`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no
additional axioms. Appendix A (*Derivation of results in Table 1*) surveys complexity estimates from
cited prior works and Section 7 (*Numerical Results*) presents empirical plots; both are outside the
scope of formal theorem proving, though the periodic potential $V(x) = 1 - \cos(2\pi x)$ from
Section 7 is verified as an explicit non-commuting non-vacuity witness in `HarmonicComplexity.lean`.

Two minor transcription discrepancies were found in intermediate error-kernel formulas of
`arXiv:2012.13105v1` ( and ); both are documented in
`## Formalization Notes` with machine-checked counterexamples and corrected formulas. All downstream
error bounds and complexity theorems
hold verbatim as stated.

## Module Structure

| Section / Appendix (`arXiv:2012.13105v1`) | Module | Key Declarations |
| --- | --- | --- |
| Section 2 (Preliminaries, Lemmas 1–2) | `Preliminaries.lean` | `rescaledNorm`, `ad`, `adCLM`, `exp_adCLM_apply`, `supNormIcc`, `taylor_integral_remainder_Icc`, `variation_of_parameters_algebra_Icc` |
| Section 3.1 (Trotter schemes) | `TrotterSchemes.lean` | `exactPropagator`, `stdTrotter1`, `genTrotter1`, `stdTrotter2`, `genTrotter2`, `discretePropagator`, shift & unitarity lemmas |
| Section 3.2 & App. B (First-order error reps) | `ErrorRepFirstOrder.lean` | `error_rep_std1`, `error_rep_gen1`, `exists_counterexample_errorKernelGen1Printed` |
| Section 3.2 & App. B (Second-order std. error rep) | `ErrorRepStdSecond.lean` | `error_rep_std2`, `error_rep_std2_expanded`, `exists_counterexample_errorKernelStd2Printed`, `exists_counterexample_errorKernelStd2Printed_const` |
| Section 3.2 & App. B (Second-order gen. error rep) | `ErrorRepGenSecond.lean` | `error_rep_gen2`, `errorKernelGen2_eq_conj` |
| Section 4 (Operator-norm bounds) | `OperatorNormBounds.lean` | `error_trotterstep_std1/gen1/std2/gen2`, `operator_norm_bound` |
| Section 5.1 (Commutator assumption & Lemma 7) | `VectorNormBounds.lean` | `HasCommutatorBound`, `vector_norm_diff_le`, `vector_norm_laplacian_exp_le`, `vector_norm_exchange_prod`, `rescaledNorm_exchange_prod` |
| Section 5.2 (First-order uniform local vector bounds) | `VectorNormLocalFirst.lean` | `vector_norm_local_error_uniform_std1`, `vector_norm_local_error_uniform_gen1` |
| Section 5.2 (Second-order uniform local vector bounds) | `VectorNormLocalSecond.lean` | `vector_norm_local_error_uniform_gen2`, `vector_norm_local_error_uniform_std2`, `vector_norm_local_error_uniform` |
| Section 5.2 (Fixed-space local & global vector bounds) | `VectorNormErrors.lean` | `trotter_vector_norm_error_bound_local`, `vector_norm_global_error_uniform`, `rescaledNorm_global_error_uniform`, `trotter_vector_norm_error_bound_global`, `trotter_rescaledNorm_error_bound_global` |
| Section 6.1 & App. C–D (Finite-difference discretization) | `FiniteDifference.lean` | `fdLaplacianOp`, `fdPotentialOp`, `fdDiffOp`, `sampleGrid`, `dft_fdLaplacianOp_apply`, `norm_ad_fdLaplacianOp_fdPotentialOp_le`, `norm_ad_fdLaplacianOp_sq_fdPotentialOp_le`, `centeredSecondDiff_complex_sub_iteratedDeriv_two_le`, `harmonic_space_error` |
| Section 6.2 (Effective-mass controls & time error) | `HarmonicTimeError.lean` | `hasCommutatorBound_fd`, `effMassControl₁`, `effMassControl₂`, `effMassControls_contDiff_two_and_bounded`, `harmonic_time_error` |
| Section 6.2 (Overall complexity & witnesses) | `HarmonicComplexity.lean` | `harmonic_time_error_effMass`, `main_harmonic`, `main_harmonic_effMass`, `exists_nondegenerate_effMass_pde_solution`, `exists_noncommuting_fd_commutatorBound` |
| Umbrella re-export | `Papers/arxiv_2012_13105.lean` | Re-exports all 13 submodules |
