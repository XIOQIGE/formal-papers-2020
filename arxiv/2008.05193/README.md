# Necessary and Sufficient Conditions for Time Reversal Symmetry in Presence of Magnetic Fields

Formalization in Lean 4 (`v4.36.0`) of Davide Carbone and Lamberto Rondoni,
*Necessary and Sufficient Conditions for Time Reversal Symmetry in Presence of Magnetic Fields*
(`arXiv:2008.05193v1`; *Symmetry* 2020, 12(8), 1336, DOI `10.3390/sym12081336`).

## Formalization Notes

Source inspected: `template.tex`
(Davide Carbone and Lamberto Rondoni, *Necessary and Sufficient Conditions for Time Reversal
Symmetry in Presence of Magnetic Fields*, `arXiv:2008.05193v1`,
DOI `10.3390/sym12081336`).

- **Non-degenerate parameter conditions** (Propositions 2.2–2.5; Eqs. (2.21)–(2.24),
  (2.27)–(2.28), (2.31), (2.34)–(2.35), (2.39);
  `template.tex:240-261, 280-296, 303-310, 335-366, 412-420, 448-456, 548-549`):
  The necessity equivalences `minimalCoupling_sq_iff`, `diag_minimalCoupling_sq_iff`,
  `swapXY_minimalCoupling_sq_iff`, `diag_minimalCoupling_gauge_sq_iff`,
  `swapXY_minimalCoupling_gauge_sq_iff`, `prop_2_1_gauge_tri_iff`, and
  `prop_2_2_minimalCoupling_tri_iff` state `q ≠ 0`, since at `q = 0` minimal-coupling kinetic
  norms coincide identically for every vector potential $\boldsymbol{A}$. Similarly,
  `landauGaugeY_diag_strict_iff`, `landauGaugeY_swapXY_strict_false`, and
  `card_constFieldZ_symmetries` state $A_0 \neq 0$ or $B_0 \neq 0$ to match the non-zero
  uniform-field classification, and `particleSwap_not_kinetic_invariant` states
  $m_1 \neq m_2$, $m_1 \neq 0$, $m_2 \neq 0$, and $\boldsymbol{p}_1 \neq 0$ so kinetic
  denominators and the swap difference are non-degenerate. In
  `norm_add_smul_sq_eq_norm_sub_smul_sq_iff`, the necessity direction is proved algebraically by
  evaluating at $\boldsymbol{p} = 0$ and general $\boldsymbol{p}$
  (`template.tex:289-295, 321-332`).
- **Signed-permutation involution scope** (Proposition 2.1, Eqs. (2.10)–(2.16),
  `template.tex:153-229`):
  Coordinate matrices are formalized via `IsSignedPermInvolution3` ($M_{i,j} = s_i \delta_{j, \sigma(i)}$
  with $s_i \in \{\pm 1\}$, $\sigma^2 = 1$, and $M^2 = 1$), which enforces equal signs $s_P$ on
  transposed $2 \times 2$ blocks and yields the counts $20$ and $20^N$
  (`isSignedPermInvolution3_iff_exists_timeReversalOp`, `card_timeReversalOp`,
  `card_multiTimeReversalOp`), alongside `symplectic_sign_reversal` for arbitrary
  $M_x \in O(3)$.
- **$C^2$ vector-potential regularity** (Proposition 2.5, `template.tex:448-459`, matching
  `template.tex:411`):
  `curlReal_vecFieldAct`, `exists_gradReal_eq_of_curlReal_eq_zero`, and the magnetic-field
  characterizations (`prop_2_2_magnetic_tri_iff`, `prop_2_2_minimalCoupling_tri_iff`,
  `hamiltonian_gauge_tri_of_magnetic_and_pot`, `scalarPotHamiltonian_gauge_tri`) state
  `ContDiff ℝ 2 A` so that mixed partial derivatives commute and curl-free fields integrate
  globally on $\mathbb{R}^3$.
- **Coordinate-index notation alignment** (Eqs. (2.33) and (2.35), `template.tex:354, 374`):
  In the third component of the $(x, y)$-swap conditions (`swapXY_minimalCoupling_sq_iff` and
  `swapXY_minimalCoupling_gauge_sq_iff`), the printed sign factor `-s_z` corresponds to the
  third-axis sign `-s_3` used across the swap parameterization.
- **Polarisable Ion Model (PIM) dipole term** (Example 2.4, Eqs. (2.58)–(2.62),
  `template.tex:594-626`):
  `pimChargePotential_tri`, `pimDispersionPotential_tri`, and `pimRepulsionPotential_tri` hold
  unconditionally for all $20$ generalized time-reversal operations. As noted at
  `template.tex:626`, the induced dipole moments $\boldsymbol{\mu}_i$ in Eq. (2.62) are
  recursively coupled across all particles, so four-term PIM invariance is formalized in
  `pimPotential_tri_of_equivariant_dipoles` under orthogonal equivariance of
  $\boldsymbol{\mu}_i$.

## Source & Attribution

- **Title**: *Necessary and sufficient conditions for time reversal symmetry in presence of magnetic fields*
- **Author(s)**: Davide Carbone, Lamberto Rondoni
- **Copyright**: Copyright © 2020 Davide Carbone, Lamberto Rondoni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2008.05193 (`arXiv:2008.05193v1`); DOI: https://doi.org/10.3390/sym12081336; Symmetry 2020, 12(8), 1336
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Definitions, intermediate derivations, main propositions, and physical potential examples in
`template.tex` (`arXiv:2008.05193v1`) are proved under standard Lean axioms inside
`namespace Papers.arxiv_2008_05193` (see `## Formalization Notes` for parameter, regularity,
and PIM induced-dipole details).

## Module Map

- `Papers/arxiv_2008_05193/TimeReversalOps.lean`: $3 \times 3$ signed-permutation involutions,
  single-particle ($\lvert\mathcal{T}\rvert = 20$) and multi-particle ($20^N$) generalized
  time-reversal maps, symplectic sign alternation, and non-invariance of inter-particle swaps
  when $m_j \neq m_{j+1}$.
- `Papers/arxiv_2008_05193/CorrelatorsAndOnsager.lean`: phase-space time correlators,
  Kubo–Casimir field-inversion reciprocity, time-reversal correlator reciprocity without
  inverting $\boldsymbol{B}$, Green–Kubo transport coefficients, Onsager reciprocal relations,
  unit-Jacobian phase-space volume preservation, and confined-domain invariance.
- `Papers/arxiv_2008_05193/MinimalCouplingAndGauge.lean`: minimal-coupling kinetic energy,
  strict and gauge-covariant component matching conditions, Coulomb gauge, $C^2$ gauge
  equivalence classes, gauge characterization $\mathcal{M}'\boldsymbol{A} \in [-\boldsymbol{A}]$,
  and uniform-field Landau/symmetric gauge examples.
- `Papers/arxiv_2008_05193/MagneticFieldConditions.lean`: magnetic pseudovector transformation
  $\mathcal{M}'\boldsymbol{B} = -\boldsymbol{B}$, three-dimensional Poincaré lemma on
  $\mathbb{R}^3$, explicit component matching equations for all $8$ diagonal and $12$ swap
  operators, and Hamiltonian invariance for general and scalar potentials.
- `Papers/arxiv_2008_05193/ForcePotentials.lean`: classification of the $8$ symmetries for a
  uniform magnetic field along the $z$-axis and invariance of central pair potentials, the
  Coulomb ring-shaped (Hartmann) potential, momentum-dependent fermion-like potentials, and
  the Polarisable Ion Model (PIM; unconditional for charge, dispersion, and repulsion, and
  under orthogonal equivariance of induced dipoles for polarization).

## Source-to-Lean Correspondence

| Paper Reference (`template.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, Eqs. (1.1)–(1.2) | `casimir_correlator_reciprocity` | `CorrelatorsAndOnsager.lean` |
| Section 2.1, Eq. (2.1) | `IsTimeReversalSymmetry` | `TimeReversalOps.lean` |
| Section 2.1, Eqs. (2.2)–(2.8) | `correlator`, `weightedCorrelator`, `correlator_time_neg`, `correlator_reciprocity`, `weightedCorrelator_time_neg`, `weightedCorrelator_reciprocity`, `greenKuboCoeff`, `onsager_reciprocal_relations`, `TimeReversalOp.measurePreserving_phaseMap`, `measurePreserving_multiPhaseMap` | `CorrelatorsAndOnsager.lean` |
| Section 2.2, Proposition 2.1, Eqs. (2.10)–(2.16) | `symplectic_sign_reversal`, `TimeReversalOp`, `isSignedPermInvolution3_iff_exists_timeReversalOp`, `card_timeReversalOp`, `TimeReversalOp.phaseMap`, `TimeReversalOp.phaseMap_involutive` | `TimeReversalOps.lean` |
| Section 2.2, Eqs. (2.17)–(2.20) | `multiPhaseMap`, `card_multiTimeReversalOp`, `particleSwap_not_kinetic_invariant` | `TimeReversalOps.lean` |
| Section 2.2, Proposition 2.2, Eqs. (2.9), (2.21)–(2.25) | `minimalCouplingKinetic`, `hamiltonian`, `minimalCoupling_sq_phaseMap_eq`, `minimalCoupling_sq_iff`, `diag_minimalCoupling_sq_iff`, `swapXY_minimalCoupling_sq_iff` | `MinimalCouplingAndGauge.lean` |
| Section 2.2, Proposition 2.3, Eqs. (2.26)–(2.35) | `diag_minimalCoupling_gauge_sq_iff`, `swapXY_minimalCoupling_gauge_sq_iff`, `landauGaugeY_diag_strict_iff`, `landauGaugeY_swapXY_strict_false`, `symmetricGaugeZ_swapXY_strict` | `MinimalCouplingAndGauge.lean` |
| Section 2.3, Proposition 2.4, Eqs. (2.36)–(2.39) | `IsCoulombGauge`, `GaugeEquivalent`, `curlReal_eq_of_gaugeEquivalent`, `prop_2_1_gauge_tri_iff`, `multi_kinetic_gauge_tri`, `gaugeEquivalent_landauGaugeY_landauGaugeX`, `swapXY_true_true_landauGaugeX_eq_neg_landauGaugeY` | `MinimalCouplingAndGauge.lean` |
| Section 2.3, Remarks 2.1–2.2 | `weightedCorrelator_domain_reciprocity`, `reflection_not_mapsTo_posHalfSpace` | `CorrelatorsAndOnsager.lean` |
| Section 2.4, Proposition 2.5, Eqs. (2.40)–(2.49) | `TimeReversalOp.pseudoVecAct`, `curlReal_vecFieldAct`, `exists_gradReal_eq_of_curlReal_eq_zero`, `prop_2_2_magnetic_tri_iff`, `prop_2_2_minimalCoupling_tri_iff`, `diag_magnetic_tri_iff`, `swapXY_magnetic_tri_iff`, `swapYZ_magnetic_tri_iff`, `swapXZ_magnetic_tri_iff` | `MagneticFieldConditions.lean` |
| Section 2.4, Eqs. (2.50)–(2.52) | `hamiltonian_gauge_tri_of_magnetic_and_pot`, `scalarPotHamiltonian`, `scalarPotHamiltonian_gauge_tri` | `MagneticFieldConditions.lean` |
| Section 2.5, uniform $\boldsymbol{B} = (0, 0, B_0)$ | `constFieldZ`, `constFieldZ_diag_iff`, `constFieldZ_swapXY`, `constFieldZ_swapYZ_false`, `constFieldZ_swapXZ_false`, `constFieldZ_tri_iff`, `card_constFieldZ_symmetries` | `ForcePotentials.lean` |
| Section 2.5, Example 2.1, Eq. (2.53) | `pairDist`, `pairDist_matMul_eq`, `centralPairPotential`, `centralPairPotential_tri` | `ForcePotentials.lean` |
| Section 2.5, Example 2.2, Eqs. (2.54)–(2.56) | `hartmannSingle`, `hartmannPotential`, `cylindricalRadiusSq_diag_eq`, `cylindricalRadiusSq_swapXY_eq`, `hartmannPotential_diag_tri`, `hartmannPotential_swapXY_tri` | `ForcePotentials.lean` |
| Section 2.5, Example 2.3, Eq. (2.57) | `fermiMomentumSingle`, `fermiMomentumPotential`, `fermiMomentumPotential_tri` | `ForcePotentials.lean` |
| Section 2.5, Example 2.4, Eqs. (2.58)–(2.62) | `pimChargePotential`, `pimDispersionPotential`, `pimRepulsionPotential`, `pimPolarizationPotential`, `pimPotential`, `pimChargePotential_tri`, `pimDispersionPotential_tri`, `pimRepulsionPotential_tri`, `pimPotential_tri_of_equivariant_dipoles` | `ForcePotentials.lean` |
