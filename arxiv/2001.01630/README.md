# Efficient Reordered Nonlinear Gauss--Seidel Solvers With Higher Order For Black-Oil Models

## Source & Attribution

- **Title**: *Efficient Reordered Nonlinear Gauss--Seidel Solvers With Higher Order For Black-Oil Models*
- **Author(s)**: Øystein S. Klemetsdal, Atgeirr F. Rasmussen, Olav Møyner, Knut-Andreas Lie
- **Copyright**: Copyright © 2020 Øystein S. Klemetsdal, Atgeirr F. Rasmussen, Olav Møyner, Knut-Andreas Lie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.01630 (`arXiv:2001.01630v1`); DOI: https://doi.org/10.1007/s10596-019-09844-5; *Computational Geosciences*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 development formalizes the mathematical equations, spatial discretization operators, and localized nonlinear solver theory of `arXiv:2001.01630v1` inside `namespace Papers.arxiv_2001_01630`. All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all analytical derivations and algorithmic properties in Sections 2–6, together with the closure/relative-permeability formulas and finite-grid witnesses reflecting the benchmark regimes of Section 7. Full-field reservoir simulations executed in external simulators (`OPM Flow` and `MRST` on the Norne field, SPE10 Model 2 Layer 50, and 3D Voronoi grids in Sections 7.1–7.3) are empirical numerical experiments and are represented here through their governing mathematical definitions and constructive low-dimensional witnesses rather than external simulator runs.

## Section-to-Module Mapping

| Paper Section (`paper.tex`) | Lean Module | Formalized Content |
|:--- |:--- |:--- |
| Sections 2–6 (Core definitions) | `Papers/arxiv_2001_01630/Defs.lean` | Three-phase black-oil storage/flux/source residuals, sequential pressure weights, fractional flow, polyhedral cells and grids, upwind dG residuals, scaled tensor-product Legendre basis, moment-fitting cubature matrices, mimetic velocity interpolation, order reduction, intercell flux digraphs, and nonlinear Gauss--Seidel steps. |
| Section 2 (`Governing equations`) & Section 3 (`Sequential splitting`) | `Papers/arxiv_2001_01630/BlackOilSplitting.lean` | Pore-space saturation closure, capillary-pressure gradient identities, dead-oil and two-phase specializations, backward-Euler temporal consistency ($\Delta t \to 0^+$), exact saturation elimination in the sequential pressure equation, intercell flux skew-symmetry and additivity, fractional-flow phase velocities with gravity and capillarity, and viscous co-current sign alignment. |
| Section 4 (`Discontinuous Galerkin discretization`, §§4.1–4.4) | `Papers/arxiv_2001_01630/DiscontinuousGalerkin.lean` | Upwind flux skew-symmetry and co-current scaling, linearity of weak residuals in test functions, equivalence of variational and basis weak systems, global discrete mass conservation, Bonnet's Legendre recurrence, degree-of-freedom dimension $n_{\mathrm{dof}} = \binom{k+d}{d}$, $L^2$-orthogonality on cuboid cells, exactness of moment-fitting cubature, constant-velocity consistency of mimetic velocity reconstruction, mass-preserving order reduction to $\mathrm{dG}(0)$, and 3D polyhedral cell witness. |
| Section 5.1 (`Reordering based on intercell fluxes`) & Section 5.2 (`Block-wise processing`) | `Papers/arxiv_2001_01630/FluxReordering.lean` | Upstream/downstream neighbor partitioning, weak-flux upstream locality, potential-driven acyclicity, topological cell permutation and lower-triangular Fréchet Jacobians, counter-current cubature flux cycles, strongly connected component (SCC) condensation supernodes, contiguous supernode ordering, block-lower-triangular Jacobians, and block-wise sweep invariance. |
| Section 5.3 (`Nonlinear Gauss--Seidel solvers`), Section 6 (`Solution procedure`), & Section 7 (`Numerical examples`) | `Papers/arxiv_2001_01630/GaussSeidelProcedure.lean`, `BlackOilSplitting.lean`, `DiscontinuousGalerkin.lean` | Single-pass exact convergence of reordered nonlinear Gauss--Seidel on acyclic flux digraphs, multi-iteration Gauss--Seidel loops on counter-current cycles, soundness of skipping converged components with unchanged upstream neighbors, global convergence across condensed supernode DAGs, Corey quadratic relative permeabilities, two-phase water-cut monotonicity, and constructive multi-cell witnesses. |
| Umbrella export | `Papers/arxiv_2001_01630.lean` | Public re-export of all five formalization modules. |
