# Hybridized Summation-by-Parts Finite Difference Methods (`arXiv:2002.00116`)

This directory contains a complete Lean 4 formalization of the mathematical definitions,
constructions, lemmas, theorems, and corollaries of Jeremy E. Kozdon, Brittany A. Erickson, and
Lucas C. Wilcox, *Hybridized Summation-by-Parts Finite Difference Methods* (`arXiv:2002.00116`,
published in *Journal of Scientific Computing* 87, 85 (2021),
DOI `10.1007/s10915-021-01448-5`).

All formalized results are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no custom axioms, external axiomatic pillars, or `sorry` placeholders.

## Source & Attribution

- **Title**: *Hybridized Summation-by-Parts Finite Difference Methods*
- **Author(s)**: Jeremy E. Kozdon, Brittany A. Erickson, Lucas C. Wilcox
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2002.00116 (`arXiv:2002.00116`);
  DOI: https://doi.org/10.1007/s10915-021-01448-5; Journal of Scientific Computing 87, 85 (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the
  source article. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope & Summary

- **Analyzed source version**: `arXiv:2002.00116` (`main_stripped.tex`,
  matching the published 2021 *J. Sci. Comput.* text).
- **Formalized scope**:
  - **Curvilinear model & metric identities** (Sections 2.1 & 3, Appendix A Assumption 3):
    reference square faces and normals, Jacobian determinant and inverse metric relations, surface
    Jacobians, transformed anisotropic diffusivity tensor (positivity and normal-flux
    transformation), and $2 \times 2$ eigenvalue theory.
  - **1D & 2D SBP operators** (Section 2.2–2.3): first-derivative, variable-coefficient
    second-derivative, and compatible SBP properties, Kronecker tensor-product extensions,
    volume-surface splitting identity, rectangular grid generalizations, boundary-stencil minimum
    matrices, and 1D-to-2D lifting theorems.
  - **Concrete narrow-stencil SBP & curvilinear diffusivity** (Sections 2.2, 5, Appendix A Table 1):
    exact construction and verification of the 2nd-order Strand (1994) and Mattsson (2012)
    operators on `Fin 3`, Virta–Mattsson (2014) borrowing ($l = 2$, $\beta = 4 / 11$), and
    transformed curvilinear shear grid diffusivity.
  - **Local hybridized problem & SPD theorems** (Sections 4.1–4.2, Appendices A.1–A.2): IP-H
    numerical fluxes, SAT matrix equivalence, repaired sub-unit eigenvalue volume splitting,
    rescaled $2 \times 2$ face bounds, Theorem 1 (`localMatrix_posDef`) and Corollary 1, Neumann
    boundary trace elimination, and Theorem 2 (`localMatrixNeumann_posDef`).
  - **Global hybridized problem, Schur complements & SPD theorems** (Sections 4, 4.2, Appendix A.3,
    Table 4): multi-block conforming mesh topology, interface flux continuity, global monolithic
    and Schur complement systems, static condensation equivalences, Table 4 volume and trace DOF
    count formulas, $2 \times 2$ interface coupling matrix $\mathbb{T}^j$, repaired Theorem 3
    (`globalSchurD_posDef`) and Corollary 2 (`globalMonolithicMatrix_posDef`, `globalSchurM_posDef`).
  - **Joint non-vacuity witness & statement repairs**: all main theorems and corollaries are
    instantiated simultaneously on a concrete two-block curvilinear anisotropic Strand–Mattsson
    problem, and four source statement discrepancies (corrected in the main theorems above) are
    documented with compiling counterexamples in [Formalization Notes](#formalization-notes).
- **Numerical simulation outputs & higher-order parameter tables**: The empirical Julia convergence
  and eigenvalue plots/tables in Section 5 (Figures 2–6, Tables 2–3) are external floating-point
  computations outside formal theorem scope; Table 4's exact degree-of-freedom formulas are
  formalized in `GlobalProblem.lean`. The stability proofs in `LocalProblem.lean`,
  `LocalPosDef.lean`, and `GlobalProblem.lean` apply uniformly to arbitrary SBP order satisfying
  the remainder and borrowing properties (4th- and 6th-order operator matrices from Table 1 act
  through those general interfaces, with the 2nd-order operator explicitly instantiated in
  `NarrowStencil.lean`).

## Module Map

| Module | File | Contents |
| :--- | :--- | :--- |
| Root umbrella | [`Papers/arxiv_2002_00116.lean`](Papers/arxiv_2002_00116/) | Re-exports all seven modules |
| Curvilinear model | [`CurvilinearModel.lean`](Papers/arxiv_2002_00116/CurvilinearModel.lean) | Metric identities, normal flux, $2 \times 2$ elliptic eigenvalues |
| SBP operators | [`Operators.lean`](Papers/arxiv_2002_00116/Operators.lean) | 1D/2D SBP operators, Kronecker splitting, lifting theorems |
| Narrow stencil | [`NarrowStencil.lean`](Papers/arxiv_2002_00116/NarrowStencil.lean) | 2nd-order Strand–Mattsson SBP, borrowing ($\beta = 4/11$), shear map |
| Local problem | [`LocalProblem.lean`](Papers/arxiv_2002_00116/LocalProblem.lean) | IP-H fluxes, `localMatrix`, $\theta \psi_{\min}$ split, `tauLowerBound` |
| Local SPD & Neumann | [`LocalPosDef.lean`](Papers/arxiv_2002_00116/LocalPosDef.lean) | Theorems 1 & 2, Corollary 1, `neumannTraceElim` |
| Global problem | [`GlobalProblem.lean`](Papers/arxiv_2002_00116/GlobalProblem.lean) | `HybridMeshTopology`, Schur complements, Table 4 counts, Theorem 3 & Corollary 2 |
| Witness & errata | [`ExamplesAndCounterexamples.lean`](Papers/arxiv_2002_00116/ExamplesAndCounterexamples.lean) | Joint two-block curvilinear witness and four errata counterexamples |
| Discrepancy notes | [Formalization Notes](#formalization-notes) | Statement repairs and compiling counterexample references |

## Formalization Notes

This note records four mathematical discrepancies observed when formalizing
Jeremy E. Kozdon, Brittany A. Erickson, and Lucas C. Wilcox,
*Hybridized Summation-by-Parts Finite Difference Methods* (`arXiv:2002.00116`,
`main_stripped.tex`, matching *Journal of Scientific Computing*
87, 85 (2021)). Every repaired theorem in this directory is proved under standard Lean axioms, and
each discrepancy is backed by a compiling counterexample on the paper's genuine SBP and matrix
carriers.

### 1. Semidefiniteness vs. Strict Positive Definiteness in Definitions 2 and 3

- **Compiled location**: `main_stripped.tex:1187-1220` (Section 2.2, Definitions of Second Derivative
  and Compatibility) vs. `main_stripped.tex:1244-1250` (Remark) and `18589-18617` (Appendix A,
  Assumption 1).
- **Discrepancy**: Definitions 2 and 3 literally describe the 1D stiffness matrix $A^{(c)}$ and
  the compatibility remainder $R^{(c)} = A^{(c)} - D_r^T C H D_r$ as *symmetric positive definite*,
  whereas consistent second-derivative approximations annihilate constants ($A^{(c)} \mathbf{1} = 0$)
  and wide-stencil repeated derivatives $D_{rr}^{(c)} = D_r C D_r$ give $R^{(c)} = 0$.
- **Compiling counterexamples** (`NarrowStencil.lean`):
  - `mattsson2_unitCoeff_compatible_not_posDef`: on the 3-point grid `Fin 3` with $c \equiv 1$,
    the narrow-stencil Mattsson (2012) operator satisfies `IsCompatibleSBP`, yet neither
    `mattssonStiff2` nor its rank-one remainder matrix is strictly `PosDef`.
  - `wideStencil_strand2_unitCoeff_compatible_not_posDef`: on `Fin 3` with $c \equiv 1$, the
    wide-stencil repeated derivative satisfies `IsCompatibleSBP` with zero remainder $R^{(c)} = 0$,
    and neither $R^{(c)}$ nor its stiffness matrix is strictly `PosDef`.
- **Formalization repair**: `IsSecondDerivSBP` and `IsCompatibleSBP` (`Operators.lean`) weaken the
  requirement on $A^{(c)}$ and $R^{(c)}$ to symmetric positive *semidefinite* (`Matrix.PosSemidef`),
  matching how these operators are used throughout Section 4 and Appendix A.

### 2. Sub-Unit Shift Required for Nullspace Characterization in Lemma 2

- **Compiled location**: `main_stripped.tex:18749-18762` (Appendix A.1, Lemma 2, )
  and proof lines `18763-18847`.
- **Discrepancy**: Lemma 2 splits $\mathbf{A} = \mathcal{A} + \mathbf{A}_{rr}^{(\psi_{\min})} +
  \mathbf{A}_{ss}^{(\psi_{\min})}$ using the full pointwise minimum eigenvalue $\psi_{\min}$ and
  claims $\mathrm{null}(\mathcal{A}) = \mathrm{span}\{\mathbf{1}\}$. On any grid where
  $c_{rr} = c_{ss}$ and $c_{rs} = 0$ at some node, $c_{rr} - \psi_{\min} = c_{ss} - \psi_{\min} = 0$,
  so the block matrix in `eqn:umathcalAu` vanishes and cannot control derivatives $(u_r, u_s)$.
- **Compiling counterexample** (`ExamplesAndCounterexamples.lean`):
  - `lemma2_literal_nullspace_counterexample`: on `Fin 3 × Fin 3` with the 2nd-order
    Strand–Mattsson operators and isotropic unit diffusivity $c_{rr} = c_{ss} = 1$, $c_{rs} = 0$,
    `IsEllipticGridCoeff` holds, `gridPsiMin` equals $1$, `shiftedVolumeMatrix` is identically $0$,
    and the non-constant mode `u (j, i) = i` satisfies `shiftedVolumeMatrix ... *ᵥ u = 0`.
- **Sharp repair**: Peel $\delta = \theta \, \psi_{\min}$ for any $\theta \in (0, 1)$, so every
  pointwise shifted tensor $C - \theta \psi_{\min} I \succeq (1 - \theta)\psi_{\min} I \succ 0$.
  This is proved in `lemma_split_theta_psiMin` (`LocalProblem.lean`) with exact nullspace
  $\mathrm{span}\{\mathbf{1}\}$, and `exists_theta_tauLowerBound_lt` (`LocalPosDef.lean`) shows
  that every strict penalty condition $\tau_{k,m}^* < \tau_k^m$ in `eqn:tau` persists under some
  $\theta \in (0, 1)$, leaving Theorem 1's explicit penalty thresholds unchanged.

### 3. Additional Hypotheses Needed for Global Positive Definiteness (Theorem 3 & Corollary 2)

- **Compiled location**: `main_stripped.tex:2023-2049` (Section 4.2, ,
  ) and proof lines `19309-19541` (Appendix A.3).
- **Discrepancies**:
  - **(a) Insufficient literal hypothesis on local penalties**: Theorem 3 literally requires only that
    the penalty matrices $\tau_{k,B}$ be sufficiently large that each local matrix $\tilde{\mathbf{M}}_B$
    is positive definite. However, $\tilde{\mathbf{M}}_B \succ 0$ can hold while an interface penalty
    is too small to control the $-\bar{\mathbf{F}} \bar{\mathbf{D}}^{-1} \bar{\mathbf{F}}^T$ coupling
    subtraction (unlike Appendix A.3's proof, which uses the per-block borrowing inequalities from the
    proof of Theorem 1).
  - **(b) Connected-component Dirichlet boundary reachability**: Theorem 3 and Corollary 2 omit
    boundary conditions from their statements, and Appendix A.3 (`main_stripped.tex:19485-19489`)
    states that positive definiteness follows as long as *some* face of the mesh has a Dirichlet
    boundary condition. On a multi-block mesh with an all-Neumann connected component (or a pure-Neumann
    two-block mesh), each block incident to an interface still has $\tilde{\mathbf{M}}_B \succ 0$ by
    Theorem 2, yet the global constant vector over that component remains in the nullspace.
- **Compiling counterexamples** (`ExamplesAndCounterexamples.lean`):
  - `thm3_literal_localPosDef_counterexample`: two `Fin 3 × Fin 3` Strand–Mattsson blocks with unit
    isotropic diffusivity coupled at `(0, 1) ↔ (1, 0)`, outer Dirichlet boundaries (`HasDirichletReachable`),
    $\tau = 100$ on outer faces and $\tau = 1 / 10$ on the interface. Each $\tilde{\mathbf{M}}_B$ is
    strictly positive definite (explicit positive diagonals) and $\bar{\mathbf{D}}, \bar{\mathbf{M}}$
    are `PosDef`, yet `v ⬝ᵥ (globalSchurD *ᵥ v) = -32 < 0` at `v = (e_{(1,1)}, e_{(1,1)})`, so
    `globalSchurD`, `globalMonolithicMatrix`, and `globalSchurM` all fail to be `PosDef`.
  - `thm3_pureNeumann_counterexample`: the same two-block topology with curvilinear diffusivity
    (`curvCRR`, `curvCSS`, `curvCRS`), $\tau = 250 > \tau_{k,m}^*$ everywhere, and all six exterior
    faces Neumann. Every local matrix $\tilde{\mathbf{M}}_B$ and $\bar{\mathbf{M}}$ are `PosDef`
    (by Theorem 2), yet the global constant vector `fun _ ↦ 1` lies in `ker (globalSchurD)`, so
    `globalSchurD`, `globalMonolithicMatrix`, and `globalSchurM` fail to be `PosDef`.
- **Sharp repair**: State `globalSchurD_posDef`, `globalMonolithicMatrix_posDef`, and
  `globalSchurM_posDef` (`GlobalProblem.lean`) under the paper's actual proof hypotheses: strict
  per-block penalty thresholds `tauLowerBound < τ b k m` on every block and component-wise Dirichlet
  reachability `mesh.HasDirichletReachable`. Without `HasDirichletReachable`, `globalSchurD_posSemidef`
  holds unconditionally under `tauLowerBound < τ b k m`.

### 4. Missing Sum Denominator in the Appendix A.3 Eigenvalue Formula

- **Compiled location**: `main_stripped.tex:19474-19480` (Appendix A.3, Proof of Theorem 3,
  eigenvalues of $\mathbb{T}^j$) and typographical index in lines `19423`, `19464`.
- **Discrepancy**: The non-zero eigenvalue of the $2 \times 2$ interface coupling matrix
  $\mathbb{T}^j = (\tau_+ + \tau_-)^{-1} \begin{bmatrix} \tau_- / \tau_+ & -1 \\ -1 & \tau_+ / \tau_-
  \end{bmatrix}$ is printed as $\mu_2 = \frac{\tau_+^2 + \tau_-^2}{\tau_+ \tau_-}$, omitting the
  factor $(\tau_+ + \tau_-)$ in the denominator (and lines `19423`/`19464` print $\tau_{f,B^-} +
  \tau_{f,B^-}$ instead of $\tau_{f,B^+} + \tau_{f,B^-}$ in the bottom-right entry). Because
  $\tau_+ + \tau_- > 0$, positive semidefiniteness of $\mathbb{T}^j$ still holds.
- **Compiling counterexample** (`ExamplesAndCounterexamples.lean`):
  - `appendix_A3_eigval_formula_counterexample`: at $\tau_+ = \tau_- = 1$, the printed formula gives
    $2$, for which `(interfaceCoupling2x2 1 1 - 2 • 1).det ≠ 0`, whereas the corrected eigenvalue
    formula $(\tau_+^2 + \tau_-^2) / (\tau_+ \tau_- (\tau_+ + \tau_-)) = 1$ satisfies
    `det_interfaceCoupling2x2_sub_second_eig` (`GlobalProblem.lean`).
