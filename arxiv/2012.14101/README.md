# Partial $\mathcal{PT}$ Symmetry as Weighted Composition Conjugation in RKHS

Formalization in Lean 4 (`v4.36.0`, `module` system) of Arindam Chakraborty's paper on
partial $\mathcal{PT}$ ($\partial_{\mathcal{PT}}$) symmetry via weighted composition conjugations
in reproducing kernel Hilbert spaces and its application to a non-Hermitian two-mode
Bose–Hubbard Hamiltonian on Segal–Bargmann / Fock space.

## Source & Attribution

- **Title**: *Understanding Partial PT symmetry as weighted composition conjugation in Reproducing Kernel Hilbert Space :An application to non-hermitian Bose-Hubbard type Hamiltonian in Fock space*
- **Author(s)**: Arindam Chakraborty
- **Copyright**: Copyright © 2020 Arindam Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.14101 (`arXiv:2012.14101v1`, submitted 2020-12-28); published in *International Journal of Theoretical Physics*, DOI: https://doi.org/10.1007/s10773-021-04946-2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, remarks, and numerical
benchmarks in Sections 1–3 of `hilbert_romp.tex` (`arXiv:2012.14101v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no
additional axioms. Section 4 (*Conclusion*) is non-mathematical summary prose.

## Canonical Mathematical Foundations

The formalization builds directly on upstream Lean 4 carriers for Segal–Bargmann / Fock spaces,
reproducing kernel Hilbert spaces, multivariate complex partial differentiation, and tridiagonal
determinants:

- `Mathlib.Analysis.InnerProductSpace.Reproducing` (`RKHS`, `RKHS.kerFun`)
- `PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock` (`Complex.BargmannFockSpace`,
  `Complex.gaussianPlanarDensity`, `Complex.gaussianPlanarMeasure`, `Complex.fockMonomialBasis`)
- `PaperLib.Analysis.FockSpace.ProductFock` (`Complex.MultiBargmannFockSpace`,
  `Complex.gaussianPiMeasure`, `Complex.multiFockMonomial`, `Complex.multiFockMonomialBasis`)
- `PaperLib.Analysis.FockSpace.MultiPartialDeriv` (`Complex.multiPartialDeriv`)
- `TauCeti.Analysis.Complex.PartialDeriv` (`TauCeti.partialDeriv`)
- `PaperLib.LinearAlgebra.Determinant.UpperHessenberg` (`Matrix.tridiagonalMatrix`,
  `Matrix.det_tridiagonalMatrix_eq_of_threeTerm`)
- `Mathlib.LinearAlgebra.Eigenspace.Basic`, `Mathlib.LinearAlgebra.Eigenspace.Charpoly`,
  `Mathlib.Topology.Order.IntermediateValue`, `Mathlib.Analysis.Complex.Polynomial.Basic`

## Section-to-Module Mapping

| Source Section (`hilbert_romp.tex`) | Content Formalized | Lean Module |
|:--- |:--- |:--- |
| Section 1, Def. 1 & eq. (1); Section 2, Def. 3 & eq. (11) | Separable RKHS structure on $\mathcal{F}^2(\mathbb{C})$ and $\mathcal{F}^2(\mathbb{C}^n)$; derivative reproducing kernels $K_\zeta^{[m]}$ and density of point kernels | [`FockDerivativeKernel.lean`](Papers/arxiv_2012_14101/FockDerivativeKernel.lean) |
| Section 1, Def. 2 & eqs. (2)–(8) | Exact 1D weighted composition conjugation characterization `IsWeightedCompConjParam`, $\mathcal{PT}$ / $\mathcal{T}$ cases, multivariate unit-weight, partial $\mathcal{PT}$ ($\mathcal{C}_n^{(j)}$), global $\mathcal{PT}$ ($\mathcal{C}_n$), and separation witness | [`WeightedCompositionConjugation.lean`](Papers/arxiv_2012_14101/WeightedCompositionConjugation.lean) |
| Section 3, Thm. 1 & eqs. (18), (19), (23) | Three-term recursion polynomials $P_n(\lambda)$, characteristic polynomial factorization, candidate eigenvectors, and one-dimensional eigenspace characterization | [`TridiagonalRecursion.lean`](Papers/arxiv_2012_14101/TridiagonalRecursion.lean) |
| Section 2, eqs. (9)–(10), CCRs, Props. 1–3 | Boson creation/annihilation/number operators and CCRs, $[H, N] = 0$, formal adjoint $H^\star \neq H$ on derivative kernels, $\mathcal{C}_2 H^\star \mathcal{C}_2 = H$, $\mathcal{C}_2^{(j)} H \mathcal{C}_2^{(j)} = H$, and $\mathcal{C}_2 H \mathcal{C}_2 \neq H$ | [`BoseHubbardOperators.lean`](Papers/arxiv_2012_14101/BoseHubbardOperators.lean) |
| Section 3 & 3.1, eq. (17), Case-I, Case-II, Remarks I–II | Homogeneous degree-$m$ subspace $V_m$, tridiagonal matrix representation, spectral transfer, Case-I ($m = 2s$) & Case-II ($m = 2s-1$) real-eigenvalue symmetry, absence of global $\mathcal{PT}$ symmetry, symmetry breaking for $\mathrm{Im}(\mu) \neq 0$, and both $m = 2$ numerical benchmarks | [`BoseHubbardSymmetry.lean`](Papers/arxiv_2012_14101/BoseHubbardSymmetry.lean) |
| Umbrella export | Re-exports all paper modules under `Papers.arxiv_2012_14101` | [`../arxiv_2012_14101.lean`](Papers/arxiv_2012_14101/) |

## Formalization Notes

To make all implicit non-Hermiticity and algebraic hypotheses machine-checkable in Lean, the
formalization makes the following side conditions explicit and resolves a few minor typographical
slips in `hilbert_romp.tex` (`arXiv:2012.14101v1`):

- **Explicit non-Hermiticity hypothesis ($\gamma \neq 0$)**: Throughout Sections 2–3 the source
  considers the non-Hermitian regime with purely imaginary tunneling $\epsilon = i\gamma$
  ($\gamma, \alpha \in \mathbb{R}$), leaving $\gamma \neq 0$ implicit. At $\gamma = 0$ the
  Hamiltonian is Hermitian and diagonal in the monomial basis, so $H^\star = H$ and
  $\mathcal{C}_2 H \mathcal{C}_2 = H$. Accordingly, the formalization adds the explicit guard
  $\gamma \neq 0$ to four results while keeping all positive identities valid for arbitrary real
  $\gamma, \alpha$:
  1. *Proposition 1 ($H^\star \neq H$)*: `boseHubbardAdjointKernel_ne_boseHubbardKernel` and
     `boseHubbardAdjointOp_ne_boseHubbardOp` require $\gamma \neq 0$; the kernel adjoint identities
     hold for all real $\gamma, \alpha$.
  2. *Proposition 3 ($\mathcal{C}_2 H \mathcal{C}_2 \neq H$)*:
     `globalPTConjugation_boseHubbardOp_fockDerivKernel_ne` and
     `globalPTConjFun_boseHubbardOp_ne` require $\gamma \neq 0$; partial $\mathcal{PT}$ invariance
     $\mathcal{C}_2^{(j)} H \mathcal{C}_2^{(j)} = H$ holds for all real $\gamma, \alpha$.
  3. *Section 3.1 spectral specialization of Theorem 1 to eq. (17)*:
     `hasEigenvalue_boseHubbardHomogEnd_iff` and `hasEigenvector_boseHubbardEigenstate_iff`
     require $\gamma \neq 0$ so that the superdiagonal entries $d_k = i(k+1)\gamma$ of eq. (17)
     are nonzero (and Theorem 1 makes explicit $0 < l$ for the eigenvector claim and $d_i \neq 0$
     for all $i < l$, including the trailing recursion divisor $d_{l-1}$).
  4. *Section 3.1 Remark-I (even degree $m = 2s$)*:
     `not_isGlobalPTSymmetric_boseHubbardEigenstate_even` requires $\gamma \neq 0$ (together with
     $1 \le s$ and the eigenvalue root condition), since at $\gamma = 0$ even-degree eigenstates
     can be globally $\mathcal{PT}$-symmetric; the odd-degree case $m = 2s - 1$ ($s \ge 1$) holds
     without $\gamma \neq 0$.
- **Minor typographical slips in `hilbert_romp.tex`**:
  - *Eq. (11)*: the reproducing kernel subscript is printed as $K^{[m_j]}_{\{\zeta_1\}}$ where
    $K^{[m_j]}_{\{\zeta_j\}}$ is intended.
  - *Proof of Proposition 3 (line 136, before eq. (15))*: the display sentence prints
    $\mathcal{C}_2^{(1)} u_1 \partial_{u_1} \mathcal{C}_2^{(j)}$ where $\mathcal{C}_2^{(1)}$ is
    intended on both sides (as used in eq. (15)).
  - *Eq. (19)*: the three-term recurrence prints $P_n(x)$ where $P_n(\lambda)$ is intended.
  - *Eq. (22)*: the step $v_1 = \frac{1}{d_0}(\lambda - b_0)P_0(\lambda)v_0 = P_1(\lambda)$ omits
    the factor $v_0$ on the right-hand side (restored in eq. (23), $v_n = P_n(\lambda)v_0$).
  - *Eq. (29)*: the third term of $\psi^{(II)}_{2s-1}(\zeta_1, \zeta_2)$ is printed as
    $B_2 \zeta_1^{2s-3}\zeta_2^3$ where the homogeneous degree-$(2s-1)$ term
    $B_2 \zeta_1^{2s-3}\zeta_2^2$ is intended.

## Verification

Build and check axioms for the entire formalization:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2012_14101
```
