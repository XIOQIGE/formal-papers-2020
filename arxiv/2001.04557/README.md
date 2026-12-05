# Formalization of `arXiv:2001.04557v2` (Drake & Wright, 2020)

Lean 4 (`v4.36.0`, `module` system) formalization of Kathryn P. Drake and Grady B. Wright,
*"A stable algorithm for divergence-free radial basis functions in the flat limit"*
(`arXiv:2001.04557v2`, DOI `10.1016/j.jcp.2020.109595`), located in `Papers/arxiv_2001_04557/` under
`namespace Papers.arxiv_2001_04557`.

## Formalization Scope

Every definition, lemma, and theorem across all 15 modules compiles with zero `sorry`s using
**only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero open-conjecture axioms.

* **Formalized mathematical content (Sections 2–5)**:
  * **Surface calculus and tangent frames (Section 2.1, Section 2.2, Section 4)**: Extrinsic
    surface-curl operator $\mathbf{L}_{\mathbf{x}} = Q(\mathbf{x})\nabla_{\mathbf{x}}$, duality
    with `scalarTangentialGrad`, exact pointwise surface divergence-freeness on $\mathbb{S}^2$,
    stream-function uniqueness up to a constant along great-circle arcs, orthonormal tangent frames
    $(\mathbf{y}, \mathbf{a}, \mathbf{b})$ and explicit meridional/zonal frames across the poles,
    and the concrete Eq. (28) benchmark stream function and velocity field (`T42` node count $924$).
  * **Scalar and vector spherical harmonics (Sections 2.3–2.4)**: Smooth Cartesian real spherical
    harmonics $Y_\mu^\nu$, open-hemisphere `Real.arctan` formulas, homogeneous harmonic polynomial
    lift and $-\mu(\mu+1)$ Laplace–Beltrami eigenvalues, halved-order addition theorem, unit
    $L^2(\mathbb{S}^2)$ Hilbert basis `unitCartesianRealHarmonic`, divergence-free VSH
    $\mathbf{w}_\mu^\nu = \mathbf{L}_{\mathbf{x}} Y_\mu^\nu$, unit Hilbert basis `unitDivFreeVSH`,
    frame-invariant nodal unisolvence ($2n = \mu_0(\mu_0+2)$), unique smooth VSH interpolant
    `vshInterpolant`, and an explicit 4-node $\mu_0 = 2$ unisolvent witness on $\mathbb{S}^2$.
  * **Radial kernels, Mercer expansions, and definiteness (Sections 2.2 & 2.4)**: Table 1 kernels
    (MQ, IMQ, IQ, GA), global joint $C^\infty$ smoothness across $x = y$, uniform geometric and
    factorial modal decay bounds, arbitrary polynomial-moment summability, removable singularity of
    GA coefficients at $\varepsilon = 0$, exact scalar and vector spherical harmonic Mercer
    expansions (Eqs. (13) and (14)), RBF-Direct matrix $A$ and global stream function, strict
    positive definiteness for IMQ/IQ/GA, and strict negative definiteness / counterexample for MQ.
  * **Vector RBF-QR algorithm and flat-limit convergence (Sections 3–4)**: Tangential kernel
    $\widetilde{\Phi}_{\mathrm{div}}$, kernel shift array $\widetilde{P}_{\mathrm{div}}(\mathbf{x})$,
    uniform truncation error of $B E Y$, block QR basis equivalence, $(\varepsilon, c)$-independent QR
    factorization (Remark 3.1), split-degree $\varepsilon^0 = 1$ stability (Remark 3.2), uniform
    $\mathcal{O}(\varepsilon^2)$ collocation perturbation and neighborhood invertibility around
    $\varepsilon = 0$, exact surface divergence-freeness and nodal interpolation, and uniform
    $\mathcal{O}(\varepsilon^2)$ convergence on $\mathbb{S}^2$ of both `vectorRbfQrInterpolant`
    (to `vshInterpolant`) and `vectorRbfQrStreamFunction` (modulo a constant) for general Mercer
    kernels and for MQ, IMQ, IQ, and GA.
  * **Surface curl-free kernel (Section 5)**: Defines `RadialBasis.curlFreeRbfKernel`
    ($\Phi_{\mathrm{curl}}$), its symmetry, and its normal/tangency identities; Section 5 leaves
    the curl-free RBF-QR implementation as future work.
* **Non-theorem experimental material**: The empirical conditioning curves, error tables, timing
  comparisons, and Spherepts/MATLAB numerical plots in Section 4 are non-theorem numerical
  illustrations and are not executed inside Lean.
* **Formalization notes**: Three repairable mathematical discrepancies in `arXiv:2001.04557v2` (Eqs.
  (8)–(9) scalar SH normalization, line 512 / Eq. (11) divergence-free VSH normalization, and
  Section 2.2 MQ matrix sign under Eq. (2) + Table 1) are formally witnessed with counterexamples
  and proved in repaired form; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | File | Key Content |
| :--- | :--- | :--- |
| Surface calculus & frames | [`SurfaceOperators.lean`](Papers/arxiv_2001_04557/SurfaceOperators.lean) | `surfaceCurl`, stream-function uniqueness, tangent frames, Eq. (28) field |
| Scalar harmonics | [`ScalarSphericalHarmonics.lean`](Papers/arxiv_2001_04557/ScalarSphericalHarmonics.lean) | `cartesianRealHarmonic`, Eq. (8) polar/`arctan`, harmonic lift, $-\mu(\mu+1)$ |
| Scalar $L^2(\mathbb{S}^2)$ | [`ScalarSphericalHarmonicsL2.lean`](Papers/arxiv_2001_04557/ScalarSphericalHarmonicsL2.lean) | `halvedOrderWeight`, addition theorem, Eq. (9) witness, `unitCartesianRealHarmonic` |
| Radial profiles | [`RadialKernelProfiles.lean`](Papers/arxiv_2001_04557/RadialKernelProfiles.lean) | Table 1 profiles/coeffs (MQ/IMQ/IQ/GA), $C^\infty$ smoothness, GA $\varepsilon \to 0^+$ |
| Modal decay | [`RadialKernelDecay.lean`](Papers/arxiv_2001_04557/RadialKernelDecay.lean) | Funk–Hecke bridge, geometric/factorial decay, arbitrary-moment summability |
| Scalar Mercer series | [`RadialKernelMercer.lean`](Papers/arxiv_2001_04557/RadialKernelMercer.lean) | Exact Legendre & spherical harmonic Mercer `HasSum` expansions (Eq. (13)) |
| Matrix factorizations | [`MatrixFactorization.lean`](Papers/arxiv_2001_04557/MatrixFactorization.lean) | VSH mode indexing, $\widetilde{E}$ Hadamard cancellation, block QR, Remarks 3.1–3.2 |
| Divergence-free VSH | [`VectorSphericalHarmonics.lean`](Papers/arxiv_2001_04557/VectorSphericalHarmonics.lean) | `divFreeVSH`, angular-momentum identities, Eq. (11) witness, `unitDivFreeVSH` |
| VSH unisolvence | [`VectorSphericalHarmonicsUnisolvence.lean`](Papers/arxiv_2001_04557/VectorSphericalHarmonicsUnisolvence.lean) | Meridional/zonal $Y$ and $V_{\mu_0}$, `IsDivFreeVSHUnisolvent`, 4-node witness |
| Divergence-free kernel | [`DivFreeKernel.lean`](Papers/arxiv_2001_04557/DivFreeKernel.lean) | `divFreeRbfKernel` (Eq. (2)), column stream function (Eq. (7)), `curlFreeRbfKernel` |
| RBF-Direct system | [`DivFreeDirectSystem.lean`](Papers/arxiv_2001_04557/DivFreeDirectSystem.lean) | `divFreeRbfInterpolant`, `rbfDirectMatrix` (Eq. (5)), `rbfStreamFunction` |
| Sphere IBP & $L^2_{\mathrm{div}}$ | [`DivFreeSphereIBP.lean`](Papers/arxiv_2001_04557/DivFreeSphereIBP.lean) | Rotational IBP on $\mathbb{S}^2$, column spectral pairing, `divFreeL2Subspace` |
| Vector Mercer & $A$ | [`DivFreeKernelMercer.lean`](Papers/arxiv_2001_04557/DivFreeKernelMercer.lean) | Eq. (14) VSH Mercer series, `PosDef` for IMQ/IQ/GA, MQ `NegDef` & witness |
| Vector RBF-QR basis | [`VectorRbfQr.lean`](Papers/arxiv_2001_04557/VectorRbfQr.lean) | $\widetilde{\Phi}_{\mathrm{div}}$, $B E Y$ truncation, QR basis & $\mathcal{O}(\varepsilon^2)$ VSH proximity |
| QR interpolant & limit | [`VectorRbfQrInterpolant.lean`](Papers/arxiv_2001_04557/VectorRbfQrInterpolant.lean) | Neighborhood invertibility, `vectorRbfQrInterpolant`, $\mathcal{O}(\varepsilon^2)$ flat limit |

## Source & Attribution

- **Title**: *A stable algorithm for divergence-free radial basis functions in the flat limit*
- **Author(s)**: Kathryn P. Drake, Grady B. Wright
- **Copyright**: Copyright © 2020 Kathryn P. Drake, Grady B. Wright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.04557 (`arXiv:2001.04557v2`); DOI: https://doi.org/10.1016/j.jcp.2020.109595
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records mathematical discrepancies identified during the formalization of Kathryn P.
Drake and Grady B. Wright, *"A stable algorithm for divergence-free radial basis functions in the
flat limit"* (`vector_rbf_qr_short_arxiv.tex`, `arXiv:2001.04557v2`).
All three mathematical discrepancies below are repairable, and both explicit refutations on
canonical carriers and the corresponding repaired theorems are formalized under standard Lean axioms.

### Mathematical Discrepancies and Formalized Repairs

### 1. Scalar Real Spherical Harmonic Normalization (Section 2.3, Eqs. (8)–(9))

* **Source location**: Section 2.3, Eqs. (8)–(9) (`vector_rbf_qr_short_arxiv.tex:490-501`,
  `arXiv:2001.04557v2`).
* **Discrepancy**: Eq. (8) defines the real scalar spherical harmonics $Y_\mu^\nu$ for
  $-\mu \le \nu \le \mu$ with prefactor
  $\sqrt{\frac{2\mu + 1}{4\pi} \frac{(\mu - |\nu|)!}{(\mu + |\nu|)!}}$ without the $\sqrt{2}$
  factor when $\nu \ne 0$ (matching the Fornberg–Piret 2007 convention used with the halved-order
  sum $\sideset{}{'}\sum$ in Eq. (13)). Eq. (9) then asserts the unweighted $L^2(\mathbb{S}^2)$
  expansion $f = \sum_{\mu=0}^\infty \sum_{\nu=-\mu}^\mu \langle f, Y_\mu^\nu \rangle Y_\mu^\nu$
  as if the functions in Eq. (8) had unit $L^2(\mathbb{S}^2)$ norm. Under the standard surface
  measure on $\mathbb{S}^2$, modes with $\nu \ne 0$ have squared $L^2(\mathbb{S}^2)$ norm $1/2$
  rather than $1$.
* **Formalized witness**:
  * `Papers.arxiv_2001_04557.SphericalHarmonic.integral_toSphere_cartesianRealHarmonic_one_one_sq`
    and `..._one_one_sq_ne_one` (`Papers/arxiv_2001_04557/ScalarSphericalHarmonicsL2.lean`) prove
    $\int_{\mathbb{S}^2} (Y_1^1)^2\,dS = 1/2 \ne 1$.
  * `Papers.arxiv_2001_04557.SphericalHarmonic.tsum_unweighted_cartesianRealHarmonic_one_one_ne_self`
    proves that the unweighted Eq. (9) expansion applied to $Y_1^1$ evaluates at
    $(1, 0, 0) \in \mathbb{S}^2$ to $\frac{1}{2} Y_1^1(1, 0, 0) \ne Y_1^1(1, 0, 0)$.
* **Repair**: Rescaling nonzero-order modes ($\nu \ne 0$) by $\sqrt{2}$ defines
  `Papers.arxiv_2001_04557.SphericalHarmonic.unitCartesianRealHarmonic`, which satisfies exact
  unit $L^2(\mathbb{S}^2)$ orthonormality (`integral_toSphere_unitCartesianRealHarmonic_mul`),
  yields the Hilbert basis `unitCartesianRealHarmonicHilbertBasis`, and makes Eq. (9) hold verbatim
  (`hasSum_degree_unitCartesianRealHarmonicLp`). Meanwhile, Eq. (13) holds verbatim for the unscaled
  `cartesianRealHarmonic` paired with `halvedOrderWeight`
  (`sum_halvedOrderWeight_cartesianRealHarmonic_mul`).

### 2. Divergence-Free Vector Spherical Harmonic Normalization and Eq. (11) Typo (Section 2.3)

* **Source location**: Section 2.3, `vector_rbf_qr_short_arxiv.tex:512` and Eq. (11)
  (`vector_rbf_qr_short_arxiv.tex:524`, `arXiv:2001.04557v2`).
* **Discrepancy**: Line 512 scales the normalized divergence-free vector spherical harmonic by
  $\frac{1}{\mu(\mu + 1)} \mathbf{L}_{\mathbf{x}} Y_\mu^\nu$ instead of
  $\frac{1}{\sqrt{\mu(\mu + 1)}} \mathbf{L}_{\mathbf{x}} Y_\mu^\nu$ (while also inheriting
  Eq. (8)'s omission of $\sqrt{2}$ for $\nu \ne 0$). Since
  $\int_{\mathbb{S}^2} \|\mathbf{L}_{\mathbf{x}} Y_\mu^\nu\|^2\,dS = \mu(\mu+1) \int_{\mathbb{S}^2} (Y_\mu^\nu)^2\,dS$,
  the vector $\overline{\mathbf{w}}_\mu^0$ defined on line 512 has squared $L^2(\mathbb{S}^2)$ norm
  $1/(\mu(\mu+1)) \ne 1$ (and for $\nu \ne 0$ an additional factor of $1/2$). In addition, Eq. (11)
  prints $\mathbf{f(\vx)}^\mathrm{T}$ where $\mathbf{u}(\mathbf{x})^\mathrm{T}$ is meant.
* **Formalized witness**:
  * `Papers.arxiv_2001_04557.SphericalHarmonic.paperNormalizedDivFreeVSH` and
    `...integral_toSphere_dotProduct_paperNormalizedDivFreeVSH_zero`
    (`Papers/arxiv_2001_04557/VectorSphericalHarmonics.lean`) prove squared norm
    $1/(\mu(\mu + 1))$ for all $\mu \ge 1$.
  * `...integral_toSphere_dotProduct_paperNormalizedDivFreeVSH_one_zero_ne_one` proves squared norm
    $1/2 \ne 1$ at $\mu = 1, \nu = 0$.
  * `...tsum_paperNormalizedDivFreeVSH_one_zero_ne_self` proves that the Eq. (11) expansion applied
    to $\overline{\mathbf{w}}_1^0$ evaluates at $(1, 0, 0) \in \mathbb{S}^2$ to
    $\frac{1}{2}\overline{\mathbf{w}}_1^0(1, 0, 0) \ne \overline{\mathbf{w}}_1^0(1, 0, 0)$.
* **Repair**: Dividing `unitCartesianRealHarmonic` by $\sqrt{\mu(\mu + 1)}$ (`Papers.arxiv_2001_04557.SphericalHarmonic.unitDivFreeVSH`) restores exact $L^2(\mathbb{S}^2; \mathbb{R}^3)$ orthonormality
  (`integral_toSphere_dotProduct_divFreeVSH`, `divFreeVSHHilbertBasis`) and exact completeness in
  Eq. (11) (`hasSum_unitDivFreeVSHLp`). Notice also that the Mercer expansion in Eq. (14)
  (`hasSum_divFreeRbfKernel_mulVec_vsh`) uses unnormalized $\mathbf{w}_\mu^\nu = \mathbf{L}_{\mathbf{x}} Y_\mu^\nu$
  together with `halvedOrderWeight`.

### 3. Sign of the Multiquadric RBF-Direct Interpolation Matrix $A$ (Section 2.2 and Table 1)

* **Source location**: Section 2.2 (`vector_rbf_qr_short_arxiv.tex:239`) and Table 1
  (`vector_rbf_qr_short_arxiv.tex:565-576`, `arXiv:2001.04557v2`).
* **Discrepancy**: Line 239 asserts that the $2n \times 2n$ RBF-Direct matrix $A$ in Eq. (5) is
  positive definite for all radial kernels in Table 1. Under Eq. (2)
  ($\Phi_{\mathrm{div}}(\mathbf{x}, \mathbf{y}) = Q(\mathbf{x}) \nabla_{\mathbf{x}} \nabla_{\mathbf{x}}^\mathrm{T} \phi(\|\mathbf{x} - \mathbf{y}\|) Q(\mathbf{y})$)
  and Table 1's multiquadric profile $\phi_{\mathrm{MQ}}(r) = (1 + (\varepsilon r)^2)^{1/2}$, all
  active spherical Mercer coefficients $c_{\mu,\varepsilon}^{\mathrm{MQ}}$ for $\mu \ge 1$ are
  strictly negative (`mqSphericalCoeff_neg_of_one_le`, while the positive $\mu = 0$ mode is
  annihilated by $\mathbf{L}_{\mathbf{x}}$). Consequently, every diagonal entry of $A_{\mathrm{MQ}}$
  equals $-\varepsilon^2$, so for $\varepsilon \ne 0$ the matrix $A_{\mathrm{MQ}}$ is strictly
  negative definite rather than positive definite.
* **Formalized witness**:
  * `Papers.arxiv_2001_04557.RadialBasis.rbfDirectMatrix_mq_zero_zero_eq`
    (`Papers/arxiv_2001_04557/DivFreeKernelMercer.lean`) proves that every single-node diagonal
    entry equals $-(\varepsilon^2)$.
  * `Papers.arxiv_2001_04557.RadialBasis.not_posSemidef_rbfDirectMatrix_mq` exhibits an explicit
    $1$-node frame witness on $\mathbb{S}^2$ refuting both `PosSemidef` and `PosDef` for every
    $\varepsilon \ne 0$, and `...not_posDef_rbfDirectMatrix_mq` refutes `PosDef` for every single
    node `p₀ : S2` and orthonormal tangent frame when $\varepsilon \ne 0$.
* **Repair**: `Papers.arxiv_2001_04557.RadialBasis.neg_posDef_rbfDirectMatrix_mq` proves that
  $-A_{\mathrm{MQ}}$ is strictly positive definite (so $A_{\mathrm{MQ}}$ is strictly negative
  definite and invertible) for all distinct nodes, orthonormal tangent frames, and $\varepsilon \ne 0$
  (with global negative semidefiniteness `neg_posSemidef_rbfDirectMatrix_mq`). Positive definiteness
  of $A$ is restored by negating $\phi_{\mathrm{MQ}}$ (i.e., taking
  $\phi_{\mathrm{MQ}}(r) = -(1 + (\varepsilon r)^2)^{1/2}$, or equivalently solving $-A c = u$).
  By contrast, the IMQ, IQ, and GA matrices are proved strictly positive definite directly as written
  (`posDef_rbfDirectMatrix_imq`, `posDef_rbfDirectMatrix_iq`, `posDef_rbfDirectMatrix_ga`).

### Minor Typographic and Notational Notes

The following minor typographical items in `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`) do
not affect the downstream mathematical arguments when read with standard conventions:

* **Section 2.2 (`vector_rbf_qr_short_arxiv.tex:239`)**: the cross-reference intended for Table 1
  cites the LaTeX label of Eq. (13) instead of Table 1.
* **Figure 1 caption (Section 2.2, `vector_rbf_qr_short_arxiv.tex:212`)**: labels both panels `(a)`.
* **Section 2.4, Table 1 caption (`vector_rbf_qr_short_arxiv.tex:575`)**: describes $I_{\mu+1/2}$
  as the "Bessel function of the second kind" instead of the modified Bessel function of the first
  kind (`Real.besselI`).
* **Section 3, Eq. (26) (`vector_rbf_qr_short_arxiv.tex:1071-1073`)**: omits the trailing $Y$
  matrix factor on the middle and right-hand expressions.
* **Section 4, Eq. (28) (`vector_rbf_qr_short_arxiv.tex:1249-1251`)**: prints $8(z + 0.21^2)$
  instead of $8(z + 0.21)^2$ in the final Gaussian exponent; formalized verbatim as written in
  `Papers.arxiv_2001_04557.RadialBasis.targetStreamFunction`
  (`Papers/arxiv_2001_04557/SurfaceOperators.lean`).
