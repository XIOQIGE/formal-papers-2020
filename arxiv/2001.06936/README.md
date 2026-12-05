# $L^p$-improving properties of certain singular measures on the Heisenberg group (`arXiv:2001.06936v2`)

This directory contains a Lean 4 formalization of every compiled definition, lemma, proposition,
theorem, corollary, and remark of Pablo Rocha, *"$L^p$-improving properties of certain singular
measures on the Heisenberg group"* (`arXiv:2001.06936v2`, `main.tex`).

All theorems and auxiliary results in this formalization are proved unconditionally **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or
external unproved pillars.

## Formalization Notes

The notes below record two mathematical discrepancies in the compiled LaTeX source
`main.tex` (Pablo Rocha, *"$L^p$-improving properties of certain
singular measures on the Heisenberg group"*, `arXiv:2001.06936v2`), together with compiling
counterexamples under all standing assumptions of the paper and the formalizations of the intended
amended statements.

### 1. Corollary 5 (`main.tex` L308): $L^p \to L^p$ Print Typo

- **Compiled claim (`main.tex` L307–L310)**:
  > If $\det(2A \pm J) \neq 0$, then the operator $T_{\mu_A}$ is bounded from $L^{p}(\mathbb{H}^{n})$
  > into $L^{p}(\mathbb{H}^{n})$ if and only if $p = \frac{2n+2}{2n+1}$ and $q = 2n+2$.
- **Note**: The target space $L^p(\mathbb{H}^n)$ repeats the source exponent $p$ in place of
  $q$ (as reflected immediately by the parameter $q = 2n + 2$ in the conclusion and by
  $\|T_{\mu_A} f\|_q \le c_{p,q}\|f\|_p$ in the proof at `L318`). Interpreted literally,
  $T_{\mu_A}$ is **never** $L^p(\mathbb{H}^n) \to L^p(\mathbb{H}^n)$ bounded for any $n \ge 1$, any
  $2n \times 2n$ real matrix $A$, and any $1 \le p \le \infty$, because parabolic dilations scale the
  $L^p \to L^p$ operator norm by $\delta^{2n} \to 0$ as $\delta \to 0^+$.
- **Compiling counterexample**:
  - General refutation: `Papers.arxiv_2001_06936.not_hasLpBoundedness_muA_self`
    ([`TypeSetCharacterization.lean`](Papers/arxiv_2001_06936/TypeSetCharacterization.lean)) proves
    `¬ HasLpBoundedness n (muA A) p p` for all `1 ≤ n`, all `A`, and all `1 ≤ p` (including `p = ⊤`).
  - Concrete non-degenerate instance: `Papers.arxiv_2001_06936.erratum1_counterexample_L2`
    exhibits `n = 1`, the curved symmetric matrix `A = I₂` (with `((2: ℝ) • I₂ + symplecticJ 1).det
    = 5 ≠ 0`), and `p = 2`, verifying all standing assumptions while disproving
    `HasLpBoundedness 1 (muA I₂) 2 2`.
- **Formalized statement**: `Papers.arxiv_2001_06936.hasLpBoundedness_muA_iff` formalizes the
  intended $L^p(\mathbb{H}^n) \to L^q(\mathbb{H}^n)$ equivalence for all $1 \le p, q \le \infty$:
  `HasLpBoundedness n (muA A) p q ↔ p = ENNReal.ofReal ((2n+2)/(2n+1)) ∧ q = ENNReal.ofReal (2n+2)`.

### 2. Remark 8 (`main.tex` L387–L391): Consecutive-Pair vs. Symplectic-Pair Coordinates ($n \ge 2$)

- **Compiled claim (`main.tex` L387–L391, cf. L108)**:
  > If $n \geq 2$ and $A$ also satisfies that $\varphi(y) = y^t A y = \sum_{j=1}^n \alpha_j |y_j|^2$
  > ($\alpha_j \in \mathbb{R}$ and $y_j \in \mathbb{R}^2$), then the type set of $\nu_0$ is the
  > closed triangle with vertices $(0,0)$, $(1,1)$ and $(\frac{2n+1}{2n+2}, \frac{1}{2n+2})$. This
  > result is independent of the value of $\det(2A \pm J)$ (see Theorem 1, pp. 102 in [G-R]).
- **Note**: The cited theorem of Godoy–Rocha (2013) uses a block-diagonal symplectic matrix
  pairing consecutive coordinates $(y_{2j-1}, y_{2j}) \in \mathbb{R}^2$, whereas `main.tex` Eq. (1)
  (`L71–L76`) defines
  $J = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$, which pairs $(y_j, y_{n+j})$ for
  $1 \le j \le n$. Under Eq. (1)'s $J$, interpreting $y = (y_1, \dots, y_n)$ with consecutive
  2-dimensional blocks $y_j = (y_{2j-1}, y_{2j})$ allows `det(2A ± J) = 0` when $n \ge 2$ and
  strictly shrinks the type set below the closed triangle.
- **Compiling counterexample**: For $n = 2$ with $\alpha_1 = 1/2$, $\alpha_2 = -1/2$, the diagonal
  matrix `consecutivePairMatrixTwo = diag(1/2, 1/2, -1/2, -1/2)` in
  [`PoolTwistedConv.lean`](Papers/arxiv_2001_06936/PoolTwistedConv.lean) satisfies symmetry and
  $\varphi(y) = \frac{1}{2}(y_0^2 + y_1^2) - \frac{1}{2}(y_2^2 + y_3^2)$
  (`quadForm_consecutivePairMatrixTwo`), yet:
  - `det(2 A_consec + J) = 0` (`det_two_smul_consecutivePairMatrixTwo_add_symplecticJ`);
  - for every smooth radial cut-off $\eta$, every `(z₁, z₂) ∈ typeSet 2 (nuGamma A_consec η 0)`
    satisfies `3 * z₁ - 2 ≤ 2 * z₂` (`typeSet_consecutivePairMatrixTwo_bound`);
  - `bestVertex 2 = (5/6, 1/6) ∉ typeSet 2 (nuGamma A_consec η 0)`
    (`bestVertex_notMem_typeSet_consecutivePairMatrixTwo`) and hence
    `typeSet 2 (nuGamma A_consec η 0) ≠ typeTriangle 2`
    (`typeSet_consecutivePairMatrixTwo_ne_typeTriangle`, bundled in
    `witness_erratum2_consecutivePair` together with non-empty interior).
- **Formalized statement**: Aligning the diagonal pairing with Eq. (1)'s symplectic blocks
  `symplecticPairDiagMatrix α` ($a_j = a_{n+j} = \alpha_j$, $\varphi(y) = \sum_{j=0}^{n-1} \alpha_j
  (y_j^2 + y_{n+j}^2)$) guarantees $\det(2 A_\alpha \pm J) = \prod_{j=0}^{n-1} (4\alpha_j^2 + 1)
  \ge 1 > 0$ (`det_two_smul_symplecticPairDiagMatrix_add_symplecticJ_pos`) and hence
  `typeSet n (nuGamma (symplecticPairDiagMatrix α) η 0) = typeTriangle n` for all $1 \le n$ and all
  $\alpha$ (`typeSet_nuZero_symplecticPairDiagMatrix`).

## Source & Attribution

- **Title**: *Lp-improving properties of certain singular measures on the Heisenberg group*
- **Author(s)**: Pablo Rocha
- **Copyright**: Copyright © 2020 Pablo Rocha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2001.06936v2 (`arXiv:2001.06936v2`); arXiv math.CA (2020; v2 updated 2021-06-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes the full mathematical content of `arXiv:2001.06936v2` (`main.tex`
  lines 1–444, containing 0 figures), including the $L^{(2n+2)/(2n+1)}(\mathbb{H}^n) \to
  L^{2n+2}(\mathbb{H}^n)$ convolution bound via Stein's analytic-family complex interpolation, the
  exact triangle characterization of $E_{\nu_0}$, the $L^p \to L^q$ scaling characterization, the
  dyadic fractional trapezoid characterization of $\mathrm{int}(E_{\nu_\gamma})$, Pool's universal
  $L^2$ twisted-convolution bound yielding non-empty interior of $E_{\nu_0}$ unconditionally for all
  $2n \times 2n$ matrices (Remark 7), and the diagonal/symplectic-pair analysis (Lemma 1 and Remark 8).
- **Statement notes**:
  - Two mathematical discrepancies in the compiled source (`L308` literal $L^p \to L^p$ print typo
    in Corollary 5, and `L387–L391` consecutive-pair vs. symplectic-pair coordinate convention in
    Remark 8 for $n \ge 2$) are documented with compiling counterexamples and amended statements in
    `## Formalization Notes`.
  - At `main.tex` `L285–L288`, the displayed vertical Fourier formula writes $e_{\lambda A}$ where
    right convolution against $(y, \varphi(y))^{-1} = (-y, -\varphi(y))$ produces $e_{-\lambda A}$;
    since $A$ is symmetric and $\det(2(-A) + J) = \det(2A - J) = \det(2A + J)$, the $L^2$ bound
    at `L292` is unaffected and formalized directly in `MainConvolutionBound.lean`.
  - At `main.tex` `L333`, Theorem 6 writes "contained in" instead of "contains" while reserving the
    possible exception $[D, D']$; `typeSet_nuGamma_subset_typeTrapezoid` and
    `typeTrapezoid_sdiff_segment_subset_typeSet_nuGamma` prove both inclusions, yielding
    $\mathrm{int}(E_{\nu_\gamma}) = \mathrm{int}(\mathrm{typeTrapezoid}\,n\,\gamma)$ as stated in
    `L156–L157`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2001_06936`:

| Module | Summary |
|:--- |:--- |
| [`HeisenbergGroup.lean`](Papers/arxiv_2001_06936/HeisenbergGroup.lean) | Symplectic matrix $J$, properties **a)–d)**, `HeisenbergGroup n`, Haar measure, and parabolic dilations. |
| [`SingularMeasures.lean`](Papers/arxiv_2001_06936/SingularMeasures.lean) | Quadratic forms $\varphi_A$, smooth radial cut-offs `IsCutoff`, dyadic annuli, graph measures `muA` and `nuGamma`. |
| [`RightConvolution.lean`](Papers/arxiv_2001_06936/RightConvolution.lean) | Right convolution `rightConv`, dilation equivariance, `HasLpBoundedness`, `IsLpImproving`, `typeSet`, measure monotonicity, diagonal $[0, 1]^2$ bounds. |
| [`GraphGeometry.lean`](Papers/arxiv_2001_06936/GraphGeometry.lean) | **Lemma 1** ($\det(A \pm J)$ for diagonal $A$) and **Proposition 2** (graph subgroup generation and surface-measure equivalence with `TauCeti` area formula). |
| [`TwistedConvolution.lean`](Papers/arxiv_2001_06936/TwistedConvolution.lean) | $\lambda$-twisted convolution, quadratic phase `quadExp`, Eq. (6) $L^2$ multiplier norm under $\det(2A \pm J) \ne 0$, vertical Fourier transform, and vertical Plancherel. |
| [`HomogeneousDistribution.lean`](Papers/arxiv_2001_06936/HomogeneousDistribution.lean) | Entire distribution family $I_z$ (`homDist`), $I_0 = \delta_0$, $\widehat{I_z} = \sqrt{2\pi} I_{1-z}$, vertical-strip Gamma bounds, and $U_z = \delta_{\mathbb{R}^{2n}} \otimes I_z$. |
| [`TypeSetConvexity.lean`](Papers/arxiv_2001_06936/TypeSetConvexity.lean) | `HasLpBoundWith`, compact simple-function reduction, quantitative Riesz–Thorin interpolation, convexity of $E_\mu$, and reflection/adjoint duality. |
| [`TypeSetNecessary.lean`](Papers/arxiv_2001_06936/TypeSetNecessary.lean) | Sheared-box volumes and necessary type-set inequalities Eqs. (4)–(5) (`snd_le_fst`, `steep_lower`, `gentle_lower`, `fractional_lower`). |
| [`TypeSetRegions.lean`](Papers/arxiv_2001_06936/TypeSetRegions.lean) | `bestVertex`, `typeTriangle`, `vertexD`, `vertexDPrime`, `typeTrapezoid`, half-plane characterizations, and upper inclusions $E_{\nu_0} \subseteq T$, $E_{\nu_\gamma} \subseteq \mathrm{Trap}$. |
| [`FractionalTypeSet.lean`](Papers/arxiv_2001_06936/FractionalTypeSet.lean) | Dyadic decomposition $\nu_\gamma = \sum_k \nu_{\gamma, k}$, countable subadditivity, dyadic Riesz–Thorin along $[D, (1, 1)]$, and trapezoid interior sandwich. |
| [`PoolTwistedConv.lean`](Papers/arxiv_2001_06936/PoolTwistedConv.lean) | Pool's universal $L^2$ twisted-convolution inequality via Weyl transform + Plancherel; `degenerateDiagMatrix n` and the $n = 2$ consecutive-pair counterexample. |
| [`MollifiedKernel.lean`](Papers/arxiv_2001_06936/MollifiedKernel.lean) | Gaussian vertical mollifier $\phi_\varepsilon$ (`gaussSchwartz`) and smoothed homogeneous kernel `homKer` with analyticity and strip growth bounds. |
| [`MollifiedOperator.lean`](Papers/arxiv_2001_06936/MollifiedOperator.lean) | Compact coordinate boxes `hBox`, vertically mollified operators $T_{w,\varepsilon,\mu}$, $L^1 \to L^\infty$ at $\mathrm{Re}(w) = 1$, and $L^2 \to L^2$ at $\mathrm{Re}(w) = -a_0 < 0$. |
| [`SteinInterpolation.lean`](Papers/arxiv_2001_06936/SteinInterpolation.lean) | Self-contained Gaussian-damped Hadamard three-lines theorem and Stein complex interpolation (`steinInterpolation_eLpNorm_le`) for analytic families on simple functions. |
| [`AnalyticStrip.lean`](Papers/arxiv_2001_06936/AnalyticStrip.lean) | Uniform $L^1_{\mathrm{loc}}$ strip growth and analyticity of the paired family $z \mapsto \langle T_{z,\varepsilon} u, g \rangle$ on $0 \le \mathrm{Re}(z) \le 1$. |
| [`AnalyticInterpolation.lean`](Papers/arxiv_2001_06936/AnalyticInterpolation.lean) | Stein complex interpolation (`steinInterpolation_eLpNorm_le`), $L^1_{\mathrm{loc}}$ $\varepsilon \to 0^+$ convergence, Fatou passage, and `mem_typeSet_of_verticalL2`. |
| [`MainConvolutionBound.lean`](Papers/arxiv_2001_06936/MainConvolutionBound.lean) | Vertical Fourier twisted-convolution identity, **Theorem 3** (`hasLpBoundedness_muA`, `isLpImproving_muA`, `bestVertex_mem_typeSet_nuZero`), and Pool's off-diagonal vertex `pool_midVertex_mem_typeSet_nuZero`. |
| [`TypeSetCharacterization.lean`](Papers/arxiv_2001_06936/TypeSetCharacterization.lean) | **Theorem 4**, **Corollary 5** (+ Note 1 counterexample), **Theorem 6**, **Remark 7**, **Remark 8** (`symplecticPairDiagMatrix`), and concrete joint-satisfiability witnesses. |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Symplectic properties **a)–d)** (`L164–L180`) | `symplecticJ_mul_self`, `symplecticJ_transpose`, `dotProduct_symplecticJ_self`, `dotProduct_symplecticJ_skew` |
| Lemma 1 (`L182–L193`) | `det_diagonal_add_symplecticJ`, `det_diagonal_sub_symplecticJ`, `det_sub_symplecticJ_eq_det_add_symplecticJ` |
| Proposition 2 (`L195–L218`) | `subgroupClosure_graph_eq_top`, `nuZero_equiv_surfaceMeasure`, `typeSet_nuZero_eq_typeSet_surfaceMeasure` |
| Eq. (6) (`L220–L241`) | `twistedConv_quadExp_eq`, `eLpNorm_twistedConv_quadExp_two` |
| Eqs. (4)–(5) (`L131–L155`) | `typeSet_nuGamma_snd_le_fst`, `typeSet_nuGamma_steep_lower`, `typeSet_nuGamma_gentle_lower`, `typeSet_nuGamma_fractional_lower`, `typeSet_nuZero_subset_typeTriangle`, `typeSet_nuGamma_subset_typeTrapezoid` |
| Theorem 3 (`L248–L297`) | `hasLpBoundWith_muA`, `hasLpBoundedness_muA`, `isLpImproving_muA`, `bestVertex_mem_typeSet_nuZero` |
| Theorem 4 (`L299–L305`) | `typeSet_nuZero_eq_typeTriangle`, `typeSet_surfaceMeasure_eq_typeTriangle` |
| Corollary 5 (`L307–L323`) | `hasLpBoundedness_muA_iff` (repaired), `not_hasLpBoundedness_muA_self`, `erratum1_counterexample_L2` |
| Theorem 6 (`L325–L378`) | `typeTrapezoid_sdiff_segment_subset_typeSet_nuGamma`, `interior_typeSet_nuGamma_eq_interior_typeTrapezoid`, `interior_typeSet_nuGamma_nonempty` |
| Remark 7 (`L382–L384`) | `interior_typeSet_nuZero_nonempty`, `interior_typeSet_surfaceMeasure_nonempty` |
| Remark 8 (`L386–L391`) | `interior_typeSet_degenerateDiagMatrix_nonempty`, `typeSet_nuZero_symplecticPairDiagMatrix`, `typeSet_consecutivePairMatrixTwo_ne_typeTriangle` |
