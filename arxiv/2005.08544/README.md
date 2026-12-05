# Formalization of `arXiv:2005.08544v1`

## Formalization Notes

This file records discrepancies identified in the compiled LaTeX source
`OpSystGHconvV6.tex` (`arXiv:2005.08544v1`) during formalization,
together with their formalized counterexamples and repairs under standard Lean axioms. All
proposition, theorem, lemma, remark, and equation numbers below follow the compiled numbering of
`OpSystGHconvV6.tex` (where all theorem-like environments share a single counter).

1. **Proof of Theorem 5 (`OpSystGHconvV6.tex:311`, , `arXiv:2005.08544v1`):
   intersection vs. union correspondence and missing pullback star**
   - *Source statement*: In the proof of Theorem 5, the correspondence
     $\mathfrak{R}_n \subset \mathcal{S}(E_n) \times \mathcal{S}(E)$ is written as
     $$\mathfrak{R}_n = \{(\varphi_n, R_n^*(\varphi_n)) : \varphi_n \in \mathcal{S}(E_n)\}
       \cap \{(S_n(\varphi), \varphi) : \varphi \in \mathcal{S}(E)\}.$$
   - *Discrepancy*: First, $S_n : E_n \to E$ maps operator systems rather than states, so the
     state-space map on the right must be the pullback $S_n^* : \mathcal{S}(E) \to \mathcal{S}(E_n)$.
     Second, even after replacing $S_n$ with $S_n^*$, taking the **intersection** $\cap$ rather than
     the **union** $\cup$ fails to define a metric correspondence whenever $R_n^* \circ S_n^* \neq
     \mathrm{id}_{\mathcal{S}(E)}$ (in particular, for every spectral truncation $C(S^1)^{(n)}$ of
     the circle in Section 3.1, no point evaluation $\mathrm{ev}_x \in \mathcal{S}(C(S^1))$ lies in
     the image of the right projection of the intersection, since $R_n^* \circ S_n^*(\mathrm{ev}_x)$
     is a Fejér-convolved state rather than a pure evaluation state).
   - *Counterexample*: `Papers.arxiv_2005_08544.inter_correspondence_not_metricCorrespondence_toeplitz`
     in `Papers/arxiv_2005_08544/ToeplitzCircleConvergence.lean` proves that for every $n \ge 1$,
     the intersection of the graphs of $R_n^*$ and $S_n^*$ for the Toeplitz truncation
     $(C(S^1)^{(n)}, \mathbb{C}^n, D_n)$ of the circle is not a metric correspondence.
   - *Repair*: Theorem 5 itself holds verbatim using the **union** correspondence
     $\mathfrak{R}_n = \{(\varphi_n, R_n^*(\varphi_n)): \varphi_n \in \mathcal{S}(E_n)\}
     \cup \{(S_n^*(\varphi), \varphi): \varphi \in \mathcal{S}(E)\}$, whose distortion is bounded
     by $2\gamma_n + 2\gamma_n'$ by Proposition 4; see
     `unionCorrespondence`, `isMetricCorrespondence_unionCorrespondence`, `ghDist_stateSpace_le`,
     and `tendsto_ghDist_stateSpace` in
     `Papers/arxiv_2005_08544/OperatorSystemSpectralTriple.lean`.

2. **Equation (7) (`OpSystGHconvV6.tex:607-610`, , `arXiv:2005.08544v1`):
   omitted zero-order shift and factor of $i$ in the round two-sphere Dirac operator**
   - *Source statement*: Equation (7) writes the Dirac operator on the round
     two-sphere $S^2$ (citing Trautman [Tra92]) as
     $$D_{S^2} = (\vec{x} \cdot \vec{\sigma}) \sum_{j < k} \sigma^j \sigma^k \otimes X_{jk}.$$
   - *Discrepancy*: Writing $\Gamma = \vec{x} \cdot \vec{\sigma}$ and
     $B = \sum_{j < k} \sigma^j \sigma^k \otimes X_{jk}$ (`sphereOrbitalOnSmooth` in
     `SphereOrbital.lean`), both $\Gamma$ and $B$ are symmetric on smooth spinors in
     $\mathbb{C}^2 \otimes L^2(S^2)$ (since each $\sigma^j \sigma^k$ and each $X_{jk}$ is
     skew-adjoint, their tensor product $\sigma^j \sigma^k \otimes X_{jk}$ is symmetric) and
     satisfy $\Gamma B + B \Gamma = 2\Gamma$. Consequently, the unshifted operator $\Gamma B$ is
     neither symmetric nor skew-symmetric on $\mathbb{C}^2 \otimes L^2(S^2)$: its formal adjoint
     is $B \Gamma = -\Gamma (B - 2) \neq \pm \Gamma B$.
   - *Counterexample*: `Papers.arxiv_2005_08544.unshiftedSphereDirac_not_symmetric` in
     `Papers/arxiv_2005_08544/SphereOrbital.lean` exhibits smooth spinors $\psi, \varphi$ on $S^2$
     with $\langle \Gamma B \psi, \varphi \rangle = 0 \neq 2 = \langle \psi, \Gamma B \varphi \rangle$.
   - *Repair*: Restoring Trautman's factor of $i$ and zero-order spin-connection shift gives the
     self-adjoint Dirac operator
     $$D_{S^2} = i \Gamma (B - 1) = i (\vec{x} \cdot \vec{\sigma}) \left(\sum_{j < k} \sigma^j \sigma^k \otimes X_{jk} - 1\right)$$
     (`sphereDiracOnSmooth` in `SphereOrbital.lean`, `sphereDirac` in `SphereSpectralTriple.lean`),
     which is self-adjoint with compact resolvent and eigenvalues $\pm(d + 1)$ ($d \ge 0$). Its
     commutator with any $f \in C^\infty(S^2)$ is
     $[D_{S^2}, f] = i \Gamma \sum_{j<k} \sigma^j \sigma^k \otimes X_{jk}(f)$, which has the exact
     same operator norm as $\sum_{j<k} \sigma^j \sigma^k \otimes X_{jk}(f)$ (since $i \Gamma$ is
     unitary), so all downstream commutator norms and Gromov–Hausdorff results in Section 3.3 hold
     unchanged.

3. **Proof of Lemma 21 (`OpSystGHconvV6.tex:715`, `arXiv:2005.08544v1`): equality
   $\|f\|_{\mathrm{Lip}} = \|[D_{S^2}, f]\|$ fails for complex-valued smooth functions**
   - *Source statement*: In the proof of Lemma 21 (`OpSystGHconvV6.tex:701-716`, the second lemma
     of Section 3.3.2), for an arbitrary $f \in C^\infty(S^2)$ (which is complex-valued throughout
     the paper, since $C^\infty(S^2) \subset C(S^2)$ is a complex operator system), the proof
     asserts that $\|f\|_{\mathrm{Lip}} = \|[D_{S^2}, f]\|$.
   - *Discrepancy*: For real-valued $f \in C^\infty(S^2, \mathbb{R})$, $[D_{S^2}, f]$ has norm
     $\sup_{x \in S^2} \|\nabla f(x)\| = \|f\|_{\mathrm{Lip}}$. For complex-valued
     $f = u + iv \in C^\infty(S^2, \mathbb{C})$, however, the Clifford-multiplication matrix
     $\sum_{j<k} \sigma^j \sigma^k X_{jk}(f)(x)$ can have operator norm strictly larger than the
     Lipschitz constant of $f$: specifically, for $f(x) = x_1 + i x_2$, $f$ is $1$-Lipschitz for the
     round geodesic distance on $S^2$ (since $|f(x) - f(y)| \le \|x - y\|_{\mathbb{R}^3} \le
     d_{S^2}(x, y)$), yet $\|[D_{S^2}, f]\| = 2 > 1 \ge \|f\|_{\mathrm{Lip}}$.
   - *Counterexample*: `Papers.arxiv_2005_08544.sphereComplexLipCounterexample`,
     `sphereComplexLipCounterexample_lipschitz`, and `lipSeminorm_sphereComplexLipCounterexample` in
     `Papers/arxiv_2005_08544/SphereSpectralTriple.lean` prove that $f(x) = x_0 + i x_1$ lies in
     $C^\infty(S^2)$, satisfies $|f(x) - f(y)| \le d_{S^2}(x, y)$ for all $x, y \in S^2$, and has
     $\|[D_{S^2}, f]\| = 2$.
   - *Repair*: The inequality $\|f\|_{\mathrm{Lip}} \le \|[D_{S^2}, f]\|$ holds for all
     complex-valued $f \in C^\infty(S^2)$ (`norm_sub_le_lipSeminorm_mul_sphericalDist` in
     `SphereSpectralTriple.lean`), and this inequality is all that is needed in the proof of
     Lemma 21 (`norm_sub_berezinSymbol_quant_le` in `FuzzySphereEstimates.lean`).

## Source & Attribution

- **Title**: *Gromov–Hausdorff convergence of state spaces for spectral truncations*
- **Author(s)**: Walter D. van Suijlekom
- **Copyright**: Copyright © 2020 Walter D. van Suijlekom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.08544 (`arXiv:2005.08544v1`); DOI: https://doi.org/10.1016/j.geomphys.2020.104075; Journal of Geometry and Physics 162 (2021) 104075
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Walter D. van Suijlekom's paper *Gromov–Hausdorff convergence of state
spaces for spectral truncations* (`arXiv:2005.08544v1`, compiled source
`OpSystGHconvV6.tex`) in Lean 4 inside
`namespace Papers.arxiv_2005_08544`, exported via `Papers/arxiv_2005_08544.lean`.

- **Scope**: All definitions, propositions, lemmas, theorems, and remarks in
  `OpSystGHconvV6.tex` (Sections 1–3) are formalized. All theorem/equation numbers below follow the
  compiled numbering of `OpSystGHconvV6.tex` (which shares a single counter across theorem-like
  environments). Three minor source discrepancies found in proofs/formulas (the intersection typo
  in Theorem 5's proof, the omitted zero-order Trautman shift and factor of $i$ in eq. (7), and the
  complex-valued equality $\|f\|_{\mathrm{Lip}} = \|[D_{S^2}, f]\|$ in Lemma 21's proof) are
  documented in `## Formalization Notes` together with formalized counterexamples and
  repairs. The three figures in the paper (`fejer.png`, `distToepErr.png`, `distFRErr.png`) are
  illustrative/numerical plots (the Fejér kernel graph and SLSQP numerical distance experiments)
  and are not mathematical claims.

## Statement Map

| Paper item (`OpSystGHconvV6.tex`, compiled numbering) | Lean declaration (`Papers.arxiv_2005_08544.*`) | Module |
|---|---|---|
| Definition 1 (`L183–184`), eq. (1) (`L186–193`) | `OperatorSystemSpectralTriple`, `lipSeminorm`, `connesEDist`, `connesDist`, `AgreesWithWeakStar` | `OperatorSystemSpectralTriple.lean` |
| Definition 2 (`defn:GH-conv`, `L230–245`) | `IsApproximateOrderIsoWith`, `IsApproximateOrderIso`, `IsC1Contractive`, `IsC1ApproximateOrderIsoWith`, `IsC1ApproximateOrderIso`, `pullbackState` | `OperatorSystemSpectralTriple.lean` |
| Proposition 4 (`prop:estimates-dist`, `L264–277`) | `dist_pullback_le_and_le_add`, `dist_target_pullback_le_and_le_add` | `OperatorSystemSpectralTriple.lean` |
| Theorem 5 (`thm:GH-conv`, `L296–302`) | `ghDistStateSpaces`, `ghDist_stateSpace_le`, `tendsto_ghDist_stateSpace` (repaired via `unionCorrespondence`; counterexample `inter_correspondence_not_metricCorrespondence_toeplitz`) | `OperatorSystemSpectralTriple.lean`, `ToeplitzCircleConvergence.lean` |
| Remark 6 (`L320–324`) | `agreesWithWeakStar_of_totallyBounded`, `agreesWithWeakStar_of_finiteDimensional` | `OperatorSystemSpectralTriple.lean` |
| Remark 7 (`L326–330`) | `IsEpsCApproximation`, `isEpsCApproximation_of_isC1ApproxOrderIso` | `OperatorSystemSpectralTriple.lean` |
| Sec. 3.1 circle spectral triple, eqs. (2)–(3) & Fejér kernel (`L335–369`) | `circleSpectralTriple`, `circleSpectralTriple_agreesWithWeakStar`, `circleFejerKernel`, `circleFejerConv`, `tendsto_circleFejerFirstMoment`, `norm_sub_circleFejerConv_le` | `CircleSpectralTriple.lean` |
| Proposition 8 (`prop:adjoint-HS`, `L370–381`) | `toeplitzOpSys`, `toeplitzSpectralTriple`, `toeplitzCompress`, `toeplitzSymbol`, `toeplitz_adjoint_HS`, `toeplitzSymbol_compress_eq_fejer` | `ToeplitzCircle.lean` |
| Lemma 9 (`lma:est-comm-f`, `L401–404`) | `norm_toeplitzCompress_le`, `lipSeminorm_toeplitzCompress_le`, `isC1Contractive_toeplitzCompress` | `ToeplitzCircleConvergence.lean` |
| Lemma 10 (`lma:est-f`, `L411–418`) | `norm_sub_toeplitzSymbol_compress_le` | `ToeplitzCircleConvergence.lean` |
| Lemma 11 (`lma:est-comm-T`, `L431–434`) | `norm_toeplitzSymbol_le`, `lipSeminorm_toeplitzSymbol_le`, `isC1Contractive_toeplitzSymbol` | `ToeplitzCircleConvergence.lean` |
| Lemma 12 (`lma:est-T`, `L443–450`) | `toeplitzGammaPrime`, `tendsto_toeplitzGammaPrime`, `norm_sub_toeplitzCompress_symbol_le` (using `Matrix.schurMultiplierNorm_lowerTriangularOnes_le` in `PaperLib.Analysis.Matrix.TriangularSchurMultiplier`) | `ToeplitzCircleConvergence.lean` |
| Proposition 13 (`prop:gh-toep`, `L478–481`) | `isC1ApproximateOrderIsoWith_toeplitz`, `tendsto_ghDist_toeplitz_circle` | `ToeplitzCircleConvergence.lean` |
| Sec. 3.2 Fejér–Riesz spectral triples, eqs. (4)–(5) (`L492–529`) | `fejerRieszOpSys`, `fejerRieszSpectralTriple`, `fejerRieszSpectralTriple_agreesWithWeakStar`, `fejerRieszMapK`, `fejerRieszMapL`, `isC1Contractive_fejerRieszMapK`, `isC1Contractive_fejerRieszMapL` | `FejerRieszCircle.lean` |
| Lemma 14 (`lma:est-f-FR`, `L530–537`) | `norm_sub_fejerRiesz_L_K_le` | `FejerRieszCircle.lean` |
| Lemma 15 (`L543–549`) | `norm_sub_fejerRiesz_K_L_le`, `tendsto_fejerRiesz_errorSeq` | `FejerRieszCircle.lean` |
| Proposition 16 (`prop:gh-FR`, `L563–566`) | `isC1ApproximateOrderIsoWith_fejerRiesz`, `tendsto_ghDist_fejerRiesz_circle` | `FejerRieszCircle.lean` |
| Sec. 3.3 round $S^2$ spectral triple, eqs. (6)–(7) (`L595–612`) | `sphereSmoothSubmodule`, `sphereDiracOnSmooth`, `sphereDirac`, `sphereSpectralTriple`, `sphereSpectralTriple_agreesWithWeakStar`, `norm_sub_le_lipSeminorm_mul_sphericalDist` (counterexamples `unshiftedSphereDirac_not_symmetric`, `lipSeminorm_sphereComplexLipCounterexample`) | `SphereSmooth.lean`, `SphereDirac.lean`, `SphereOrbital.lean`, `SphereSpectralTriple.lean` |
| Sec. 3.3 fuzzy sphere spectral triple, eqs. (8)–(9) (`L613–628`) | `fuzzyRep`, `fuzzyGen`, `fuzzyDiracCLM`, `fuzzySpectralTriple`, `fuzzySpectralTriple_agreesWithWeakStar` | `FuzzySphereRep.lean`, `FuzzySphereDirac.lean` |
| Proposition 19 (`prop:berezin`, eq. (10), `L638–662`) | `berezinSymbol`, `berezinQuant`, `berezinKernel`, `berezin_adjoint_inner`, `berezinTransform_eq_convolution` | `BerezinOrbit.lean`, `BerezinQuantization.lean` |
| Lemma 20 (`lma:est-comm-f`, `L685–688`) | `norm_berezinQuant_le`, `lipSeminorm_berezinQuant_le`, `isC1Contractive_berezinQuant` | `BerezinQuantization.lean`, `FuzzySphereEstimates.lean` |
| Lemma 21 (`L701–708`) | `sphereBerezinFirstMoment`, `tendsto_sphereBerezinFirstMoment`, `norm_sub_berezinSymbol_quant_le`, `norm_berezinSymbol_quant_sub_le` | `FuzzySphereEstimates.lean` |
| Lemma 22 (`lma:est-comm-T`, `L719–722`) | `norm_berezinSymbol_le`, `lipSeminorm_berezinSymbol_le`, `isC1Contractive_berezinSymbol` | `BerezinQuantization.lean`, `FuzzySphereEstimates.lean` |
| Lemma 23 (`lma:est-T`, `L739–746`) | `fuzzyBerezinErrorSeq`, `tendsto_fuzzyBerezinErrorSeq`, `norm_sub_berezinQuant_symbol_le`, `norm_berezinQuant_symbol_sub_le` | `SU2ClassKernel.lean`, `SU2Isotypic.lean`, `FuzzySphereConvergence.lean` |
| Proposition 24 (`L764–766`) | `isC1ApproximateOrderIsoWith_fuzzySphere`, `tendsto_ghDist_fuzzySphere_sphere` | `FuzzySphereConvergence.lean` |

## Module Structure

### Shared `PaperLib` Addition
- `PaperLib/Analysis/Matrix/TriangularSchurMultiplier.lean` — defines the lower-triangular
  ones matrix `Matrix.lowerTriangularOnes` and strict sign matrix `Matrix.strictSignMatrix`, and
  proves the Angelos–Cowen–Narayan (`[ACN92, Thm. 1]`) Schur multiplier norm bound
  `‖T_n‖_{Schur} ≤ 1 + (1 / π)(1 + log n)` via discrete half-shifted Fourier expansion and
  cotangent integral bounds.

### Paper Modules (`Papers/arxiv_2005_08544/`)
- `OperatorSystemSpectralTriple.lean` — Section 1–2 abstract framework: operator system spectral
  triples, Connes metric, weak-$*$ topology agreement, $C^1$-approximate order isomorphisms,
  Proposition 4, Theorem 5, Remarks 6–7, and a non-degenerate $2$-dimensional Toeplitz witness.
- `CircleSpectralTriple.lean` — Circle spectral triple $(C^\infty(S^1), L^2(S^1), -i\,d/dx)$,
  weak-$*$ topology agreement, Fejér kernel, and first-moment convergence.
- `ToeplitzCircle.lean` — Toeplitz operator systems $C(S^1)^{(n)}$, spectral triple structure,
  compression $R_n$, Berezin-type symbol $S_n$, and Proposition 8.
- `ToeplitzCircleConvergence.lean` — Lemmas 9–12, Proposition 13 (Gromov–Hausdorff convergence of
  Toeplitz state spaces to $\mathcal{S}(C(S^1))$), and the Theorem 5 intersection-typo
  counterexample.
- `FejerRieszCircle.lean` — Fejér–Riesz operator systems $C^*(\mathbb{Z})_{(n)}$, maps $(K_n, L_n)$,
  Lemmas 14–15, and Proposition 16.
- `SphereSmooth.lean`, `SphereDirac.lean`, `SphereOrbital.lean`, `SphereSpectralTriple.lean` —
  Smooth functions and rotational derivatives on $S^2$, Trautman's round-sphere Dirac operator
  $D_{S^2}$ and its explicit spinor eigenbasis, eq. (7) and Lemma 21 counterexamples, Lipschitz
  comparison, and weak-$*$ agreement for $(C^\infty(S^2), \mathbb{C}^2 \otimes L^2(S^2), D_{S^2})$.
- `FuzzySphereRep.lean`, `FuzzySphereDirac.lean` — Irreducible unitary $SU(2)$ representations
  $V_{d+1}$, Lie algebra generators $L_{jk}$, fuzzy Dirac operator $D_{d+1}$, and finite-dimensional
  spectral triple $(L(V_{d+1}), \mathbb{C}^2 \otimes L(V_{d+1}), D_{d+1})$.
- `BerezinOrbit.lean`, `BerezinQuantization.lean`, `FuzzySphereEstimates.lean` — $SU(2) \to S^2$
  quotient orbit, coherent states and highest-weight projections, Berezin symbol $\sigma$ and
  quantization $\breve\sigma$, Berezin kernel $H_{P_n}$, Proposition 19, and Lemmas 20–22.
- `SU2ClassKernel.lean`, `SU2Isotypic.lean`, `FuzzySphereConvergence.lean` — $SU(2)$ class-function
  approximate identities, spin-$k$ isotypic projections with uniform-in-$d$ Casimir bounds, Berezin
  transform eigenvalue convergence to $1$, Lemma 23, and Proposition 24.
