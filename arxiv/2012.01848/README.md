# Lean 4 Formalization of *A Primal-Dual Projection Algorithm for Efficient Constraint Preconditioning*

## Formalization Notes

All items below concern compiled source text in
`paper_arxiv.tex` (`arXiv:2012.01848v1`, Anton Schiela, Matthias
Stöcklein, and Martin Weiser, *A primal dual projection algorithm for efficient constraint
preconditioning*). Each discrepancy is accompanied by a compiling Lean counterexample on genuine
mathematical carriers satisfying all standing assumptions of the paper and a repaired formalization
under standard Lean axioms.

---

### 1. Missing Tikhonov weight $\nu$ in $M_u$ and quadratic norms (Section 2, line 256; Section 5.2, lines 1019, 1023, 1163)

- **Source location**: `paper_arxiv.tex`, Section 2 (line 256) and
  Section 5.2 (lines 1019, 1023, and 1163).
- **Note**: Line 256 defines $M_u : U \to U^*$ by
  $(M_u u)(w) := \langle u, w \rangle_U$, omitting the regularization parameter $\nu > 0$. Immediately
  afterward, line 264 writes
  $(M x)(x) = (M_y x_y)(x_y) + (M_u x_u)(x_u) = \langle x_y, x_y \rangle_G + \nu \langle x_u, x_u \rangle_U$,
  and line 398 in the proof of the PPCG condition bound substitutes
  $\langle x_u, x_u \rangle_U = \nu^{-1} (M_u x_u)(x_u)$. The same factor $\nu$ is omitted in lines
  1019, 1023, and 1163 (where line 1163 also prints $\|u\|_G^2$ instead of $\|u\|_U^2$).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2012_01848.erratum1_Mu_without_nu_false` in
  `Papers/arxiv_2012_01848/SaddlePointOptimalControl.lean` instantiates $Y = U = P = \mathbb{R}$,
  $A = B = \mathrm{id}$, $\langle \cdot, \cdot \rangle_G = 0$, $\nu = 2$,
  $\tilde{M}_u = \mathrm{id}$ ($\gamma_U = \Gamma_U = 1$), and $x = (1, 1) \in \ker C$, showing
  that the literal $M_u$ violates the block identity of line 264, line 398, and the condition bound
  $(M x)(x) \le (\nu^{-1} \|S\|_{U \to G}^2 + 1) \kappa_U (\tilde{M} x)(x)$.
- **Amended formalization**: `Papers.arxiv_2012_01848.ocMu ν := ν • innerSL ℝ` and
  `Papers.arxiv_2012_01848.ocMBilin gForm ν` (`SaddlePointOptimalControl.lean`), used uniformly in
  `Papers.arxiv_2012_01848.subspaceCondNumber_ocMBilin_ker_le` (`ProjectedPCG.lean`),
  `Papers.arxiv_2012_01848.quotientSurrogateForm_oc_apply`, and
  `Papers.arxiv_2012_01848.ocMBilin_ker_surrogate_bounds_rel` (`OptimalControlPDP.lean`).

---

### 2. Sign discrepancy in the constraint preconditioner system (Section 2.1, eqs. (7)–(9) and line 375)

- **Source location**: `paper_arxiv.tex`, Section 2.1, lines 363–376 (eqs. (7)–(9)).
- **Note**: Line 364 specifies solving $g = -Q^{-1} r$ (equivalently $Q g = -r$). Equations
  (7)–(9) (lines 366–371) instead write the unnegated system $Q g = r$, and line 375 writes
  $r g = (Q g) g = (\tilde{M}_u g_u) g_u = (r_u - B^* g_p) g_u > 0$ when $g_u \ne 0$. When
  $Q g = -r$, the pairing satisfies $r g = -(Q g) g = -(\tilde{M}_u g_u) g_u < 0$ for
  $r_p = 0, g_u \ne 0$ (which explains the minus sign in $\alpha_k$ in Algorithm 1), and equals
  $(-r_u + B^* g_p) g_u$ rather than $(r_u - B^* g_p) g_u$ when $r_p = 0$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2012_01848.erratum2_ppcg_precond_sign_false` in
  `Papers/arxiv_2012_01848/SaddlePointOptimalControl.lean` witnesses the discrepancy on
  $Y = U = P = \mathbb{R}$ for explicit $r_1, r_2 \in Z^*$.
- **Amended formalization**: `Papers.arxiv_2012_01848.ocPrecondQ_neg_symm_solve` and
  `Papers.arxiv_2012_01848.apply_ocPrecondQ_neg_symm_of_dualP_eq_zero`
  (`SaddlePointOptimalControl.lean`).

---

### 3. Off-by-one subscript in the derivation of Modified PPCG (Section 5.1, lines 908–916)

- **Source location**: `paper_arxiv.tex`, Section 5.1, lines 908–916.
- **Note**: While Algorithm 4 (lines 949–950) uses the
  updated preconditioned residual and search-direction indices $d_{k+1} \leftarrow g_{k+1} + \beta_k d_k$
  and $w_{k+1} \leftarrow -r_{k+1,y} + \beta_k w_k$, the preceding derivation prose (lines 908–916)
  writes $d_{k+1} = g_k + \beta_k d_k$ and deduces $w_{k+1} = -r_{k,y} + \beta_k w_k$. Using $g_k$
  and $r_{k,y}$ breaks both the adjoint invariant $w_1 = \tilde{A}^* d_{1,p}$ and $M$-conjugacy
  $M(d_{1,x}, d_{0,x}) = 0$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2012_01848.erratum3_modifiedPpcg_index_false` in
  `Papers/arxiv_2012_01848/ModifiedPPCG.lean` constructs an explicit system on
  $Y = U = P = \mathbb{R}^2$ where $\beta_0 > 0$, Algorithm 4 preserves both
  $w_1 = \tilde{A}^* d_{1,p}$ and $M$-conjugacy, and the literal line 908–916 expressions fail
  both identities.
- **Amended formalization**: `Papers.arxiv_2012_01848.modifiedPpcgStep`,
  `Papers.arxiv_2012_01848.modifiedPpcgAdjointVar_eq_dualEvalAdjoint`, and
  `Papers.arxiv_2012_01848.modifiedPpcg_equiv_ppcgStateSeq` (`ModifiedPPCG.lean`), matching
  lines 949–950.

---

### 4. Polynomial expression for the Chebyshev approximate inverse (Section 6.1, line 1236)

- **Source location**: `paper_arxiv.tex`, Section 6.1, line 1236.
- **Note**: After recalling the error propagation relation
  $x_k - x_* = p_k(Q_A^{-1} A)(x_0 - x_*)$ for the degree-$k$ residual polynomial $p_k$ normalized
  by $p_k(0) = 1$, line 1236 writes $\tilde{A}^{-1} := p_k(Q_A^{-1} A)$. Beyond the domain mismatch
  ($p_k(Q_A^{-1} A) : Y \to Y$ vs. $\tilde{A}^{-1} : Y^* \to Y$), $p_k(Q_A^{-1} A)$ is the error
  propagation operator $I - \tilde{A}^{-1} A$ (which tends to $0$ as $k \to \infty$) rather than an
  approximation to $A^{-1}$. Starting from $x_0 = 0$ gives
  $\tilde{A}^{-1} = (I - p_k(Q_A^{-1} A)) A^{-1} = q_k(Q_A^{-1} A) Q_A^{-1} : Y^* \to_L Y$,
  where $1 - p_k(X) = X q_k(X)$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2012_01848.erratum4_chebApproxInv_literal_false` in
  `Papers/arxiv_2012_01848/EllipticChebyshev.lean` evaluates $a(u, v) = 2 u v$, $q_A(u, v) = u v$ on
  $Y = \mathbb{R}$ with $[\varsigma_{\min}, \varsigma_{\max}] = [1, 3]$ and $k = 2$, showing
  $p_2(2) = -1/7 \ne 1/2 = A^{-1}(1)$ (with error factor $|1 - 2 p_2(2)| = 9/7 > 1$), whereas the
  repaired operator returns $4/7$ with exact relative energy error $1/7$.
- **Amended formalization**: `Papers.arxiv_2012_01848.chebCorrectionPoly`,
  `Papers.arxiv_2012_01848.chebApproxInv`, and
  `Papers.arxiv_2012_01848.chebApproxInv_eq_one_sub_comp_ellipticInv` (`EllipticChebyshev.lean`).

---

### Formalization Notes (Notational Conventions)

- **Section 2 (lines 286–287)**: The optimality system is written with $y - y_d + A^* p = 0$ and
  $u - u_d - B^* p = 0$, implicitly applying the Riesz/observation maps $M_y$ and $M_u$ to match
  line 295 ($H z = s \in Z^*$). In `Papers.arxiv_2012_01848.oc_optimalitySystem_iff`
  (`SaddlePointOptimalControl.lean`), these blocks are written explicitly as
  `ocMy gForm y + dualEvalAdjoint A p = ocMy gForm y_d` and
  `ocMu ν u - dualEvalAdjoint B p = ocMu ν u_d` (modulo any annihilator kernel terms when $M_y$ is
  only positive semidefinite).
- **Section 5.3 (line 1204)**: The Schur-complement inverse block of $Q_2^{-1}$ is printed in
  matrix notation as $\tilde{A}^{-1} M_y \tilde{A}^{-*}$. For general non-symmetric
  $\tilde{A} : Y \xrightarrow{\sim} P^*$, the dual-to-primal block $P^* \to P$ is
  $(\tilde{A}^*)^{-1} M_y \tilde{A}^{-1}$ (`Papers.arxiv_2012_01848.minresQ2SchurInv`), which
  agrees identically with $\tilde{A}^{-1} M_y \tilde{A}^{-1}$ whenever $P = Y$ and $\tilde{A}$ is
  symmetric (`Papers.arxiv_2012_01848.minresQ2SchurInv_symm_eq` in `OptimalControlMinres.lean`).

## Source & Attribution

- **Title**: *A Primal-Dual Projection Algorithm for Efficient Constraint Preconditioning*
- **Author(s)**: Anton Schiela, Matthias Stöcklein, Martin Weiser
- **Copyright**: Copyright © 2020–2021 Anton Schiela, Matthias Stöcklein, Martin Weiser (2020 arXiv preprint `2012.01848v1`; 2021 published journal version; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.01848v1 (`arXiv:2012.01848v1`, December 2020 preprint); published in *SIAM Journal on Scientific Computing* (2021), DOI: https://doi.org/10.1137/20m1380739
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository formalizes the analytical and algorithmic results of **Sections 1–6.1** of
`paper_arxiv.tex` (lines 190–1267) in Lean 4 (`v4.36.0`,
`module` system) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero external `megatheorem` axioms. All infinite-dimensional results are
proved directly on Banach/Hilbert spaces (`NormedSpace ℝ`, `InnerProductSpace ℝ`, `CompleteSpace`,
and reflexive Banach spaces via `NormedSpace.inclusionInDoubleDual`), without `FiniteDimensional`
restrictions except where the source itself considers finite-dimensional coordinate bases or
Lanczos tridiagonal matrices (`EuclideanSpace ℝ n`).

### Explicit Scope Boundaries

- **Formalized**: Sections 1–6.1 (abstract saddle-point systems, optimal control formulation,
  PPCG Algorithm 1 and condition bound, general PDP Algorithm 2 and quotient-space Kantorovich
  convergence Theorem 4.3, Examples 4.5–4.6, posterior error control and termination
  criteria, Modified PPCG Algorithm 4, Optimal Control PDP Algorithm 5, Proposition 5.2,
  accuracy matching, MINRES comparison `Q₁⁻¹` / `Q₂⁻¹`, Lanczos tridiagonal spectrum enclosure,
  and elliptic Chebyshev preconditioning coupling), together with concrete infinite-dimensional
  `lp (fun _ : ℕ ↦ ℝ) 2` domain witnesses.
- **Omitted**: Section 6.2 (lines 1270–1389: empirical 3D linear-elasticity
  finite-element experiments implemented in C++/Kaskade7/Spacy/DUNE/UMFPACK/FunG, Tables 1–3,
  and Figures 1 and 3) and Section 7 (`Conclusion and Outlook`, lines 1391–1396).

## Architecture and Module Mapping

The formalization reuses shared upstream carriers and theorems (`TauCeti.Analysis.InnerProductSpace.LaxMilgram`,
`PaperLib.Optimization.FirstOrder.QuotientGradient`,
`PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother`,
`PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning`, and
`PaperLib.NumericalAnalysis.FiniteElement.MinimalResidual`), and organizes all paper-specific
definitions and theorems inside `namespace Papers.arxiv_2012_01848`:

| Module (`Papers/arxiv_2012_01848/...`) | Source section(s) | Key formalized results |
|:--- |:--- |:--- |
| `Papers/arxiv_2012_01848.lean` | Sections 1–6.1 | Umbrella export of all 12 paper modules |
| `SaddlePointOptimalControl.lean` | Secs. 1–2 (L190–379) | Reflexive adjoints, `abstractSaddleEquiv`, `ocSaddleEquiv`, `ocPrecondQEquiv`, dual-basis remark, Formalization notes 1–2 disproofs |
| `ProjectedPCG.lean` | Secs. 2.1–2.2 (L330–435) | Algorithm 1 (`ppcgStateSeq`), feasibility & conjugacy invariants, indefiniteness, `subspaceCondNumber_ocMBilin_ker_le`, `lp 2` witness |
| `GeneralPDP.lean` | Sec. 3 (L436–572) | KKT optimality, Taylor identity, `pdpMultiplier`, Algorithm 2 (`pdpSeq`), Assumption 3.1, `pdpLineStep`, orthogonality, Pythagoras |
| `GeneralPDPBridge.lean` | Secs. 3–4 (L534–692) | Bridge to `Optimization.quotientSurrogateForm` and `Optimization.quotientRep`, oblique `lp 2` witness |
| `QuotientConvergence.lean` | Sec. 4 (L575–711, 801–840) | Reduced/quotient objectives, `quotientSurrogateForm_wellDefined`, Algorithm 3 equivalence, Theorem 4.3 linear convergence, error estimator, termination criterion |
| `QuotientConvergenceExamples.lean` | Sec. 4.2 (L713–840) | Example 4.5 codimension-1 orthogonal projection (`κ = cos⁻² θ`, sharp), Example 4.6 dropped constraints (`κ ≤ M/α`), joint `lp 2` convergence witness |
| `ModifiedPPCG.lean` | Sec. 5.1 (L842–954) | Inverse-free splitting, Algorithm 4 (`modifiedPpcgStateSeq`), `w_k = Ã^* d_{k,p}` invariant, equivalence with Algorithm 1, Note 3 disproof |
| `OptimalControlPDP.lean` | Sec. 5.2 (L956–1167) | Primal projection `ocPrimalProj`, adjoint multiplier, Algorithm 5 (inexact & exact), Proposition 5.2 bounds |
| `LanczosSpectrum.lean` | Sec. 6.1 (L1249–1261) | PCG orthogonality, Lanczos tridiagonal `cgLanczosMatrix`, orthonormal compression, `spectrum_cgLanczosMatrix_subset_Icc`, `Fin 3` witness |
| `EllipticChebyshev.lean` | Sec. 6.1 (L1225–1246, 1262–1266) | Repaired `chebApproxInv`, spectral-theorem-free eq. (39), `exists_least_chebSteps`, Note 4 disproof, `lp 2` witness |
| `OptimalControlChebyshevCoupling.lean` | Secs. 5.2, 6.1 (L1169–1188, 1225–1267) | Accuracy matching (`ε = C_{A,G} C_{S,A} Λ_{Ã}`), `chebApproxEquiv`, `pdpOC_cheb_end_to_end_convergence`, `pdpOC_cheb_lanczos_matrix_convergence` |
| `OptimalControlMinres.lean` | Sec. 5.3 (L1190–1223) | `chebApproxInv_isRieszPreconditioner`, `minresQ1Inv`, `minresQ2Inv`, incomplete-observation obstruction, `nuRobustApproxOp`, PDP vs. MINRES contrast, `lp 2` witness |

## Verification

To build the complete formalization and inspect its axiom footprint:

```bash
lake build
lake exe axioms --module Papers.arxiv_2012_01848
```
