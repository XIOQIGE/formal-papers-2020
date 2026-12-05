# Formalization of `arXiv:2012.05364`

## Source & Attribution

- **Title**: *Numerical bifurcation analysis of renewal equations via pseudospectral approximation*
- **Author(s)**: Francesca Scarabel, Odo Diekmann, Rossana Vermiglio
- **Copyright**: Copyright © 2020–2021 Francesca Scarabel, Odo Diekmann, Rossana Vermiglio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.05364 (`arXiv:2012.05364`, original preprint 2020, revised manuscript `RE_pseudo_revision_arxiv.tex`, 2021); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, constructions, lemmas, propositions, theorems, and Appendix A–B identities in `arXiv:2012.05364` inside `namespace Papers.arxiv_2012_05364`, with zero `sorry`s.

Out-of-scope components:
- Empirical numerical continuation runs, MatCont/DDE-BIFTOOL timing benchmarks, and bifurcation plots (Figures 1–8 and Table 1 in Sections 2 and 4.2) are numerical software outputs rather than mathematical theorems; the underlying model equations, equilibria, DDE–RE equivalence, and Appendix B quadrature/differentiation formulas are formalized.
- Background remarks cited solely in passing in the narrative (global well-posedness of general nonlinear renewal equations from Diekmann–Getto–Gyllenberg 2007, Krylov's 1956 convergence theorem for `AC₀`, and outlook remarks on Hopf direction / Floquet multipliers) are not formalized as standalone theorems in this paper slice.

Three formula discrepancies found in the preprint (eq. (B.3) / $w^+_j$, Fejér angle $\xi_k$, and eq. (4.25)), as well as the explicit analytic hypotheses added in Proposition 8 (eqs. (2.3), (A.1)–(A.2)), are documented in [Formalization Notes](#formalization-notes).

## Module Map

| Source Section | Module | Main Formalized Content |
| :--- | :--- | :--- |
| §3 (`NBV`, `AC₀`, `q`) | [`Defs.lean`](Papers/arxiv_2012_05364/Defs.lean) | `NBVFun`, `IsAC0`, `heavisideQ`, `expInt` |
| §4, §4.1 (`⟨k, ψ⟩`) | [`Stieltjes.lean`](Papers/arxiv_2012_05364/Stieltjes.lean) | `NBVFun.stieltjesMeasure`, `nbvPairing`, `norm_nbvPairing_le`, `nbvPairing_eq_integral_deriv`, `nbvPairing_heavisideQ` |
| §3 (`V`, `C₀`, `D(C₀)`) | [`Volterra.lean`](Papers/arxiv_2012_05364/Volterra.lean) | `constL1`, `volterraOfIntegrable`, `volterraContOp`, `volterraCont`, `volterraNBV`, `volterraLp`, `C0Set`, `C0Domain` |
| §2.1–2.3, §3, App. A | [`SemigroupAndModels.lean`](Papers/arxiv_2012_05364/SemigroupAndModels.lean) | `transSemigroup`, `transSemigroup_tendsto_of_isAC0`, `closure_C0Domain_eq_AC0`, `integratedState`, `eq_add_heavisideQ_of_mem_C0Set`, `sirsRHS`, `gammaKernel`, `blowfliesRHS`, `blowfliesEquiv_prop`, `blowfliesEquiv_converse`, `cannibalismRHS` |
| §3.1–3.2 (Thms 1–2) | [`Discretization.lean`](Papers/arxiv_2012_05364/Discretization.lean) | `CollocMesh`, `chebMesh`, `augBasis`, `innerBasis`, `liftNBV`, `restrictNodes`, `diffMatrix`, `diffOp`, `evalPolyDerivative`, `discrRHS`, `equil_correspondence`, `linearization_commutes_discretization`, `fderiv_odeRHS_eq` |
| §4 (`\mathcal{L}_{M-1}`, `(I - λV)⁻¹`) | [`InterpolationAndPerturbation.lean`](Papers/arxiv_2012_05364/InterpolationAndPerturbation.lean) | `innerLebesgueConst`, `HasSublinearLebesgue`, `hasSublinearLebesgue_chebMesh`, `innerInterpOp`, `norm_sub_innerInterpOp_le_of_lipschitzWith`, `oneSubLambdaVolterraInv`, `oneSubLambdaVolterraCLE`, `perturbationOp`, `exists_uniform_perturbation_bound`, `notMem_spectrum_diffOp_of_perturbationInvertible` |
| §4.1 (Lemmas 3–4) | [`ResolventConvergence.lean`](Papers/arxiv_2012_05364/ResolventConvergence.lean) | `resolventNBV`, `psiLambda`, `etaLambda`, `collocResolventVec`, `collocResolventPoly`, `lemma3_resolvent_bound`, `lemma4_psiLambda_bound`, `analyticOnNhd_collocResolventVec`, `analyticOnNhd_collocResolventPoly` |
| §4, §4.2 (Lemma 5, Thms 6–7) | [`CharacteristicRoots.lean`](Papers/arxiv_2012_05364/CharacteristicRoots.lean) | `charVec`, `charFn`, `discrCharFn`, `lemma5_discr_charEq`, `thm6_charFn_uniform_convergence`, `thm7_charRoots_convergence`, `charFn_eq_zero_of_tendsto_discrCharFn_root`, `norm_sub_innerInterpOp_etaC_chebMesh_le`, `erratum_bound_modulus_innerInterpOp` |
| App. B (`app:cheb_zeros`) | [`ChebyshevAppendix.lean`](Papers/arxiv_2012_05364/ChebyshevAppendix.lean) | `chebZeroNode`, `chebZeroNode_eq_sin`, `nodalPoly_chebZeroNode`, `chebBaryWeight`, `augChebNodes`, `augChebBaryWeight`, `lagrangeDiffMatrix`, `shiftedAugChebNodes`, `fejerWeight`, `fejerWeight_exact`, `shiftedFejerWeight_exact`, and Appendix B counterexamples |
| Umbrella export | [`../arxiv-2012.05364.lean`](Papers/arxiv_2012_05364/) | Re-exports all nine submodules under `Papers.arxiv_2012_05364` |

## Formalization Notes

This document records three formula discrepancies and one set of explicit analytic hypotheses encountered when formalizing the compiled LaTeX source (`RE_pseudo_revision_arxiv.tex`, `arXiv:2012.05364`), together with Lean 4 counterexamples on genuine mathematical carriers and the repaired statements used in the formalization.

---

### 1. Alternating sign in Chebyshev barycentric weights `w_j` and `w^+_j`

- **Source location**: Appendix B, `RE_pseudo_revision_arxiv.tex`, lines 1530–1532 (eq. (B.3)) and line 1554 (`w^+_j`).
- **Discrepancy**: For the 1-indexed Chebyshev zeros $x_j = \cos\left(\frac{2j-1}{2M}\pi\right)$ ($j = 1, \dots, M$), the preprint writes
  $$w_j = \frac{2^{M-1}}{M} (-1)^j \sin\left(\frac{2j-1}{2M}\pi\right), \qquad w^+_j = \frac{w_j}{x_j - 1} = \frac{2^{M-1}}{M}\frac{(-1)^j}{x_j - 1}\sin\left(\frac{2j-1}{2M}\pi\right),$$
  together with $w^+_0 = K = \prod_{k=1}^M (1 - x_k)^{-1} = 2^{M-1}$. Because the nodes satisfy $1 > x_1 > \dots > x_M > -1$, the true barycentric weight $w_j = \ell'(x_j)^{-1} = \prod_{k \neq j} (x_j - x_k)^{-1}$ is positive at $j = 1$ (since all $M - 1$ factors $x_1 - x_k$ are positive), whereas $(-1)^j$ gives $w_1 < 0$ and reverses the sign of every $w_j$. The correct 1-indexed sign factor is $(-1)^{j-1}$ (equivalently $(-1)^j$ in 0-based indexing $j \in \{0, \dots, M - 1\}$). Although a common sign cancels in the unaugmented ratio (B.2), preserving $w^+_0 = +K$ while flipping all $w^+_j$ breaks the augmented barycentric interpolant on $\{1\} \cup \{x_1, \dots, x_M\}$.
- **Lean counterexamples** (`Papers/arxiv-2012.05364/ChebyshevAppendix.lean`):
  - `Papers.arxiv_2012_05364.erratum_wj_mismatch`: at $M = 1$, $j = 0$ (0-based), `paperBaryWeight 1 0 = -1`, whereas `Lagrange.barycentricWeight Finset.univ (chebyshevZeroNode 0) 0 = 1`.
  - `Papers.arxiv_2012_05364.erratum_wj_plus_interpolant`: on the augmented nodes `![1, 0]` ($M = 1$) with values `![1, 0]`, second-form barycentric interpolation with `Fin.cons 1 (paperAugBaryWeight 1)` yields `2 / 3` at $x = 2$, whereas the true Lagrange interpolant evaluates to `2`.
- **Repaired formalization**: `chebBaryWeight`, `barycentricWeight_chebZeroNode`, `barycentricInterpolate_chebBaryWeight`, `augChebBaryWeight`, `barycentricWeight_augChebNodes`, and `barycentricWeight_shiftedAugChebNodes` in `Papers/arxiv-2012.05364/ChebyshevAppendix.lean`.

---

### 2. Missing factor of `2` in Fejér first-rule quadrature angle `ξ_k`

- **Source location**: Appendix B, `RE_pseudo_revision_arxiv.tex`, lines 1566–1568.
- **Discrepancy**: The preprint defines the Fejér first-rule quadrature weights at the Chebyshev zeros (B.1) by
  $$q_k = \frac{2}{M} \left(1 - 2\sum_{j=1}^{\lfloor M/2 \rfloor} \frac{\cos 2 j \xi_k}{4j^2 - 1}\right), \qquad \xi_k = \frac{(2k - 1)\pi}{M}$$
  (also printing `j = 1, ..., M` for the outer index range alongside `q_k`). Compared with (B.1) (line 1506), where the cosine argument is $\frac{2k-1}{2M}\pi$, the denominator in $\xi_k$ should be $2M$ rather than $M$. With $\xi_k = \frac{(2k-1)\pi}{M}$, the quadrature rule already fails to integrate quadratic polynomials exactly.
- **Lean counterexample** (`Papers/arxiv-2012.05364/ChebyshevAppendix.lean`):
  - `Papers.arxiv_2012_05364.erratum_fejer_quadrature`: at $M = 3$, applying `paperFejerWeight 3` to $x^2$ on `chebyshevZeroNode 2` gives `4 / 3`, whereas `∫ x in (-1 : ℝ)..1, x ^ 2 = 2 / 3`.
- **Repaired formalization**: `fejerWeight`, `fejerWeight_eval_T_exact`, `fejerWeight_exact` (exactness for all polynomials of degree $< M$), and `shiftedFejerWeight_exact` in `Papers/arxiv-2012.05364/ChebyshevAppendix.lean`.

---

### 3. Derivative order and exponent of `|λ|` in the interpolation remainder bound (4.25)

- **Source location**: Section 4.2, `RE_pseudo_revision_arxiv.tex`, line 1082, eq. (4.25).
- **Discrepancy**: For polynomial interpolation of $\psi_\lambda'(\theta) = e^{\lambda\theta}$ at $M$ nodes in $[-\tau, 0]$, the preprint states
  $$\|(I - \mathcal{L}_{M-1})\psi_\lambda'\|_\infty \le \frac{\tau^M \|\psi_\lambda^{(M)}\|_\infty}{M!} \le \frac{\tau^M |\lambda|^{M-1} \max\{\mathrm{e}^{-\tau \Re \lambda}, 1\}}{M!}.$$
  Because Cauchy's remainder theorem for degree-$(M - 1)$ interpolation of $\psi_\lambda'$ requires the $M$-th derivative of $\psi_\lambda'$, the bound involves $\|(\psi_\lambda')^{(M)}\|_\infty = \|\psi_\lambda^{(M+1)}\|_\infty \le |\lambda|^M \max\{\mathrm{e}^{-\tau \Re \lambda}, 1\}$, with $|\lambda|^M$ rather than $|\lambda|^{M-1}$ (consistent with (4.17) at line 909, where $|\lambda|^M$ appears on the right-hand side). Even on the Chebyshev zero mesh (3.11) (where the nodal product bound sharpens $\tau^M$ to $2(\tau/4)^M$), the claimed $|\lambda|^{M-1}$ bound fails when $|\lambda|$ is large relative to $M$ and $1/\tau$.
- **Lean counterexamples**:
  - `Papers.arxiv_2012_05364.erratum_bound_modulus_claimed_bounds` and `Papers.arxiv_2012_05364.erratum_bound_modulus_counterexample` (`Papers/arxiv-2012.05364/ChebyshevAppendix.lean`), and `Papers.arxiv_2012_05364.erratum_bound_modulus_innerInterpOp` (`Papers/arxiv-2012.05364/CharacteristicRoots.lean`): for $M = 2$, $\tau = 1/1000$, $\lambda = 10$ on the Chebyshev zero mesh `chebMesh 2`, $\psi_\lambda' = \eta_\lambda$ on $(-\tau, 0)$, both $\tau^2 \|\eta_\lambda'\|_\infty / 2!$ and $\tau^2 |\lambda|^{2-1}\max\{\mathrm{e}^{-\tau\Re\lambda}, 1\}/2!$ equal $\tau^2 \cdot 10 / 2$, yet $\|(I - \mathcal{L}_1)\eta_\lambda\|_\infty$ strictly exceeds $\tau^2 \cdot 10 / 2$.
- **Repaired formalization**: `Papers.arxiv_2012_05364.norm_sub_innerInterpOp_etaC_chebMesh_le` (`Papers/arxiv-2012.05364/CharacteristicRoots.lean`), proving
  $$\|(1 - \mathrm{innerInterpOp}\ (\mathrm{chebMesh}\ M)\ \mathbb{C})\ (\mathrm{etaC}\ \tau\ \lambda)\| \le \frac{2 (\tau / 4)^M \|\lambda\|^M \max(\mathrm{e}^{-\tau \Re \lambda}, 1)}{M!}.$$

---

### 4. Explicit analytic hypotheses in Proposition 8 (Nicholson's blowflies DDE–RE equivalence)

- **Source location**: Appendix A and Section 2.2, `RE_pseudo_revision_arxiv.tex`, eqs. (2.3), (A.1)–(A.2).
- **Clarification**: The preprint writes Nicholson's blowflies DDE (2.3) for $t > 0$ while integrating from $-\infty$ to $t$ in Appendix A without explicitly stating the global domain, decay, integrability, and continuity hypotheses required for the improper integrals and differentiation under the integral sign. In `Papers/arxiv-2012.05364/SemigroupAndModels.lean`, `blowfliesEquiv_prop` and `blowfliesEquiv_converse` make these standard analytic guards explicit:
  1. **Global-on-$\mathbb{R}$ domain**: `hA_deriv` assumes the DDE holds for all $t \in \mathbb{R}$ (in `blowfliesEquiv_prop`), and `hb_sol` assumes the RE holds for all $t \in \mathbb{R}$ (in `blowfliesEquiv_converse`).
  2. **Vanishing-past boundary condition**: `hA_lim : Tendsto (fun s ↦ Real.exp (μ * s) * A s) atBot (𝓝 0)` in `blowfliesEquiv_prop`, which is mathematically necessary for the integrating-factor step (for $\beta_0 = 0, \mu = 1$, $A(t) = e^{-t}$ solves the DDE but violates the integral representation).
  3. **Improper integrability on $(1, \infty)$**: `hb_int` assumes `IntegrableOn` on `Set.Ioi 1` for the weighted history integrals in both directions.
  4. **Continuity of $b$**: `hb_cont : Continuous b` in `blowfliesEquiv_converse` justifies differentiating $A(t) = c \int_1^\infty b(t - \eta) e^{-\mu \eta}\,\mathrm{d}\eta$ via the Fundamental Theorem of Calculus.
