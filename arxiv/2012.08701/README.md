# Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation, and Integration (`arXiv:2012.08701`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, constructions, and proofs in Cory V. Frontin, Gage S. Walters, Freddie D. Witherden, Carl W. Lee, David M. Williams, and David L. Darmofal, *Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation, and Integration* (`arXiv:2012.08701`, `main.tex`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2012.08701`) during formalization, together with their compiling counterexamples and amended theorems in `Papers/arxiv-2012.08701/`.

### 1. Pentatope PKDO Orthonormal Basis Prefactor (`Section 3.5`, line 549)

- **Source location**: `main.tex`, Section 3.5 (*Pentatope*), line 549.
- **Printed statement**: The modal orthonormal basis functions on the engineering reference pentatope $\Omega \subset [-1, 1]^4$ (defined at lines 541–544 with volume $|\Omega| = \frac{2}{3}$) are printed with normalizing prefactor $4$:
  $$\psi_{ijkq}(\boldsymbol{x}) = 4\,\hat{P}_i(a)\,\hat{P}_j^{(2i+1,0)}(b)\,\hat{P}_k^{(2i+2j+2,0)}(c)\,\hat{P}_q^{(2i+2j+2k+3,0)}(d)\,(1-b)^i\,(1-c)^{i+j}\,(1-d)^{i+j+k},$$
  subject to the $L^2$-orthonormality condition $\int_{\Omega} \psi_{ijkq}(\boldsymbol{x})\,\psi_{rstv}(\boldsymbol{x})\,d\boldsymbol{x} = \delta_{ir}\delta_{js}\delta_{kt}\delta_{qv}$ stated in Section 3.2 (line 389).
- **Note**: With prefactor $4$, the constant mode $(i, j, k, q) = (0, 0, 0, 0)$ evaluates identically to
  $$4 \cdot \frac{1}{\sqrt{2}} \cdot \frac{1}{\sqrt{2}} \cdot \frac{1}{\sqrt{8/3}} \cdot \frac{1}{\sqrt{4}} = \sqrt{\frac{3}{8}},$$
  so its squared $L^2$ integral over the volume-$\frac{2}{3}$ reference pentatope is $\frac{2}{3} \cdot \frac{3}{8} = \frac{1}{4} \neq 1$. Under the Duffy/collapsed pullback onto $[-1, 1]^4$, the Jacobian determinant is $\frac{1}{64}(1-b)(1-c)^2(1-d)^3$, whose constant factor $\frac{1}{64}$ requires prefactor $\sqrt{64} = 8$ rather than $4$.
- **Counterexample and repair (`Papers/arxiv-2012.08701/OrthonormalBases.lean`)**:
  - `Papers.arxiv_2012_08701.pentatopeBasisPaperErratum` defines the basis with the printed prefactor $4$, and `Papers.arxiv_2012_08701.pentatopeBasisPaperErratum_not_orthonormal` proves $\int_{\text{refPentatope}} \psi^{\mathrm{err}}_{0000}(\boldsymbol{x})^2\,d\boldsymbol{x} = \frac{1}{4} \neq 1$.
  - `Papers.arxiv_2012_08701.pentatopeBasis` uses the repaired prefactor $8$, and `Papers.arxiv_2012_08701.pentatopeBasis_orthonormal` proves $\int_{\text{refPentatope}} \psi_{ijkq}(\boldsymbol{x})\,\psi_{rstv}(\boldsymbol{x})\,d\boldsymbol{x} = \delta_{ir}\delta_{js}\delta_{kt}\delta_{qv}$ for all $i, j, k, q, r, s, t, v \in \mathbb{N}$.

### 2. Tetrahedral Prism Monomial Integral Formula (`Section 6.1`, line 777)

- **Source location**: `main.tex`, Section 6.1 (*Integration of polynomial functions on solitary elements*), line 777.
- **Printed statement**: For a monomial $g_{rstv}(\boldsymbol{x}) = x_1^r x_2^s x_3^t x_4^v$ on the unit tetrahedral prism $\kappa = \Delta_3 \times [0, 1]$, the exact integral $I_{g_{rstv}} = \int_{\kappa} g_{rstv}(\boldsymbol{x})\,d\boldsymbol{x}$ is printed as
  $$I_{g_{rstv}} = \frac{s!\,t!\,v!}{(r+1)(s+t+v+3)!}.$$
- **Note**: Throughout the paper (Section 3.4, line 473, and Section 6.2, line 813), the first three coordinates $(x_1, x_2, x_3)$ span the standard $3$-simplex $\Delta_3$ and the fourth coordinate $x_4$ is the prismatic interval $[0, 1]$. Consequently, the prismatic exponent is $v$ (paired with $x_4$), whereas the printed formula exchanges the roles of $r$ and $v$.
- **Counterexample and repair (`Papers/arxiv-2012.08701/QuadratureExperiments.lean`)**:
  - `Papers.arxiv_2012_08701.tetPrismMonomialPaperFormula` encodes the printed formula, and `Papers.arxiv_2012_08701.tetPrism_monomial_erratum_counterexample` proves that at $(r, s, t, v) = (1, 0, 0, 0)$ the exact integral over `polytopePrism (stdSimplex 3)` equals $\frac{1}{24}$, whereas the printed formula evaluates to $\frac{1}{12} \neq \frac{1}{24}$.
  - `Papers.arxiv_2012_08701.setIntegral_unitTetPrism_monomial` proves the corrected identity
    $$\int_{\Delta_3 \times [0, 1]} x_1^r x_2^s x_3^t x_4^v\,d\boldsymbol{x} = \frac{r!\,s!\,t!}{(v+1)(r+s+t+3)!}$$
    for all $r, s, t, v \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Foundations of space-time finite element methods: polytopes, interpolation, and integration*
- **Author(s)**: Cory V. Frontin, Gage S. Walters, Freddie D. Witherden, Carl W. Lee, David M. Williams, David L. Darmofal
- **Copyright**: Copyright © 2020 Cory V. Frontin, Gage S. Walters, Freddie D. Witherden, Carl W. Lee, David M. Williams, David L. Darmofal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.08701 (`arXiv:2012.08701`); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - **Section 2 (0/1-polytope degeneration sequences)**: Recursive vertex-removal sequences from the unit $d$-cube $I^d$ to the standard $d$-simplex passing through the prism over the $(d-1)$-simplex at step $2^d - 2d$, low-dimensional tables (Tables 1 and 2), and combinatorial inequivalence of the 4D decreasing binary sequence to the tetrahedral prism.
  - **Section 3 (Reference elements, PKDO bases, and symmetry groups)**: Engineering reference tesseract $[-1, 1]^4$ (volume $16$), tetrahedral prism (volume $8/3$), and pentatope (volume $2/3$); barycentric-to-Cartesian transformations; modal orthonormal PKDO polynomial bases, degree-of-freedom counts, and full $L^2$-orthonormality; and complete symmetry group cardinalities ($384$, $48$, $120$) and orbital classifications ($12$, $10$, $7$ orbits).
  - **Sections 4–5 (Symmetric quadrature rules and Duffy transformation)**: Polynomial/monomial exactness equivalence, PKDO basis moment identities, orbital decompositions and parameter reductions (including the $N_p = 61$ pentatope decompositions), weight-positivity penalty and affine separability, tensor-product Gauss–Legendre rules, the 3D+1D Duffy transformation on the pentatope, central-symmetry odd-function exactness and even-to-odd degree upgrades, and point-count, positivity, interiority, and weight-sum properties of the Table 4 degree-`9`, `151`-point pentatope quadrature rule.
  - **Section 6 (Solitary-element monomial integrals and multi-element convergence)**: Exact Beta/simplex monomial integration formulas on $[0, 1]^4$, $\Delta_3 \times [0, 1]$, and $\Delta_4$; polynomial quadrature exactness for $\mathcal{P} \le \mathcal{Q}$; multi-element grid counts ($m^4$, $3!m^4$, $4!m^4$), characteristic grid lengths $h$, $C^\infty$ regularity of the transcendental test functions $f_1, f_2, f_3$, and composite $O(h^{\mathcal{Q}+1})$ quadrature error bounds.
- **External numerical runs**: Empirical floating-point quadrature error plots (Figures 7–15) and the external C++ numerical optimization (`polyquad`) used to generate the supplemental quadruple-precision node/weight tables summarized in Table 3 are computational/empirical outputs outside symbolic theorem proving; the explicit rational parameters of Table 4 and the theoretical $O(h^{\mathcal{Q}+1})$ error estimates are verified directly.
- **Source statement discrepancies**: Two formula discrepancies in `main.tex` (the pentatope basis normalizing prefactor at line 549 and the tetrahedral prism monomial integral exponents at line 777) are documented with compiling counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

| Module | Source Section | Summary |
|:--- |:--- |:--- |
| [`Papers/arxiv-2012.08701.lean`](Papers/arxiv_2012_08701/) | All | Top-level re-export umbrella for `Papers.arxiv_2012_08701` |
| [`PolytopeSequences.lean`](Papers/arxiv_2012_08701/PolytopeSequences.lean) | Section 2 | Unit $d$-cube, standard $d$-simplex, `0/1`-polytopes, prism recursion, first degeneration sequence, and Table 1 |
| [`BinarySequences.lean`](Papers/arxiv_2012_08701/BinarySequences.lean) | Section 2 | Decreasing binary sequence, Table 2 comparisons, and 4D combinatorial inequivalence to the tetrahedral prism |
| [`JacobiAndTaylor.lean`](Papers/arxiv_2012_08701/JacobiAndTaylor.lean) | Sections 3 & 6 | 1D orthonormal Jacobi normalizations, homogenized polynomial substitution, and multivariate Taylor bounds |
| [`ReferenceElements.lean`](Papers/arxiv_2012_08701/ReferenceElements.lean) | Section 3 | Reference tesseract, tetrahedral prism, and pentatope domains, iterated volumes, collapsed pullbacks, and barycentric maps |
| [`OrthonormalBases.lean`](Papers/arxiv_2012_08701/OrthonormalBases.lean) | Section 3 | PKDO orthonormal polynomial bases, DOF counts, `L²`-orthonormality, and Section 3.5 prefactor counterexample |
| [`SymmetryGroups.lean`](Papers/arxiv_2012_08701/SymmetryGroups.lean) | Section 3 | Symmetry groups (`384`, `48`, `120`) and orbital classifications (`12`, `10`, `7` orbits) on the 4D reference elements |
| [`QuadratureRules.lean`](Papers/arxiv_2012_08701/QuadratureRules.lean) | Sections 4–5 | Moment matching, orbital reductions, weight penalty, Gauss–Legendre & Duffy rules, central symmetry, and Table 4 rule |
| [`QuadratureExperiments.lean`](Papers/arxiv_2012_08701/QuadratureExperiments.lean) | Section 6 | Monomial integrals, Section 6.1 prism counterexample, multi-element grids, test functions `f₁`–`f₃`, and `O(h^{𝒬+1})` bounds |

## Building & Checking

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2012_08701'
```
