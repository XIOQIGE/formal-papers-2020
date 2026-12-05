# Dynamical Systems and Markov Chains (`arXiv:2012.12442v1`)

Lean 4 formalization of Ricardo Frumento, *Dynamical Systems and Markov Chains*
(`arXiv:2012.12442v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), zero `sorry`, and zero external megatheorem or conditional conjecture hypotheses.

## Formalization Notes

The notes below record one mathematical statement discrepancy encountered while formalizing Ricardo
Frumento, *Dynamical Systems and Markov Chains*, `arXiv:2012.12442v1`
(https://arxiv.org/abs/2012.12442, December 2020) under standard Lean axioms.

---

### Item 1 — Euclidean Non-Orthogonality of the Eigenvectors and Oblique vs. Orthogonal Projection onto the Unit Eigenspace

#### Source Location

- **Version**: `arXiv:2012.12442v1` (`main.tex`)
- **Section 4 (Discussion), paragraph 2, lines 91–93**:
  > *"Observing the characteristics of the stochastic matrix like the eigenvectors, it is important
  > to note that they are orthogonal, meaning they form an orthogonal basis for $\Re^2$ and every
  > initial state vector can be written as a linear combination of them. Therefore, once every
  > initial state vector is written following the equation used to find $\textbf{x}_0$ and
  > $\textbf{x}_k$ it is even more clear to where the long-term behavior is going, to the orthogonal
  > projection of the initial state vector onto the eigenspace of the eigenvector associated with
  > the eigenvalue $1$."*
- **Section 5 (Conclusion), lines 96–97**:
  > *"For this project, it was only a matter of finding the orthogonal projection onto the
  > eigenspace of one of the eigenvectors..."*

#### Note

In Section 3.2 (`main.tex`, line 76), the concrete column-stochastic transition matrix and its
eigenvectors for $\lambda_1 = 1$ and $\lambda_2 = 0.7$ are
$$
A = \begin{bmatrix} 0.8 & 0.1 \\ 0.2 & 0.9 \end{bmatrix}, \qquad
\mathbf{v}_1 = \begin{bmatrix} 1 \\ 2 \end{bmatrix}, \qquad
\mathbf{v}_2 = \begin{bmatrix} -1 \\ 1 \end{bmatrix}.
$$
Because $A$ is non-symmetric ($A_{0,1} = 0.1 \neq 0.2 = A_{1,0}$), its eigenspaces need not be
orthogonal with respect to the standard Euclidean dot product on $\mathbb{R}^2$. Evaluating the
standard Euclidean inner product gives
$$
\langle \mathbf{v}_1, \mathbf{v}_2 \rangle_{\mathbb{R}^2} = 1 \cdot (-1) + 2 \cdot 1 = 1 \neq 0,
$$
and for the unit-norm eigenvectors reported by `[V, D] = eig(A)` in Appendix A (`main.tex`,
lines 117–120),
$$
\hat{\mathbf{v}}_2 = \frac{1}{\sqrt{2}}\begin{bmatrix} -1 \\ 1 \end{bmatrix}, \qquad
\hat{\mathbf{v}}_1 = -\frac{1}{\sqrt{5}}\begin{bmatrix} 1 \\ 2 \end{bmatrix}, \qquad
\langle \hat{\mathbf{v}}_1, \hat{\mathbf{v}}_2 \rangle_{\mathbb{R}^2} = -\frac{1}{\sqrt{10}} \neq 0.
$$

Consequently, for an initial state $\mathbf{x}_0 = (x_0, x_1)^T = c_1(\mathbf{x}_0)\mathbf{v}_1 +
c_2(\mathbf{x}_0)\mathbf{v}_2$, the true steady-state limit established in Section 3.2 is the
**oblique** spectral projection onto $\mathrm{span}_{\mathbb{R}}\{\mathbf{v}_1\}$ along
$\mathrm{span}_{\mathbb{R}}\{\mathbf{v}_2\}$,
$$
\lim_{k \to \infty} A^k \mathbf{x}_0 = c_1(\mathbf{x}_0)\mathbf{v}_1
= \frac{x_0 + x_1}{3}\begin{bmatrix} 1 \\ 2 \end{bmatrix},
$$
whereas the standard Euclidean orthogonal projection onto
$E_1 = \mathrm{span}_{\mathbb{R}}\{\mathbf{v}_1\}$ is
$$
P_{E_1}^{\perp}(\mathbf{x}_0)
= \frac{\langle \mathbf{v}_1, \mathbf{x}_0 \rangle}{\|\mathbf{v}_1\|^2}\mathbf{v}_1
= \frac{x_0 + 2 x_1}{5}\begin{bmatrix} 1 \\ 2 \end{bmatrix}
= c_1(\mathbf{x}_0)\mathbf{v}_1 + \frac{c_2(\mathbf{x}_0)}{5}\mathbf{v}_1.
$$
These two vectors agree if and only if $c_2(\mathbf{x}_0) = (x_1 - 2 x_0)/3 = 0$, i.e., if and only
if $\mathbf{x}_0$ already lies in $E_1$.

#### Verified Lean Counterexamples on Intended-Domain States

In `Papers/arxiv_2012_12442/SpectralProjection.lean` (under `namespace Papers.arxiv_2012_12442`),
this discrepancy is verified both on the paper's own worked initial states $\mathbf{q}, \mathbf{r},
\mathbf{s}$ from Section 3.2 and on a genuine Markov probability distribution on the standard
simplex:

1. **Non-orthogonality of eigenvectors**:
   - `inner_steadyEigenvector_decayEigenvector`:
     `⟪steadyEigenvector, decayEigenvector⟫_ℝ = 1`
   - `inner_steadyEigenvector_decayEigenvector_ne_zero`:
     `⟪steadyEigenvector, decayEigenvector⟫_ℝ ≠ 0`
   - `inner_matlabSteadyEigenvector_matlabDecayEigenvector`:
     `⟪matlabSteadyEigenvector, matlabDecayEigenvector⟫_ℝ = -(Real.sqrt 10)⁻¹`
2. **Worked Section 3.2 trajectories (`initQ`, `initR`, `initS`)**:
   - For $\mathbf{q} = (-6, 6)^T$: $\lim_{k \to \infty} A^k \mathbf{q} = (0, 0)^T$, whereas
     $P_{E_1}^{\perp}(\mathbf{q}) = (6/5, 12/5)^T \neq (0, 0)^T$
     (`starProjection_steadyEigenspace_initQ`,
     `not_tendsto_euclideanOrbit_transitionMatrix_starProjection_initQ`).
   - For $\mathbf{r} = (7, 2)^T$: $\lim_{k \to \infty} A^k \mathbf{r} = (3, 6)^T$, whereas
     $P_{E_1}^{\perp}(\mathbf{r}) = (11/5, 22/5)^T \neq (3, 6)^T$
     (`starProjection_steadyEigenspace_initR`,
     `not_tendsto_euclideanOrbit_transitionMatrix_starProjection_initR`).
   - For $\mathbf{s} = (-5, -4)^T$: $\lim_{k \to \infty} A^k \mathbf{s} = (-3, -6)^T$, whereas
     $P_{E_1}^{\perp}(\mathbf{s}) = (-13/5, -26/5)^T \neq (-3, -6)^T$
     (`starProjection_steadyEigenspace_initS`,
     `not_tendsto_euclideanOrbit_transitionMatrix_starProjection_initS`).
3. **Genuine Markov probability state (`pureStateZero := !₂[1, 0]`)**:
   - `pureStateZero_nonneg` and `sum_pureStateZero` verify that $\mathbf{e}_0 = (1, 0)^T$ is a
     probability distribution ($\forall i,\, 0 \le (\mathbf{e}_0)_i$ and
     $\sum_i (\mathbf{e}_0)_i = 1$).
   - Its Markov orbit converges to the unique stationary probability distribution
     $\boldsymbol{\pi} = (1/3, 2/3)^T$ (`tendsto_euclideanOrbit_transitionMatrix_pureStateZero`),
     whereas its Euclidean orthogonal projection onto $E_1$ is $(1/5, 2/5)^T$
     (`starProjection_steadyEigenspace_pureStateZero`), whose coordinates sum to $3/5 \neq 1$
     (`sum_starProjection_steadyEigenspace_pureStateZero_ne_one`), so the orbit does not converge to
     `steadyEigenspace.starProjection pureStateZero`
     (`not_tendsto_euclideanOrbit_transitionMatrix_starProjection_pureStateZero`).

#### Sharp Amended Statements Formalized

Three complementary sharp formulations are proved under standard Lean axioms:

1. **General Euclidean orthogonality criterion (`LinearEvolution.lean`)**:
   - `forall_eigenbasis_term_eq_starProjection_iff`: for any basis $b$ of a real inner product
     space, $b.\mathrm{repr}\,x_0\,i_0 \bullet b\,i_0 =
     (\mathrm{span}_{\mathbb{R}}\{b\,i_0\}).\mathrm{starProjection}\,x_0$ holds for all $x_0$ if
     and only if $\langle b\,i_0, b\,j \rangle_{\mathbb{R}} = 0$ for all $j \ne i_0$.
   - `symmStochasticMatrix` and `tendsto_euclideanOrbit_symmStochasticMatrix_starProjection`
     (`SpectralProjection.lean`) instantiate this positive case on the symmetric doubly-stochastic
     Markov matrix $\begin{bmatrix} 17/20 & 3/20 \\ 3/20 & 17/20 \end{bmatrix}$ sharing eigenvalues
     $\{1, 7/10\}$ with $A$.
2. **Oblique spectral projection (`SpectralProjection.lean`)**:
   - `steadySpectralProj` is the idempotent linear projection onto `steadyEigenspace` with kernel
     equal to the $(7/10)$-eigenspace (`range_steadySpectralProj`, `ker_steadySpectralProj`), and
     `tendsto_euclideanOrbit_transitionMatrix_steadySpectralProj` proves
     $\lim_{k \to \infty} A^k \mathbf{x}_0 = \mathrm{steadySpectralProj}(\mathbf{x}_0)$ for every
     $\mathbf{x}_0 \in \mathbb{R}^2$.
3. **Detailed-balance $\boldsymbol{\pi}^{-1}$-weighted inner product (`SpectralProjection.lean`)**:
   - Because every two-state chain with positive transition probabilities is reversible with respect
     to its stationary distribution $\boldsymbol{\pi} = (1/3, 2/3)^T$
     (`transitionMatrix_detailed_balance`), equipping $\mathbb{R}^2$ with the weighted inner product
     $$
     \langle \mathbf{x}, \mathbf{y} \rangle_{\boldsymbol{\pi}^{-1}}
     = \sum_{i=0}^1 \frac{x_i y_i}{\pi_i} = 3 x_0 y_0 + \frac{3}{2} x_1 y_1
     $$
     (`stationaryInner`) makes $A$ self-adjoint (`stationaryInner_toEuclideanLin_transitionMatrix`),
     renders $\mathbf{v}_1$ and $\mathbf{v}_2$ genuinely orthogonal
     (`stationaryInner_steadyEigenvector_decayEigenvector:
     stationaryInner steadyEigenvector decayEigenvector = 0`), and characterizes the steady-state
     limit `steadySpectralProj x₀` as the unique $\langle \cdot, \cdot
     \rangle_{\boldsymbol{\pi}^{-1}}$-orthogonal projection and strict variational minimizer onto
     `steadyEigenspace` (`eq_steadySpectralProj_iff_stationaryInner_eq_zero`,
     `stationaryInner_sub_steadySpectralProj_lt`).

## Source & Attribution

- **Title**: *Dynamical Systems and Markov Chains*
- **Author(s)**: Ricardo Frumento
- **Copyright**: Copyright © 2020 Ricardo Frumento (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.12442 (`arXiv:2012.12442v1`); arXiv math.DS (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, derivation, numerical computation, trajectory example, and asymptotic
claim in `arXiv:2012.12442v1` (Sections 2–5 and Appendix A) is formalized under
`namespace Papers.arxiv_2012_12442`:

1. **General discrete-time linear and Markov evolution (Sections 2 & 3.1)**:
   - Discrete difference recurrence $\mathbf{x}_{k+1} = A \mathbf{x}_k$ (`linearOrbit` on `n → R`
     and `euclideanOrbit` on `EuclideanSpace ℝ n`), matrix-power evolution
     $\mathbf{x}_k = A^k \mathbf{x}_0$, column-stochastic total-mass conservation, and preservation
     of probability distributions (`Matrix.colStochastic`).
   - Eigenbasis expansion $\mathbf{x}_0 = \sum_j c_j \mathbf{v}_j$, closed-form $k$-step formula
     $\mathbf{x}_k = \sum_j (c_j \mu_j^k) \mathbf{v}_j$, and asymptotic convergence
     $\mathbf{x}_k \to c_{i_0} \mathbf{v}_{i_0}$ as $k \to \infty$ when $\mu_{i_0} = 1$ and
     $|\mu_j| < 1$ for $j \ne i_0$.
   - General characterization `forall_eigenbasis_term_eq_starProjection_iff` proving that the
     coordinate projection $x_0 \mapsto (b.\mathrm{repr}\,x_0\,i_0) \bullet b\,i_0$ agrees with the
     Euclidean orthogonal projection `Submodule.starProjection` onto
     $\mathrm{span}_{\mathbb{R}}\{b\,i_0\}$ for all $x_0$ if and only if
     $\langle b\,i_0, b\,j \rangle_{\mathbb{R}} = 0$ for every $j \ne i_0$.

2. **Concrete two-state Markov chain, MATLAB spectral decomposition, and worked trajectories
   (Section 3.2 & Appendix A)**:
   - Transition matrix $A = \begin{bmatrix} 4/5 & 1/10 \\ 1/5 & 9/10 \end{bmatrix}$
     (`transitionMatrix`), characteristic polynomial $\det(A - \mu I) = (\mu - 1)(\mu - 7/10)$,
     exact eigenvalues $\{1, 7/10\}$, spectral gap bounds $7/10 \in (0, 1)$ and $|7/10| < 1$,
     eigenvectors $\mathbf{v}_1 = (1, 2)^T$ and $\mathbf{v}_2 = (-1, 1)^T$, and one-dimensional
     eigenspace identifications.
   - Unit-norm eigenvectors `matlabDecayEigenvector` and `matlabSteadyEigenvector` with strict
     $10^{-4}$ interval bounds matching Appendix A's `[V, D] = eig(A)` output.
   - Explicit eigenbasis `twoStateEigenbasis` with coordinates $c_1(\mathbf{x}) = (x_0 + x_1)/3$ and
     $c_2(\mathbf{x}) = (x_1 - 2 x_0)/3$, unique unit-sum stationary distribution
     $\boldsymbol{\pi} = (1/3, 2/3)^T$ (`stationaryProbVec`), and exact step-$1$, step-$k$,
     step-$15$ four-decimal enclosures (`< 5 × 10⁻⁵`), and $k \to \infty$ limits for the worked
     initial vectors $\mathbf{p} = (2, 4)^T$, $\mathbf{q} = (-6, 6)^T$, $\mathbf{r} = (7, 2)^T$, and
     $\mathbf{s} = (-5, -4)^T$.

3. **Trajectory geometry, Section 4 projection discrepancy, and repaired characterizations
   (Sections 4 & 5)**:
   - Affine decay along $\mathbf{v}_2 = (-1, 1)^T$ and strict $(7/10)$ Euclidean distance
     contraction per step outside the unit eigenspace.
   - Formalization note & repairs (detailed in `## Formalization Notes`): in Section 4 (lines 91–93) and
     Section 5 (line 96), the preprint states that $\mathbf{v}_1$ and $\mathbf{v}_2$ are orthogonal
     in $\mathbb{R}^2$ and identifies the steady-state limit with the orthogonal projection onto the
     unit eigenspace. Because $\langle \mathbf{v}_1, \mathbf{v}_2 \rangle_{\mathbb{R}^2} = 1 \ne 0$,
     the standard Euclidean orthogonal projection disagrees with the limit whenever
     $c_2(\mathbf{x}_0) \ne 0$ (verified on $\mathbf{q}, \mathbf{r}, \mathbf{s}$ and on the
     probability distribution $\mathbf{e}_0 = (1, 0)^T$). `SpectralProjection.lean` proves both
     adjusted formulations — convergence to the oblique spectral projection `steadySpectralProj` along the
     $(7/10)$-eigenspace, and genuine orthogonal-projection convergence with respect to the
     detailed-balance $\boldsymbol{\pi}^{-1}$-weighted inner product `stationaryInner` — as well as
     Euclidean orthogonal-projection convergence on a symmetric doubly-stochastic $2 \times 2$
     benchmark `symmStochasticMatrix` with the same eigenvalues $\{1, 7/10\}$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2012.12442v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Motivation, Stochastic Systems, Markov Chains | `Papers/arxiv_2012_12442/LinearEvolution.lean` | `linearOrbit`, `euclideanOrbit`, `linearOrbit_eq_pow_mulVec`, `euclideanOrbit_nonneg_and_sum_eq_one_of_mem_colStochastic` |
| Section 3.1: Initial Assumptions & Eigenbasis Evolution | `Papers/arxiv_2012_12442/LinearEvolution.lean` | `linearOrbit_eq_sum_eigenbasis`, `euclideanOrbit_eq_sum_eigenbasis`, `tendsto_linearOrbit_of_eigenbasis`, `tendsto_euclideanOrbit_of_eigenbasis`, `eigenbasisProj`, `forall_eigenbasis_term_eq_starProjection_iff` |
| Section 3.2 & Appendix A: Solving a $2 \times 2$ System & MATLAB Computations | `Papers/arxiv_2012_12442/TwoStateChain.lean` | `transitionMatrix`, `det_transitionMatrix_sub_smul_eq_zero_iff`, `hasEigenvalue_transitionMatrix_iff`, `steadyEigenvector`, `decayEigenvector`, `matlabDecayEigenvector`, `matlabSteadyEigenvector`, `twoStateEigenbasis`, `stationaryProbVec`, `initP`, `initQ`, `initR`, `initS` |
| Sections 4 & 5: Discussion, Orthogonal vs. Oblique Projection & Conclusion | `Papers/arxiv_2012_12442/SpectralProjection.lean` | `tendsto_euclideanOrbit_transitionMatrix`, `euclideanOrbit_transitionMatrix_sub_steady`, `norm_euclideanOrbit_transitionMatrix_sub_steady_succ`, `inner_steadyEigenvector_decayEigenvector`, `starProjection_steadyEigenspace_apply`, `steadySpectralProj`, `transitionMatrix_detailed_balance`, `stationaryInner`, `eq_steadySpectralProj_iff_stationaryInner_eq_zero`, `symmStochasticMatrix` |
| Paper Umbrella | `Papers/arxiv_2012_12442.lean` | Re-exports `LinearEvolution`, `TwoStateChain`, and `SpectralProjection` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2012_12442'
lake exe axioms --module 'Papers.arxiv_2012_12442'
```
