# Acceleration of Cooperative Least Mean Square via Chebyshev Periodical Successive Over-Relaxation

Lean 4 (`v4.36.0`) formalization of Tadashi Wadayama and Satoshi Takabe, *"Acceleration of Cooperative Least Mean Square via Chebyshev Periodical Successive Over-Relaxation"*, `arXiv:2011.11927v1`.

## Formalization Notes

The notes below record the mathematical discrepancies identified while formalizing Tadashi Wadayama and Satoshi Takabe, *"Acceleration of Cooperative Least Mean Square via Chebyshev Periodical Successive Over-Relaxation"*, `arXiv:2011.11927v1` (`arXiv.tex`), together with their compiling Lean 4 counterexamples in [ErrataAndBenchmarks.lean](Papers/arxiv_2011_11927/ErrataAndBenchmarks.lean) and amended theorems in [SpectralAnalysis.lean](Papers/arxiv_2011_11927/SpectralAnalysis.lean) and [ChebyshevPSOR.lean](Papers/arxiv_2011_11927/ChebyshevPSOR.lean).

---

### 1. Non-Symmetry and Quadratic-Form Positive Definiteness of `Q` (Section IV-B, Theorem 1)

- **Source location (`arXiv:2011.11927v1`)**: Section IV-B, Theorem 1 on p. 4 (`arXiv.tex`, lines 544–550) and its proof (lines 548–550).
- **Source statement and proof**:
  > *"If $\eta < 1/\lambda_{\max}(\mathbf{L})$ and $\lambda_{\max}(\mathbf{H}_k^T \mathbf{H}_k) < 1/\mu$ for all $k \in [K]$, $\mathbf{Q}$ is positive definite and all the eigenvalues of $\mathbf{Q}$ are real."*
  >
  > Proof: *"Assume that two Hermitian matrices $\mathbf{X}, \mathbf{Y}$ are both positive definite. Then, $\mathbf{X} \mathbf{Y}$ is also positive definite and all the eigenvalues of $\mathbf{X} \mathbf{Y}$ are real."*
- **Note**:
  1. The product $\mathbf{X}\mathbf{Y}$ of two real symmetric positive definite matrices is not symmetric in general and need not satisfy the standard quadratic-form definition $\mathbf{v}^T (\mathbf{X}\mathbf{Y}) \mathbf{v} > 0$ for all $\mathbf{v} \ne \mathbf{0}$. For $\mathbf{X} = \mathrm{diag}(1, 100)$ and $\mathbf{Y} = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$, both $\mathbf{X}$ and $\mathbf{Y}$ are symmetric positive definite, yet $\mathbf{v}^T (\mathbf{X}\mathbf{Y}) \mathbf{v} = -710 < 0$ at $\mathbf{v} = (10, -1)^T$.
  2. Consequently, $\mathbf{Q} = (\mathbf{I}_{KN} - \eta \mathbf{L} \otimes \mathbf{I}_N)\mathbf{D} = \mathbf{M}\mathbf{D}$ need not be positive definite in the standard quadratic-form sense even when every standing and local assumption of the paper holds (connected graph $G$, underdetermined observations $m < N$, trivial stacked kernel $\bigcap_k \ker(\mathbf{H}_k) = \{\mathbf{0}\}$, $0 < \eta < 1/\lambda_{\max}(\mathbf{L})$, and $0 < \mu$ with $\lambda_{\max}(\mathbf{H}_k^T \mathbf{H}_k) < 1/\mu$). Specifically, on $G = K_2$ with $N = 2$, $m = 1$, $\eta = 49/100 < 1/2 = 1/\lambda_{\max}(\mathbf{L})$, $\mu = 999/1000$, $\mathbf{H}_0 = (0, 1)$, and $\mathbf{H}_1 = (1, 0)$, both $\mathbf{M}$ and $\mathbf{D}$ are symmetric positive definite, yet $\bm{\chi}^T \mathbf{Q} \bm{\chi} = -43439/1000 < 0$ at $\bm{\chi} = ((1, 0), (-100, 0))$.
- **Compiling Lean counterexamples**:
  - `symm_posDef_mul_not_quadPosDef` in [ErrataAndBenchmarks.lean](Papers/arxiv_2011_11927/ErrataAndBenchmarks.lean)
  - `coopLmsMatrix_not_quadPosDef_counterexample` in [ErrataAndBenchmarks.lean](Papers/arxiv_2011_11927/ErrataAndBenchmarks.lean)
- **Formalized statement**:
  - $\mathbf{Q} = \mathbf{M}\mathbf{D}$ is similar to the symmetric positive definite matrix $\mathbf{M}^{1/2} \mathbf{D} \mathbf{M}^{1/2}$ (`coopLmsSymmMatrix`, `posDef_coopLmsSymmMatrix`, `coopLmsMatrix_eq_conj`, `charpoly_coopLmsMatrix_eq`), so all eigenvalues of $\mathbf{Q}$ are real and strictly positive (`coopLmsMatrix_eigenvalue_pos`), and $\mathbf{Q}$ is positive definite with respect to the $\mathbf{M}^{-1}$-weighted inner product since $\mathbf{M}^{-1}\mathbf{Q} = \mathbf{D}$ is positive definite (`invSqrtMatrix_sq_mul_coopLmsMatrix`, `coopLmsMatrix_weighted_posDef`, `coopLmsMatrix_weighted_dotProduct_pos` in [SpectralAnalysis.lean](Papers/arxiv_2011_11927/SpectralAnalysis.lean)).

---

### 2. Single-Step L2 Contraction Under Spectral Positive Definiteness (Section IV-A, Lemma 1)

- **Source location (`arXiv:2011.11927v1`)**: Section IV-A, Lemma 1 on p. 4 (`arXiv.tex`, lines 489–506).
- **Source statement**:
  > *"If $\mathbf{Q}$ is positive definite, the following inequality holds:*
  > $$\frac{\|\bm{\chi}^{(t+1)} - \bm{\chi}^*\|}{\|\bm{\chi}^{(t)} - \bm{\chi}^*\|} \le \lambda_{\max}(\mathbf{D}).\text{"}$$
- **Note**:
  - Because $\mathbf{Q} = \mathbf{M}\mathbf{D}$ is non-symmetric in general, if *"$\mathbf{Q}$ is positive definite"* is interpreted spectrally (meaning all eigenvalues of $\mathbf{Q}$ are real and strictly positive, matching the phrasing in Section IV-B's Theorem 1), Lemma 1 does not hold without step-size or symmetry hypotheses.
  - On $G = K_2$ with $N = 2$, $m = 1 < 2$, $\eta = 3 > 0$, $\mu = 1 > 0$, $\mathbf{H}_0 = (3, 0)$, and $\mathbf{H}_1 = (0, 3)$ (which has trivial stacked kernel $\bigcap_k \ker(\mathbf{H}_k) = \{\mathbf{0}\}$), all real eigenvalues of $\mathbf{Q}$ belong to $\{4, 10\} \subset (0, \infty)$ and $\lambda_{\max}(\mathbf{D}) = 1$, yet for the eigenvector $\mathbf{v} = ((1, 0), (-2, 0))$ with eigenvalue $10$ we have $\|\mathbf{Q}\mathbf{v}\|_2 / \|\mathbf{v}\|_2 = 10 > 1 = \lambda_{\max}(\mathbf{D})$, and along the Algorithm 1 trajectory from $\bm{\chi}^{(0)} = \mathbf{0}$ with observations $y_0 = (-5/3)$, $y_1 = (0)$ and fixed point $\bm{\chi}^* = ((-5/9, 0), (-5/9, 0))$, we have $\|\bm{\chi}^{(1)} - \bm{\chi}^*\|_2 / \|\bm{\chi}^{(0)} - \bm{\chi}^*\|_2 = \sqrt{518.5} > 1 = \lambda_{\max}(\mathbf{D})$.
- **Compiling Lean counterexample**:
  - `coopLms_lemma1_spectralPosDef_counterexample` in [ErrataAndBenchmarks.lean](Papers/arxiv_2011_11927/ErrataAndBenchmarks.lean)
- **Amended formulations**:
  1. Under the step-size stability conditions $0 \le \eta$, $\eta \lambda_{\max}(\mathbf{L}) < 1$, and $\mathbf{D} \succ \mathbf{0}$, $\|\mathbf{Q}\mathbf{e}\|_2 \le \lambda_{\max}(\mathbf{D}) \|\mathbf{e}\|_2$ holds (`coopLms_error_norm_le_of_stepSizes` and `coopLmsGlobalIter_step_error_norm_le` in [SpectralAnalysis.lean](Papers/arxiv_2011_11927/SpectralAnalysis.lean)).
  2. Under standard quadratic-form positive definiteness ($\bm{\chi}^T \mathbf{Q} \bm{\chi} > 0$ for all $\bm{\chi} \ne \mathbf{0}$) together with $m < N$ and $0 \le \eta$, both $\mathbf{D} \succ \mathbf{0}$ (`posDef_coopLmsBlockDiag_of_quadPosDef`) and $\eta \lambda_{\max}(\mathbf{L}) < 1$ (`mul_maxLapEigenvalue_lt_one_of_quadPosDef`) follow automatically, yielding the same L2 contraction bound (`coopLms_error_norm_le_of_quadPosDef` in [SpectralAnalysis.lean](Papers/arxiv_2011_11927/SpectralAnalysis.lean)).

---

### 3. Maximum Eigenvalue of `D` Under `m < N` and Upper Endpoint `1` in Theorem 2 (Section IV-A & IV-B)

- **Source location (`arXiv:2011.11927v1`)**: Section IV-A (`arXiv.tex`, lines 486–488) and Section IV-B, Theorem 2 (`arXiv.tex`, lines 555–582).
- **Source statements**:
  > *"Theorem 2: If $\eta < 1/\lambda_{\max}(\mathbf{L})$ and $\lambda_{\max}(\mathbf{H}_k^T \mathbf{H}_k) < 1/\mu$ for all $k \in [K]$, any eigenvalue of $\mathbf{Q}$ is in the range $(0, 1)$."*
  >
  > Proof and consequence (lines 565–567, 578):
  > *"$= 1 - \mu \min_{k=1}^K \lambda_{\min}(\mathbf{H}_k^T \mathbf{H}_k) < 1$"* and *"$\lambda_{\max}(\mathbf{D}) < 1$"*.
- **Mathematical discrepancies**:
  1. Under the paper's standing assumption $m < N$ (Section II-B, `arXiv.tex`, line 162), each $\mathbf{H}_k \in \mathbb{R}^{m \times N}$ has $\dim \ker(\mathbf{H}_k) \ge N - m \ge 1$, so $\lambda_{\min}(\mathbf{H}_k^T \mathbf{H}_k) = 0$ for every $k \in V$. Consequently, for every $\mu \ge 0$, $\lambda_{\max}(\mathbf{D}) = 1$ (never strictly less than $1$).
  2. Without the additional hypothesis that the stacked observation map has trivial kernel ($\bigcap_{k \in V} \ker(\mathbf{H}_k) = \{\mathbf{0}\}$, i.e., $\sum_{k \in V} \mathbf{H}_k^T \mathbf{H}_k \succ \mathbf{0}$) and $\eta > 0$, $\mathbf{Q}$ can have eigenvalue $1 \notin (0, 1)$. Specifically, on $G = K_2$ with $N = 2$, $m = 1$, $\eta = 1/4 < 1/2 = 1/\lambda_{\max}(\mathbf{L})$, $\mu = 1/2$, and $\mathbf{H}_0 = \mathbf{H}_1 = (1, 0)$, all hypotheses of Theorem 2 hold, yet $\mathbf{Q}\mathbf{v} = 1 \cdot \mathbf{v}$ for $\mathbf{v} = ((0, 1), (0, 1)) \ne \mathbf{0}$.
- **Compiling Lean counterexamples**:
  - `maxEigenvalue_coopLmsBlockDiag_eq_one_witness` in [ErrataAndBenchmarks.lean](Papers/arxiv_2011_11927/ErrataAndBenchmarks.lean)
  - `coopLmsMatrix_eigenvalue_one_counterexample` in [ErrataAndBenchmarks.lean](Papers/arxiv_2011_11927/ErrataAndBenchmarks.lean)
- **Amended formulations**:
  - Under $m < N$ and $0 \le \mu$ on a nonempty network, $\lambda_{\max}(\mathbf{D}) = 1$ (`maxEigenvalue_coopLmsBlockDiag_eq_one_of_lt` in [SpectralAnalysis.lean](Papers/arxiv_2011_11927/SpectralAnalysis.lean)).
  - Under $0 \le \eta$, $\eta \lambda_{\max}(\mathbf{L}) < 1$, $0 \le \mu$, and $\mathbf{D} \succ \mathbf{0}$, every real eigenvalue of $\mathbf{Q}$ lies in $(0, 1]$ (`coopLmsMatrix_eigenvalue_mem_Ioc` in [SpectralAnalysis.lean](Papers/arxiv_2011_11927/SpectralAnalysis.lean)).
  - On a connected graph with $0 < \eta$, $\eta \lambda_{\max}(\mathbf{L}) < 1$, $0 < \mu$, and $\mathbf{D} \succ \mathbf{0}$, all real eigenvalues of $\mathbf{Q}$ lie strictly in $(0, 1)$ **if and only if** $\forall \mathbf{x} \in \mathbb{R}^N, (\forall k \in V, \mathbf{H}_k \mathbf{x} = \mathbf{0}) \to \mathbf{x} = \mathbf{0}$ (`coopLmsMatrix_eigenvalue_mem_Ioo_iff` in [SpectralAnalysis.lean](Papers/arxiv_2011_11927/SpectralAnalysis.lean)), under which $\|\mathbf{Q}\|_2 < 1$ (`l2_opNorm_coopLmsMatrix_lt_one_of_ker_eq_bot`) and Algorithm 1 converges geometrically to a unique fixed point (`existsUnique_isCoopLmsFixedPoint`, `coopLmsGlobalIter_tendsto_fixedPoint`).

---

### 4. Formalization Note on Non-Symmetry of `B = I - Q` in Chebyshev PSOR (Section V-A)

- **Source location (`arXiv:2011.11927v1`)**: Section V-A (`arXiv.tex`, lines 695–700).
- **Context**: In Section V-A, the Chebyshev interval $[a, b]$ is motivated by $a = \lambda_{\min}(\mathbf{I} - \mathbf{Q})$ and $b = \lambda_{\max}(\mathbf{I} - \mathbf{Q})$, whereas Section II-A (`arXiv.tex`, lines 149–150) defines $\lambda_{\min}$ and $\lambda_{\max}$ only for real symmetric matrices, and $\mathbf{B} = \mathbf{I} - \mathbf{Q}$ is non-symmetric in general.
- **Formalization resolution**: In [ChebyshevPSOR.lean](Papers/arxiv_2011_11927/ChebyshevPSOR.lean), we introduce the symmetric conjugate `symmErrorMatrix` $= \mathbf{M}^{-1/2} \mathbf{B} \mathbf{M}^{1/2} = \mathbf{I} - \mathbf{M}^{1/2} \mathbf{D} \mathbf{M}^{1/2}$ (`isHermitian_symmErrorMatrix`), prove that it shares the exact same characteristic polynomial and real eigenvalues as $\mathbf{B} = \mathbf{I} - \mathbf{Q}$ (`charpoly_coopLmsErrorMatrix_eq_symmErrorMatrix`, `eigenvalues_symmErrorMatrix_mem_Icc_iff`), and establish the Chebyshev minimax contraction bound both in the $\mathbf{M}^{-1/2}$-weighted norm (`chebCoopLms_weighted_error_le`, `chebCoopLms_weighted_error_le_of_eigenvalues`) and in the Euclidean norm with explicit condition-number factor $\|\mathbf{M}^{1/2}\|_2 \|\mathbf{M}^{-1/2}\|_2$ (`chebCoopLms_euclidean_error_le`, `chebCoopLms_euclidean_error_le_of_eigenvalues`).

## Source & Attribution

- **Title**: *Acceleration of Cooperative Least Mean Square via Chebyshev Periodical Successive Over-Relaxation*
- **Author(s)**: Tadashi Wadayama, Satoshi Takabe
- **Copyright**: Copyright © 2020 Tadashi Wadayama, Satoshi Takabe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.11927 (`arXiv:2011.11927v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Theoretical Core (Sections II–V)**: All mathematical definitions, algorithms, spectral bounds, and convergence theorems from Sections II–V are formalized on canonical Mathlib, TauCeti, and PaperLib matrix, polynomial, inner-product, and spectral-graph types. Three Section IV notes covering four mathematical discrepancies (documented with compiling Lean counterexamples and proved in amended form) plus one Section V-A convention note are recorded under `## Formalization Notes`.
- **Experimental Benchmarks (Section VI)**: The empirical Gaussian Monte Carlo curves in Section VI are represented by exact rational Chebyshev minimax polynomial bounds, deterministic constructions and spectral/combinatorial verifications of small graphs from Table I (Krackhardt kite, Chvátal, and Pappus graphs), and concrete non-vacuity and multi-step contraction witnesses in the underdetermined regime `m < N` rather than stochastic sampling experiments.

## Module Structure

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| [LinearAlgebraHelpers.lean](Papers/arxiv_2011_11927/LinearAlgebraHelpers.lean) | Preliminaries | Real symmetric eigenvalue extrema, L2 operator norm identities, spectral square root `sqrtMatrix` and inverse square root `invSqrtMatrix`, `agentBlockDiag`, and `consensusMatrix`. |
| [CooperativeLMS.lean](Papers/arxiv_2011_11927/CooperativeLMS.lean) | Sections II-B, III, IV-A, IV-D | Centralized LMS normal equations (`lmsObjective`), Dirichlet energy identity, regularized objective (`coopLmsObjective`), Hessian positive definiteness (`posDef_coopLmsHessian`), gradient and consensus steps, Algorithms 1–2 (`coopLmsIter` / `coopLmsGlobalIter`), error evolution, and ASE (`coopAse`, `noncoopAse`). |
| [SpectralAnalysis.lean](Papers/arxiv_2011_11927/SpectralAnalysis.lean) | Section IV-A, IV-B | Positive definiteness of `consensusMatrix` and `coopLmsBlockDiag`, symmetric similarity `coopLmsSymmMatrix` and `M⁻¹`-metric positivity of `Q`, repaired single-step L2 contraction bounds, `λ_max(D) = 1` for `m < N`, sharp `(0, 1)` eigenvalue localization (`coopLmsMatrix_eigenvalue_mem_Ioo_iff`), strict L2 contraction `‖Q‖ < 1`, unique fixed point, linear convergence, and step-size rules `optimalEta` and `optimalMu`. |
| [ChebyshevPSOR.lean](Papers/arxiv_2011_11927/ChebyshevPSOR.lean) | Sections II-C, V | General linear PSOR iteration (`sorIter`, `psorPeriodMatrix`, `psorBetaPoly`), Chebyshev PSOR factors (`chebyshevPsorFactor`) bridged to `Polynomial.chebyshevResidualPoly`, minimax bound, Algorithm 3 (`chebCoopLmsIter`), period-`T` error update, symmetrized error matrix `symmErrorMatrix`, and weighted (`M⁻¹`-norm) and Euclidean convergence bounds. |
| [ErrataAndBenchmarks.lean](Papers/arxiv_2011_11927/ErrataAndBenchmarks.lean) | Sections II-C, IV, VI | Compiling counterexamples on genuine carriers for the Section IV discrepancies, Chebyshev minimax polynomial benchmarks (`[0.1, 1.0]` and `[0.15, 1.0]`), Krackhardt kite / Chvátal / Pappus graph realizations, and joint intended-domain witnesses (`m < N`). |

## Building & Checking

```bash
lake build
```
