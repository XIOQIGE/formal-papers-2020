# Alternating Linear Scheme in a Bayesian Framework for Low-Rank Tensor Approximation (`arXiv:2012.11228`)

Lean 4 formalization of Clara Menzen, Manon Kok, and Kim Batselier, *"Alternating Linear Scheme in a Bayesian Framework for Low-Rank Tensor Approximation"*, verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2012_11228`.

## Formalization Notes

* **Title**: *Alternating Linear Scheme in a Bayesian Framework for Low-Rank Tensor Approximation*
* **Authors**: Clara Menzen, Manon Kok, Kim Batselier
* **Source**: `arXiv:2012.11228` (https://arxiv.org/abs/2012.11228; DOI: https://doi.org/10.1137/20m1386414)

None.

## Source & Attribution

- **Title**: *Alternating Linear Scheme in a Bayesian Framework for Low-Rank Tensor Approximation*
- **Author(s)**: Clara Menzen, Manon Kok, Kim Batselier
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2012.11228 (`arXiv:2012.11228`); DOI: https://doi.org/10.1137/20m1386414; SIAM Journal on Scientific Computing
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

The formalization covers all mathematical definitions, tensor decompositions, Bayesian inference theorems, QR orthogonalization identities, unscented transform constructions in tensor-train format, and analytical properties of the numerical experiments in the source archive under **standard Lean axioms**:

- **Section 1–2 (`Defs.lean`, `TensorPreliminaries.lean`, `TensorTrainMatrix.lean`)**:
  Noisy tensor model (`eq:lrnoisy`), least-squares residual equivalence (`eq:optproblem`, `eq:mingn`), mode-$n$ unfolding permutations, CP (`def:cpd`, `eq:U_cp`), Tucker (`def:tucker`, `eq:U_tucker`, core recomputation), and Tensor-Train (`def:tt`, `ex:ttd`, `eq:multilin`) multilinear factorizations, left-/right-orthogonality, site-$n$-mixed-canonical column orthonormality (`isOrthonormalCols_ttEnvMatrixFull`) and Frobenius norm concentration (`frobeniusNorm_eval_eq_coreFrobeniusNorm`), and Tensor-Train Matrix (`def:TTm`, `fig:ttmops`) operations including fast diagonal, trace, and Frobenius-norm extractors.
- **Section 3 & Sections 6.1/6.3 (`BayesianALS.lean`)**:
  Independent Gaussian priors and factorizations (`eq:allpriorsind`, `eq:onepriorind`), single-component Bayesian ALS update Lemma 3.1 (`lem:post`, `eq:post_m`–`eq:posterior`) proved both as regular conditional distributions (`condDistrib`) and pointwise Gaussian densities, vanishing prior-precision / isotropic prior (`eq:covvar`) and high-SNR limits Corollary 3.2 (`cor:normaleq`, normal equations and Moore–Penrose pseudoinverse), joint posterior Theorem 3.3 (`thm:jointpost`) with exact block-coordinate MAP log-posterior ascent and specializations to CP, Tucker, and TT, Example 3.4 (`fig:ex1`), Algorithm 3.1 (`alg:noqr`), recursive multi-sample covariance updates, and SNR/relative-error metrics. Empirical MATLAB runtime benchmarks, floating-point timings, and plot figures from Section 6 are not simulated numerically beyond their governing algebraic/statistical definitions and laws.
- **Section 4 (`Orthogonalization.lean`)**:
  Mode-3 and mode-1 core absorptions (`eq:absorb`, `eq:ortho_absorb`) bridged to `Matrix.modeProd`, right-to-left and left-to-right thin-QR orthogonalization steps (`eq:qrstep`–`eq:ortho_absorb`) with evaluation invariance and Frobenius-norm transfer, full $N \to 2$ initialization sweep into site-1-mixed-canonical form (`fig:intositek`), vectorized Kronecker operators (`eq:trafo1`–`eq:trafo3`, `fig:qr_rl`, `fig:covorth`), preservation of mutual independence (`iIndepFun`) and block-diagonal Gaussian covariance congruence, site-$n$-mixed-canonical Bayesian ALS simplification (`eq:mPortho`), Example 4.1 (`fig:ex2`), and Algorithm 4.1 (`alg:ortho`).
- **Section 5 & Sections 6.2–6.3 (`UnscentedPropagation.lean`, `UnscentedMoments.lean`)**:
  Nonlinear TT parameter map $f_T$, literature UT scaling parameters, block-diagonal per-core Cholesky square roots, single-core sigma-point localization, TTm propagation matrices $A_+, A_-$ (`eq:sigmamatrix1`, `eq:sigmamatrix2`), exact TT-format unscented mean `utMeanTT` (`eq:UT_mean`) and symmetric PSD TTm-format covariance `utCovTTMatrix` (`eq:covUT`), Algorithm 5.1 (`alg:UTalg`), pointwise marginal variance and $95\%$ confidence intervals (`utMarginalVar`, `utConfidenceInterval95`), non-degenerate $d = 2$ and $d = 3$ witnesses, and end-to-end composition theorems from Bayesian ALS and orthogonalized Bayesian ALS to TT-UT.

## Module Inventory

| Module | Source Sections | Summary |
|:--- |:--- |:--- |
| [`Papers/arxiv_2012_11228.lean`](Papers/arxiv_2012_11228/) | All | Root umbrella importing all paper modules |
| [`Defs.lean`](Papers/arxiv_2012_11228/Defs.lean) | §2, §5, §6 | Core structures, coordinate equivalences, environment & TTm definitions |
| [`TensorPreliminaries.lean`](Papers/arxiv_2012_11228/TensorPreliminaries.lean) | §1–§2 | CP/Tucker/TT multilinear design matrices, canonical orthonormality, norm localization |
| [`TensorTrainMatrix.lean`](Papers/arxiv_2012_11228/TensorTrainMatrix.lean) | §2, §6.2–§6.3 | TTm outer products, contractions, sums, fast trace/diagonal/Frobenius extractors |
| [`Orthogonalization.lean`](Papers/arxiv_2012_11228/Orthogonalization.lean) | §4 | Thin-QR sweeps, Kronecker transforms, independence preservation, `eq:mPortho`, Algorithm 4.1 |
| [`BayesianALS.lean`](Papers/arxiv_2012_11228/BayesianALS.lean) | §3, §6.1, §6.3 | Lemma 3.1, Corollary 3.2, Theorem 3.3 (MAP ascent), Algorithm 3.1, multi-sample recursion |
| [`UnscentedPropagation.lean`](Papers/arxiv_2012_11228/UnscentedPropagation.lean) | §5 | Stacked Gaussian law, Cholesky factors, single-core localization, TTm propagation |
| [`UnscentedMoments.lean`](Papers/arxiv_2012_11228/UnscentedMoments.lean) | §5, §6.2–§6.3 | Exact TT-UT mean/covariance, Algorithm 5.1, 95% intervals, end-to-end pipeline theorems |
