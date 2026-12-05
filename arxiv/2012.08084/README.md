# A Novel Sum-Product Detection Algorithm for Faster-than-Nyquist Signaling: A Deep Learning Approach (`arXiv:2012.08084v1`)

## Formalization Notes

Paper: Bryan Liu, Shuangyang Li, Yixuan Xie, and Jinhong Yuan, *"A Novel Sum-Product Detection Algorithm for Faster-than-Nyquist Signaling: A Deep Learning Approach"*, `arXiv:2012.08084v1` (submitted December 14, 2020).

### 1. Boundary Equality at Block Length `N = 1` in Equation (13)

- **Compiled location**: Section IV-A, Equation (13) (`DLSPA_SingleColumn.tex:813-815`).
- **Source statement**: For uncoded BPSK FTN signaling of block length `N`, the bit error rate `P_b` under maximum-likelihood (ML) detection is written with a strict inequality
  $$P_b < \sum_{w = 1}^N \sum_{j = 1}^{\mathcal{A}} \frac{w}{2^w N} Q\!\left(\sqrt{\frac{d^2(\mathbf{e}^{(w,j)}) E_b}{N_0}}\right),$$
  where `\mathcal{A} = \binom{N}{w} 2^w`.
- **Mathematical observation & counterexample**: At block length `N = 1`, there are only two BPSK codewords `x = [1]` and `x' = [-1]`, and two weight-`1` error sequences `e^{(1,1)} = [2]` and `e^{(1,2)} = [-2]`, each compatible with a unique transmitted symbol and having identical normalized squared Euclidean distance `d^2([2]) = d^2([-2])`. Because there is only one competing sequence `x' \neq x` for each transmitted symbol, the union bound over competing error events has no overlapping pairwise events at `N = 1`, so `P_b` equals the right-hand side of Equation (13) identically rather than satisfying `<`.
- **Formalization**: `Papers.arxiv_2012_08084.uncodedMLBER_eq_unionBound_of_N_eq_one` and `Papers.arxiv_2012_08084.uncodedMLBER_one_eq_unionBound` (in `Papers/arxiv_2012_08084/UngerboeckBER.lean`) prove exact equality at `N = 1` on any positive definite `1 × 1` FTN channel `G` and on `G = 1`, `uncodedMLBER_le_unionBound` proves the non-strict upper bound `\le` for every `N \ge 1`, and `uncodedMLBER_lt_unionBound` proves the strict inequality `<` for every block length `N \ge 2`.

### 2. Non-Negativity Guard for Operative Euclidean Distance in Lemma 2

- **Compiled location**: Section IV-B, Lemma 2.
- **Mathematical observation**: Lemma 2 expresses the finite-tap Gaussian-approximated pairwise error probability in terms of `Q(\sqrt{\dots})` involving the operative squared Euclidean distance `d_{\mathrm{ope}}^2(\mathbf{e}) = \frac{1}{2E_b} \mathbf{e}^{\mathrm{H}} \mathbf{F} \mathbf{e}`. Even when the full FTN Toeplitz channel matrix `\mathbf{G}` is positive definite, its banded Toeplitz truncation `\mathbf{F}` (`ftnTruncMatrix`) need not remain positive semidefinite, so `d_{\mathrm{ope}}^2(\mathbf{e})` can take negative values for nonzero error sequences `\mathbf{e}`.
- **Formalization**: `Papers.arxiv_2012_08084.finiteTapGaussianApproxProb_eq_gaussianQ` and `Papers.arxiv_2012_08084.finiteTapGaussianApproxProb_eq_gaussianQ_of_posDef` (in `Papers/arxiv_2012_08084/ResidualISI.lean`) make the non-negativity hypothesis `0 ≤ operativeEuclidDistSq Eb F e` (or `F.PosSemidef`) explicit alongside positivity of the variance denominator.

### 3. Domain of `exitJInv` and Consistent Gaussian LLR Sign in Section III-C

- **Compiled location**: Section III-C (`DLSPA_SingleColumn.tex:604-608`).
- **Mathematical observation**:
  - **Domain of `J^{-1}`**: The source considers a discrete mutual information grid `\Omega = \{0, 1/(|\Omega|-1), \dots, 1\}` and sets `\Xi = \{J^{-1}(\partial) \mid \partial \in \Omega\}`. Because `J(\sigma_E) < 1` for every finite `\sigma_E \ge 0` (`exitJFunction_lt_one`), the endpoint `1 \in \Omega` has no finite preimage in `\mathbb{R}_{\ge 0}`. Accordingly, `Papers.arxiv_2012_08084.exitJInv` and `Papers.arxiv_2012_08084.exitJFunction_exitJInv` (in `Papers/arxiv_2012_08084/DLSPDA.lean`) restrict the domain of `J^{-1}` to `[0, 1)`.
  - **Consistent Gaussian LLR sign**: The source writes the extrinsic LLR distribution as `\mathcal{N}((-1)^{x_i} \sigma_E^2 / 2, \sigma_E^2)` for BPSK symbols `x_i \in \{\pm 1\}`, which would evaluate to `(-1)^{+1} = (-1)^{-1} = -1` for both symbol signs. Replacing `(-1)^{x_i}` with `x_i` (matching `(-1)^{c_i}` for information bit `c_i \in \{0, 1\}`) restores the intended sign-symmetric consistent Gaussian LLR `\mathcal{N}(x_i \sigma_E^2 / 2, \sigma_E^2)`, formalized in `Papers.arxiv_2012_08084.consistentGaussianLLR_log_pdf_ratio`.

### 4. Formalization Notes on Sign and Matrix Conventions

The following standard conventions in the source are harmonized explicitly across modules (not mathematical discrepancies):

- **Sign of error sequence (`e = x - x'` vs. `x' = x + e`)**: Line 740 defines the BPSK error sequence as `\mathbf{e} = \mathbf{x} - \mathbf{x}' \in \{0, +2, -2\}^N` (`\mathbf{x}' = \mathbf{x} - \mathbf{e}`), whereas Lemmas 1 and 2 (lines 762 and 1133) write the inaccurate candidate as `\mathbf{x}' = \mathbf{x} + \mathbf{e}`. Because `d^2(-\mathbf{e}) = d^2(\mathbf{e})`, `d_{\mathrm{ope}}^2(-\mathbf{e}) = d_{\mathrm{ope}}^2(\mathbf{e})`, and the squared support sum in `\sigma_{\mathrm{R}_L,\mathbf{e}}^2` is invariant under `\mathbf{e} \mapsto -\mathbf{e}`, both conventions yield identical Euclidean distances, pairwise error probabilities, and residual ISI variance bounds. Both sign conventions are proved equivalent in `UngerboeckBER.lean` and `ResidualISI.lean`.
- **Truncated Toeplitz matrix `\mathbf{F}` in Definition 2**: Line 752 informally describes the truncated FTN matrix `\mathbf{F}` via a circular shift of `\{0,\dots,0,g_{-L_E},\dots,g_0,\dots,g_{L_E},0,\dots,0\}`, while Appendix B (line 1524) clarifies that `\mathbf{F}` is the banded truncation of the Toeplitz matrix `\mathbf{G}` whose entries outside the truncation band `|i - j| \le L_E` are filled with `0`s (`F_{i,j} = g_{i - j}` for `|i - j| \le L_E` and `0` otherwise). `ftnTruncMatrix` in `Defs.lean` models this exact banded Toeplitz truncation.
- **Conditional vs. unconditional mean of `\wp` in Section IV-B**: Line 1129 notes `\mathbb{E}[\wp] = 0` and `\mathbb{E}[\wp^2] = N_0 E_b d^2(\mathbf{e}) + 2 E_b \sigma_{\mathrm{R},\mathbf{e}}^2` for `\wp = \mathrm{Re}\{\mathbf{e}^{\mathrm{H}} \bm{\eta} + \mathbf{e}^{\mathrm{H}}(\mathbf{G} - \mathbf{F})\mathbf{x}\}`. Over unconditional uniform BPSK `\mathbf{x} \in \{\pm 1\}^N`, `\mathbb{E}[\wp] = 0`; conditioned on `\mathbf{e}` (where `x_j = e_j / 2` is uniquely fixed on the support `\mathcal{P}` under `\mathbf{e} = \mathbf{x} - \mathbf{x}'`, or `x_j = -e_j / 2` under `\mathbf{x}' = \mathbf{x} + \mathbf{e}`), `\mathbb{E}_{\bm{\eta}}[\mathbf{e}^{\mathrm{H}}\bm{\eta}] = 0` still annihilates the cross term, so the second moment identity `\mathbb{E}[\wp^2] = N_0 E_b d^2(\mathbf{e}) + 2 E_b \sigma_{\mathrm{R},\mathbf{e}}^2` holds identically under the conditional distribution as well (`ResidualISI.lean`).

## Source & Attribution

- **Title**: *A Novel Sum-Product Detection Algorithm for Faster-than-Nyquist Signaling: A Deep Learning Approach*
- **Author(s)**: Bryan Liu, Shuangyang Li, Yixuan Xie, Jinhong Yuan
- **Copyright**: Copyright © 2020 Bryan Liu, Shuangyang Li, Yixuan Xie, Jinhong Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.08084 (`arXiv:2012.08084v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This directory formalizes the mathematical definitions, message-passing algorithms, neural network loss/training models, and bit-error-rate / residual intersymbol-interference (ISI) theorems of `arXiv:2012.08084v1` in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

### Canonical Shared Carriers Used

- **Toeplitz & banded channel matrices**: `Matrix.toeplitz`, `Matrix.IsToeplitz`, and `Matrix.IsBanded` (`PaperLib.Analysis.Toeplitz.Basic`).
- **Gaussian distributions & tail Q-function**: `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.gaussianReal`, and `ProbabilityTheory.gaussianQ` (`Mathlib.Probability.Distributions.Gaussian.Multivariate`, `PaperLib.Probability.GaussianTail.MillsRatio`, `TauCeti.Probability.Distributions.Gaussian.Transforms`, `TauCeti.Probability.Distributions.Gaussian.Cdf`).
- **Finite conditional uniform expectations & Hamming weight**: `ProbabilityTheory.uniformOn` (`Mathlib.Probability.UniformOn`) and `hammingNorm` (`Mathlib.InformationTheory.Hamming`).
- **Convolutional & dense neural network layers**: `NeuralNetwork.Conv1DLayer`, `NeuralNetwork.AffineLayer`, and `NeuralNetwork.relu` (`PaperLib.NumericalAnalysis.NeuralNetwork.Conv1D`, `PaperLib.NumericalAnalysis.NeuralNetwork.Operations`).

### Module Map

- `Papers/arxiv_2012_08084/Defs.lean`: BPSK constellation and error alphabet, compatible transmitted sequence spaces, FTN Toeplitz matrix `G` and finite-tap truncation `F` (Eq. 1 and Definition 2), SPDA and DL-SPDA factor-graph potentials and message updates (Eqs. 2–10 and Steps 1–6), normalized and operative squared Euclidean distances (Definitions 1–2), Hamming error weight (Definition 3), Ungerboeck ML detection metric, and conditional residual ISI variance functionals.
- `Papers/arxiv_2012_08084/DLSPDA.lean`: Exact Ungerboeck APP factorization identity and multivariate Gaussian channel likelihood derivation (`multivariateGaussianPDFReal_eq_mul_exp_ungerboeckMetric`, §II-B), SPDA extrinsic/cavity identities, DL-SPDA APP factorization and prior/likelihood isolation of the variable-to-NN messages (§III-A), simplified 2-conv + 1-dense CNN architecture with negative-ReLU dense activation and discounted binary cross-entropy multi-loss (Eq. 12, §III-B), consistent Gaussian LLR log-likelihood symmetry and ten Brink EXIT `J`-function properties (`exitJFunction` continuity, asymptotic limit `J(σ_E) → 1`, strict monotonicity `exitJFunction_strictMono`, and inverse `exitJInv` on `[0, 1)`) for compatible Turbo-equalization training (§III-C), training convergence stability (§V-A), and Table II per-iteration operation complexity comparisons (§V-B).
- `Papers/arxiv_2012_08084/UngerboeckBER.lean`: Exact pairwise ML error probability `P_e = Q(√(d²(e) E_b / N_0))` under colored Gaussian noise `η ~ N(0, (N_0 / 2) G)` (Lemma 1), exact `binom(N, w) 2^w` enumeration of weight-`w` BPSK error sequences, uncoded FTN ML bit error rate union bound (Eq. 13, including exact equality at `N = 1` and strict inequality for `N ≥ 2`), and convolutionally encoded single-error-event uniform-interleaver BER upper bound (Eq. 15, §IV-A).
- `Papers/arxiv_2012_08084/ResidualISI.lean`: Residual ISI decision statistic `℘` mean and exact second moment `N_0 E_b d²(e) + 2 E_b σ²_{R,e}`, finite-tap Gaussian pairwise error probability formula (Lemma 2) and full-tap reduction to Lemma 1, conditional expectation / Jensen proof and exact variance gap formula for the residual ISI variance lower bound `σ²_{R,e} ≥ σ²_{R_L,e}` (Theorem 1, Appendix A), invariance of `σ²_{R_L,e}` under equal Euclidean and operative distances (Corollary 1, Appendix B), finite-tap distance-spectrum grouping identity (Eq. 16), and concrete non-degenerate positive-definite FTN Toeplitz benchmarks.
- `Papers/arxiv_2012_08084.lean`: Top-level umbrella re-exporting all modules above.

### Non-Theorem Empirical Scope Note

Empirical Monte Carlo BER simulation curves and RMSProp training loss trajectories plotted in Figures 6–10 (§V-A) are numerical experiments rather than mathematical theorems; the analytical formulas, training stability definition, and Table II computational complexity expressions from §V are formalized in `DLSPDA.lean`, `UngerboeckBER.lean`, and `ResidualISI.lean`. See `## Formalization Notes` for statement notes (including the `N = 1` equality boundary in Eq. 13).
