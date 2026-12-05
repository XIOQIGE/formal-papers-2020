# Network Inference using Sinusoidal Probing (`arXiv:2002.00490v2`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

- **Title**: *Network Inference using Sinusoidal Probing*
- **Authors**: Robin Delabays and Melvyn Tyloo
- **Reference**: `arXiv:2002.00490v2` (DOI: `10.1016/j.ifacol.2021.06.131`)
- **Primary Source**: `ntw_inf.tex`

## Formalization Notes

The notes below record two statement discrepancies in the compiled source
`ntw_inf.tex` (`arXiv:2002.00490v2`) encountered during
formalization.

### 1. Printed Jacobian Formula in Eq. (3)

- **Source location**: `ntw_inf.tex`, Section 2 (`Preliminaries`),
  Eq. (3), line 90 (`arXiv:2002.00490v2`).
- **Note**: The linearized system Eq. (2) is written
  $\dot{\bm{x}} = -\mathcal{J}_{\bm{f}}(\bm{y}^*)\bm{x} + \bm{\xi}$ with the accompanying matrix
  display
  $$\mathcal{J}_{\bm{f}, ij}(\bm{y}^*) = a_{ij} \frac{\partial}{\partial y} f_{ij}(y_i^* - y_j^*).$$
  This expression omits the diagonal degree sum and reverses the off-diagonal sign relative to the
  negative Fréchet derivative of Eq. (1) at an equilibrium $\bm{y}^*$. In fact,
  differentiating $\omega_i - \sum_k a_{ik} f_{ik}(y_i - y_k)$ yields the weighted Laplacian
  entries
  $$\mathcal{J}_{\bm{f}, ii}(\bm{y}^*) = \sum_{k} a_{ik} \frac{\partial}{\partial y} f_{ik}(y_i^* - y_k^*),
  \qquad
  \mathcal{J}_{\bm{f}, ij}(\bm{y}^*) = -a_{ij} \frac{\partial}{\partial y} f_{ij}(y_i^* - y_j^*) \quad (i \neq j).$$
- **Lean counterexample**: `Papers.arxiv_2002_00490.erratum_jac_discrepancy_k3` in
  `Papers/arxiv_2002_00490/CoupledNetwork.lean` constructs the connected complete three-vertex
  Kuramoto network (`Fin 3`, `G = ⊤`, unit coupling weights, zero driving `ω = 0`, equilibrium
  `y* = 0`), proves that every standing assumption of the paper holds (`G.Connected`,
  `IsOddSymmetricCoupling`, `IsLocallyAttractive`, `IsEquilibrium`, `IsAttractiveAt`), and shows
  that `Papers.arxiv_2002_00490.literalPrintedJacobian` disagrees with
  `-fderiv ℝ (diffusiveDrift G ω f) yStar`, fails to annihilate the constant vector `(1, 1, 1)`,
  and is not positive semidefinite.
- **Formalized statement**: `Papers.arxiv_2002_00490.couplingLaplacian` in
  `Papers/arxiv_2002_00490/CoupledNetwork.lean`, verified by
  `Papers.arxiv_2002_00490.hasFDerivAt_diffusiveDrift`,
  `Papers.arxiv_2002_00490.fderiv_diffusiveDrift`,
  `Papers.arxiv_2002_00490.isHermitian_couplingLaplacian`, and
  `Papers.arxiv_2002_00490.posSemidef_couplingLaplacian`.

### 2. Off-Diagonal-Only Probing under Unknown Constant Shifts

- **Source location**: `ntw_inf.tex`, Section 6 (`Network inference`), lines 227–246
  (`arXiv:2002.00490v2`).
- **Note**: Line 227 assumes that each of the $[n(n-1)]/2$ off-diagonal pairs
  $(i, j)$ ($1 \le i < j \le n$) is probed, and lines 234–246 accommodate an unknown uniform
  trajectory offset $c \coloneqq \hat{x}_j^i(t) - x_j^i(t)$ (producing
  $\hat{\mathcal{J}}_{\bm{f}, ij}^\dagger = \mathcal{J}_{\bm{f}, ij}^\dagger + c / (a_0 \sin(\omega_0 t))$)
  by replacing the eigenvalue of $\hat{\mathcal{J}}_{\bm{f}}^\dagger$ on $\bm{u}_1$ with $0$ and
  inverting the remaining eigenvalues. When $c = 0$, the off-diagonal entries of
  $\mathcal{J}_{\bm{f}}^\dagger$ uniquely determine the diagonal via zero row sums. However, when
  $c$ is unknown, the off-diagonal entries $1 \le i < j \le n$ alone do not uniquely determine the
  unknown constant offset or the underlying Laplacian matrix; the diagonal entries $(i, i)$
  ($i = 1, \dots, n$, as measured in Section 5) are also needed to form the uniformly shifted
  matrix $\mathcal{J}_{\bm{f}}^\dagger + \kappa J$.
- **Lean counterexample**: `Papers.arxiv_2002_00490.erratum_offDiag_shift_nonidentifiable_k3` in
  `Papers/arxiv_2002_00490/NetworkInference.lean` exhibits two connected three-vertex Kuramoto
  networks on `⊤ : SimpleGraph (Fin 3)` with uniform coupling weights `1` and `2` around
  `y* = 0` (`ω = 0`). Both satisfy every standing assumption of the paper (`Connected`,
  `IsOddSymmetricCoupling`, `IsLocallyAttractive`, `IsEquilibrium`, `IsAttractiveAt`) and have
  distinct Laplacians (`N₁.laplacianMatrix ≠ N₂.laplacianMatrix`), yet at any fixed single
  measurement time `t`, with constant trajectory shifts `c₁ = 0` and
  `c₂ = -(1 / 18) * a₀ * sin (ω₀ * t)` (corresponding to pseudoinverse shifts `κ₁ = 0` and
  `κ₂ = -1 / 18`), their shifted pseudoinverses `L₁⁺ + κ₁ J` and `L₂⁺ + κ₂ J` and shifted
  asymptotic responses agree identically at all off-diagonal pairs `i ≠ j`.
- **Formalized statement**: Either measure all $n(n+1)/2$ pairs $1 \le i \le j \le n$ including
  the diagonal $(i, i)$ (`Papers.arxiv_2002_00490.inferredLaplacian_asymptotic_add_const_eq` and
  `Papers.arxiv_2002_00490.inferredLaplacian_l2_opNorm_sub_le` in
  `Papers/arxiv_2002_00490/NetworkInference.lean`, valid for arbitrary $c \in \mathbb{R}$), or
  restrict to zero trajectory shift $c = 0$ and complete the diagonal by zero row sums
  (`Papers.arxiv_2002_00490.inferredLaplacian_offDiag_zero_shift_eq`).

## Source & Attribution

- **Title**: *Network Inference using Sinusoidal Probing*
- **Author(s)**: Robin Delabays, Melvyn Tyloo
- **Copyright**: Copyright © 2020 Robin Delabays, Melvyn Tyloo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2002.00490 (`arXiv:2002.00490v2`); DOI: https://doi.org/10.1016/j.ifacol.2021.06.131
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical results and derivations in Sections 2–6 of the paper using
finite simple graphs, real symmetric weighted resistor-network Laplacians, Fréchet differentiation,
interval integration, and spectral Moore–Penrose pseudoinverses, with no additional axioms or
unproved hypotheses.

- **Formalized**:
  - Nonlinear diffusive coupled dynamics, odd/symmetric/locally-attractive coupling, uniform
    constant-shift invariance, exact Fréchet linearization, and induced weighted resistor-network
    Laplacians (Section 2, Eqs. (1)–(3); Section 6 shift invariance).
  - Spectral theory of real Hermitian Moore–Penrose pseudoinverses, connected Laplacian zero-mode
    separation, positive spectral gap ($\lambda_2 > 0$), consensus-projection shift cancellation,
    and quantitative operator-norm, Frobenius, and entrywise resolvent stability (Sections 2, 3, 6).
  - Global existence and uniqueness for forced linearized diffusive ODEs, modal integral
    decomposition, exponential decay of non-consensus initial transients, exact sinusoidal probing
    recombination, asymptotic Moore–Penrose trajectory with quantitative finite-time/low-frequency
    bounds, and a non-expansive $\ell^2$ nonlinear-to-linear approximation bridge (Sections 2–3,
    Eqs. (4)–(8)).
  - Spectrum-range estimation via high-frequency $O(\omega_0^{-1})$ attenuation, off-diagonal
    localization, low-frequency consensus convergence, and active-agent threshold transitions
    (Section 4, Eq. (9)).
  - Single-node agent-count estimation $\hat{n}$, quantitative spectral-gap deficit bounds,
    convergence as $\omega_0 \to 0^+$, integer rounding recovery, constant-shift overshoot, and
    divergence for positive-definite non-diffusive couplings ($\lambda_1 > 0$) (Section 2 Remark;
    Section 5, Eqs. (10)–(11), Fig. 2).
  - Shift-invariant network Laplacian reconstruction from single-time probing trajectories,
    quantitative operator-norm, Frobenius, relative Frobenius, and entrywise error bounds, graph
    topology recovery, phase-locked convergence, off-diagonal-only identifiability analysis, direct
    $\lambda_1 > 0$ inverse inference, and end-to-end verification on an unequal-weight $K_3$
    Kuramoto network (Section 2 Remark; Section 6, Eq. (12), Figs. 3–4).
- **Out of scope**:
  - Empirical numerical ODE integrations and plots on the 120-vertex UK power grid, Erdős–Rényi,
    and Watts–Strogatz small-world graphs reported in Figs. 1–4.

## Section-to-Module Mapping

All declarations below live in the namespace `Papers.arxiv_2002_00490`.

| Paper Section / Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 (Eqs. (1)–(3)), Sec. 6 shift invariance | `Papers/arxiv_2002_00490/CoupledNetwork.lean` | `diffusiveDrift`, `IsDiffusiveSol`, `IsEquilibrium`, `IsOddSymmetricCoupling`, `IsLocallyAttractive`, `couplingLaplacian`, `couplingNetwork`, `hasFDerivAt_diffusiveDrift`, `kuramotoCoupling`, `k3Unequal_kuramoto_witness`, `erratum_jac_discrepancy_k3` |
| Sec. 2–3 & 6 spectral/pseudoinverse/resolvent theory | `Papers/arxiv_2002_00490/LaplacianSpectrum.lean` | `pinv_eq_hermitianPseudoInverse`, `pinv_apply_eq_sum_filter_ne_zero`, `spectralGap`, `spectralGap_pos`, `reconstructLaplacian`, `reconstructLaplacian_pinv_add_smul_allOnes`, `reconstructLaplacian_posDef_and_l2_opNorm_sub_le`, `sqrt_sum_sq_sub_laplacian_le` |
| Sec. 2 (Eqs. (2), (4)), Sec. 3 (Eqs. (5)–(8)) | `Papers/arxiv_2002_00490/LinearProbing.lean` | `IsLinearDiffusiveSol`, `linearForcedSol`, `existsUnique_isLinearDiffusiveSol`, `sinusoidalProbing`, `probingModeKernel`, `probingResponse`, `probingResponse_eq_linearForcedSol`, `asymptoticProbingResponse`, `abs_probingResponse_sub_asymptoticProbingResponse_le`, `norm_sub_equilibrium_sub_linear_le_of_residual_le` |
| Sec. 2 Remark, Sec. 4 (Eq. (9)), Sec. 5 (Eqs. (10)–(11), Fig. 2) | `Papers/arxiv_2002_00490/SpectrumAndSizeInference.lean` | `abs_probingResponse_le_div`, `isBigO_probingResponse_inv`, `abs_probingResponse_sub_consensus_le`, `activeAgentCount`, `maxSelfProbingResponse`, `estimatedAgentCount`, `tendsto_estimatedAgentCount_atZero`, `round_estimatedAgentCount_eq_card`, `card_lt_shiftedEstimatedAgentCount`, `tendsto_estimatedAgentCount_posDef_atZero`, `k3Unequal_round_estimatedAgentCount_eq` |
| Sec. 2 Remark, Sec. 6 (Eq. (12), Figs. 3–4) | `Papers/arxiv_2002_00490/NetworkInference.lean` | `estimatedPinvEntry`, `inferredLaplacian`, `inferredLaplacian_asymptotic_add_const_eq`, `inferredLaplacian_l2_opNorm_sub_le`, `inferredLaplacian_frobenius_sub_le`, `inferredLaplacian_rel_frobenius_sub_le`, `inferredLaplacian_supportGraph_recovery`, `tendsto_inferredLaplacian_phaseLocked`, `inferredLaplacian_offDiag_zero_shift_eq`, `erratum_offDiag_shift_nonidentifiable_k3`, `posDef_direct_inverse_inference`, `k3UnequalNetwork_inferredLaplacian_recovery` |

## Verification

- `lake build --no-ansi -q Papers.arxiv_2002_00490.CoupledNetwork Papers.arxiv_2002_00490.LaplacianSpectrum Papers.arxiv_2002_00490.LinearProbing Papers.arxiv_2002_00490.SpectrumAndSizeInference Papers.arxiv_2002_00490.NetworkInference`
- `lake exe runLinter --no-build Papers.arxiv_2002_00490.SpectrumAndSizeInference Papers.arxiv_2002_00490.NetworkInference`
- `lake exe axioms --module Papers.arxiv_2002_00490.SpectrumAndSizeInference`
- `lake exe axioms --module Papers.arxiv_2002_00490.NetworkInference`
