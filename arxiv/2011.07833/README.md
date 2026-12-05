# Data-Driven Stabilization of Nonlinear Polynomial Systems with Noisy Data (`arXiv:2011.07833v6`)

## Formalization Notes

All section, equation, and line numbers below refer to the compiled LaTeX source
`Bx_stabilization_v6.tex` (`arXiv:2011.07833v6`).

### 1. Section IV Factorization Matrix `H(x)` Entry `(9, 2)` (Lines 838–844)

- **Source statement**: In Section IV (lines 838–844), `Z(x)` is defined as the vector of all monomials in `x = (x_1, x_2)` of degrees `1` to `3` (`9` components), `\hat{Z}(x) = [x_1, x_2]ᵀ`, and `H(x)` is displayed as
  $$H(x) = \begin{bmatrix} 1 & 0 & x_2 & x_1 & 0 & x_1 x_2 & 0 & x_1^2 & 0 \\ 0 & 1 & 0 & 0 & x_2 & 0 & x_1 x_2 & 0 & x_2 \end{bmatrix}^{\top}.$$
- **Note**: Multiplying the printed `9 × 2` matrix `H(x)` by `\hat{Z}(x) = [x_1, x_2]ᵀ` produces `x_2^2` in both the fifth and ninth rows rather than `x_2^3` in the ninth row; entry `(9, 2)` requires `x_2^2` so that `Z(x) = H(x) \hat{Z}(x)` holds. (The Van der Pol open-loop drift `A Z(x)` in Eq. (25) has zero coefficient on the ninth monomial, so the open-loop dynamics itself is unaffected.)
- **Formalization & Counterexample**: In `Papers/arxiv_2011_07833/VanDerPolExample.lean`, `vdpHPrinted` records the matrix as printed in `Bx_stabilization_v6.tex`, `vdpHPrinted_mulVec_vdpZHat_ne_vdpZ` proves `vdpHPrinted *ᵥ vdpZHat ≠ vdpZ` (evaluating at `(x_1, x_2) = (0, 2)` yields `4 ≠ 8` in the ninth coordinate), and `vdpZ_eq_vdpHCorrected_mulVec_vdpZHat` verifies `vdpZ = vdpHCorrected *ᵥ vdpZHat` when entry `(9, 2)` is `x_2^2`.

### 2. Explicit Strict Positivity of `\epsilon_1(x)` for Global Asymptotic Stability (Theorem 1, Lines 261–288; Theorem 2, Lines 541–566; Corollary 1, Lines 664–700)

- **Source statement**: In Theorem 1 (Eq. (9)), Theorem 2 (Eq. (20)), and Corollary 1 (Eq. (23)), the displayed SOS block conditions constrain `\epsilon_1(x) ∈ \Sigma` (sum of squares), while the accompanying prose states that global asymptotic stability holds if `\epsilon_1(x) > 0` for all `x ≠ 0` (and global stability holds if `\epsilon_1(x) ≥ 0`).
- **Note**: Membership `\epsilon_1(x) ∈ \Sigma` alone guarantees `\epsilon_1(x) ≥ 0` everywhere (giving global stability) but does not imply `\epsilon_1(x) > 0` for `x ≠ 0` (for example, `\epsilon_1(x) = 0` or `\epsilon_1(x) = x_1^2` are sums of squares that vanish at nonzero states).
- **Formalization**: Each main result is formalized in two matching theorems:
  - Global stability requiring only `IsSumSq ε₁` (`noisyStabilizationI`, `noisyStabilizationII`, `noisyStabilizationIII`), and
  - Global asymptotic stability additionally carrying the explicit hypothesis `hε₁_pos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < MvPolynomial.eval x.ofLp ε₁` (`noisyAsymptoticStabilizationI`, `noisyAsymptoticStabilizationII`, `noisyAsymptoticStabilizationIII`).

### 3. Remark 4 Outer Congruence Factor and Pointwise S-Procedure Sufficiency (Lines 756–799)

- **Source statement**: In Remark 4 (lines 756–799), the displayed inequality in lines 764–771 writes the block matrix
  $$\begin{bmatrix} 0 & -[W(x)K(x); H(x)P]^{\top} \\ -[W(x)K(x); H(x)P] & 0 \end{bmatrix} \succ 0$$
  without the outer congruence factor $\Phi(S)^{\top}(\cdot)\Phi(S)$ (where $\Phi(S) = [I_p;\; S^{\top}(\partial\hat{Z}(x)/\partial x)^{\top}]$ as in Eq. (15)), and cites the matrix S-lemma [25] under a pointwise Slater condition for the equivalence between the pointwise LMI of Eq. (23) and strict negativity of $\dot{V}(x)$ for all system matrices $S$ consistent with the noise bound Eq. (18).
- **Note**: Because the displayed block matrix has a zero top-left block, it cannot itself be positive definite without the outer congruence $\Phi(S)^{\top}(\cdot)\Phi(S)$; restoring the congruence from Eq. (15) recovers the intended pointwise strict decrease $\dot{V}(x) < 0$ for $x \neq 0$. Moreover, while the sufficiency implication of the pointwise S-procedure follows directly by algebraic congruence from Eq. (18), the converse necessity direction in Remark 4 depends on the external matrix S-lemma [25] under a pointwise Slater condition.
- **Formalization**: In `Papers/arxiv_2011_07833/NoisyStabilizationII.lean`, `pointwise_sProcedure_sufficiency` restores the outer congruence `liftStateMatΦ S (polyEvalMat (polyJacobian ZHat) x)` and proves the self-contained sufficiency direction of Remark 4 directly for all `x ≠ 0` and every noise-consistent system matrix `S` satisfying Eq. (18).

## Source & Attribution

- **Title**: Data-driven stabilization of nonlinear polynomial systems with noisy data
- **Authors**: Meichen Guo, Claudio De Persis, and Pietro Tesi
- **Copyright**: Copyright © 2020 Meichen Guo, Claudio De Persis, and Pietro Tesi (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2011.07833> (`arXiv:2011.07833v6`, compiled source `Bx_stabilization_v6.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind in accordance with Section 5 of the CC BY 4.0 license.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2011_07833/*.lean` and `README.md`) is an AI-generated mathematical translation and formalization adapted from `arXiv:2011.07833v6`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the theoretical stabilization results in Meichen Guo, Claudio De Persis, and Pietro Tesi, *Data-driven stabilization of nonlinear polynomial systems with noisy data* (`arXiv:2011.07833v6`):

1. **Section II (`Papers.arxiv_2011_07833.SystemModel`)**:
   - Polynomial control systems `\dot{x} = A Z(x) + B(x) u` (Eqs. (1)–(2)) on `EuclideanSpace ℝ (Fin n)` with polynomial basis `Z(x) = H(x) \hat{Z}(x)` (Eq. (3)), state-feedback controllers `u = F(x) \hat{Z}(x)` (Eq. (5)), sampled trajectory matrices `U₀, X₀, X₁, Z₀, \overline{U}₀`, and the noisy data equation `X₁ = A Z₀ + B \overline{U}₀ + D₀` (Eq. (4)).
   - Canonical coordinate-projection reduced basis properties (`\hat{Z}(x) = 0 ↔ x = 0`, radial unboundedness, and rank preservation of `\partial \hat{Z}(x)/\partial x`).
   - Quadratic Lyapunov function `V(x) = \hat{Z}(x)ᵀ P⁻¹ \hat{Z}(x)` (`P ≻ 0`), exact Fréchet derivatives, compact sublevel sets, forward completeness, and global Lyapunov / Barbashin–Krasovskii stability criteria (`isGloballyStabilized_of_quadLyapunov_le`, `isGloballyAsymptoticallyStable_of_quadLyapunov_le`) built on `PaperLib.Analysis.ODE.ControlBarrier`.

2. **Section III-A (`Papers.arxiv_2011_07833.NoisyStabilizationI`)**:
   - Closed-loop data-based representation `\dot{x} = (X₁ - E \widehat{U}₀(x)) Y(x) P⁻¹ \hat{Z}(x)` (Eq. (6)) with `E = [B  D₀]` and `\widehat{U}₀(x) = [\overline{U}₀ - W(x) U₀; I_T]`, together with the combined noise-and-input bound `E Eᵀ ⪯ R_E R_Eᵀ` (Eq. (7)) and Lyapunov derivative identity (Eq. (11)).
   - **Theorem 1** (`noisyStabilizationI` for global stability and `noisyAsymptoticStabilizationI` for global asymptotic stability under Assumptions 1 and 2 via Eqs. (8)–(10)).
   - **Remark 1** (`noisyStabilization_inputIndependent` and `noisyAsymptoticStabilization_inputIndependent` for state-independent input vector fields `W(x) = I_m` without Assumption 2).
   - **Remark 2** (`rank_polyEvalMat_H_mul_P`, `rank_polyEvalMat_H_le_rank_Z₀`, and `rank_polyEvalMat_H_le_p` relating `\mathrm{rank}(H(x) P) = \mathrm{rank}(H(x))` to `\mathrm{rank}(Z₀)` and `p`).

3. **Sections III-B and III-C (`Papers.arxiv_2011_07833.NoisyStabilizationII`)**:
   - Key data identity `X₁ - E \widehat{U}₀(x) = S W₀(x)` (Eq. (13)) with `S = [B  A]` and `W₀(x) = [W(x) U₀; Z₀]`, closed-loop parametrization (Eq. (14)), block Lyapunov derivative (Eq. (15)), and block noise characterization (Eq. (18)).
   - **Theorem 2** (`noisyStabilizationII` and `noisyAsymptoticStabilizationII` achieving global stabilization under Assumption 1 alone via Eqs. (19)–(21), without requiring a prior bound on `B`).
   - **Remark 3** (`noisyStabilization_leastSquares` and `noisyAsymptoticStabilization_leastSquares` using the right Moore–Penrose pseudoinverse `S_* = X₁ \overline{W}₀^\dag`).
   - **Corollary 1** (`noisyStabilizationIII` and `noisyAsymptoticStabilizationIII` eliminating the `T × p` matrix variable `Y(x)` in favor of `K(x) = F(x) P ∈ \mathcal{P}^{m × p}` via Eqs. (23)–(24)), plus **Remark 4** (`pointwise_sProcedure_sufficiency` for pointwise S-procedure verification of `\epsilon_1(x) > 0` and `\epsilon_2(x) ≥ 0`; see Formalization Note 3).

4. **Section IV (`Papers.arxiv_2011_07833.VanDerPolExample`)**:
   - Formalization of the controlled Van der Pol oscillator (Eq. (25)), its monomial vector `Z(x)`, reduced basis `\hat{Z}(x) = [x_1, x_2]ᵀ`, printed vs. corrected `9 × 2` polynomial matrix `H(x)`, and exact open-loop equivalence (`vdpOpenLoopField_eq_vdpDynamics`).
   - Explicit symbolic SOS certificates (`witness_theoremI_stabilizes`, `witness_theoremII_stabilizes`, `witness_corollaryI_stabilizes`) verifying joint hypothesis satisfiability on a non-degenerate noisy polynomial system (`n = 2, p = 2, N = 3, q = 1, m = 1, T = 4`, nonzero process noise `D₀ ≠ 0`, and state-dependent input polynomial matrix `W(x) = [1 + x_1^2]`).
   - Numerical MATLAB/SOSTOOLS solver runtimes and simulation trajectory plots (`Figures 1–3`, whose `.pdf` image files are not included in the staged arXiv source bundle) are empirical benchmarks outside formal scope.

## File Inventory

- `Papers/arxiv_2011_07833/SystemModel.lean`: Polynomial matrix algebra, SOS matrix helpers, formal Jacobians, Section II system/data setup, and global Lyapunov stability theorems.
- `Papers/arxiv_2011_07833/NoisyStabilizationI.lean`: Section III-A closed-loop parametrization, Theorem 1, Remark 1, and Remark 2.
- `Papers/arxiv_2011_07833/NoisyStabilizationII.lean`: Section III-B key data identity, Theorem 2, Remark 3, Section III-C Corollary 1, and Remark 4.
- `Papers/arxiv_2011_07833/VanDerPolExample.lean`: Section IV Van der Pol oscillator model, `H(x)` formalization note counterexample, and joint non-vacuity witnesses for Theorems 1–2 and Corollary 1.
- `README.md`: Source attribution, overview, and `## Formalization Notes` documented against `arXiv:2011.07833v6`.
