# A multiple-relaxation-time lattice Boltzmann model based four-level finite-difference scheme for one-dimensional diffusion equation

Lean 4 formalization of the mathematical theory from:
**Yuxin Lin, Ning Hong, Baochang Shi, and Zhenhua Chai**,
*A multiple-relaxation-time lattice Boltzmann model based four-level finite-difference scheme for one-dimensional diffusion equation*,
`arXiv:2012.10678v1` (published in *Physical Review E* **104**, 015312, 2021).

## Formalization Notes

The notes below record the five compiled-source statement discrepancies identified in
`manuscript.tex` (`arXiv:2012.10678v1`, Yuxin Lin, Ning Hong,
Baochang Shi, and Zhenhua Chai, *A multiple-relaxation-time lattice Boltzmann model based
four-level finite-difference scheme for one-dimensional diffusion equation*) together with
verified Lean 4 counterexamples on genuine parameter/solution instances and their repaired
theorems.

---

### 1. Eq. `(2.12)` — Source coefficient in the rest-population elimination step

- **Source location**: `manuscript.tex`, Section 2.2 (, line 164, `arXiv:2012.10678v1`).
- **Printed statement**:
  $$-f_{0,j}^{n} + s_2 f_{0,j}^{n} - \omega_0 s_2 \phi_j^n = -f_{0,j}^{n+1} + \omega_0 \left(1 - \frac{s_2}{4}\right)\Delta t\, R.$$
- **Note**: Substituting directly from `(2.10b)` (, line 148), which reads
  $$f_{0,j}^{n+1} = f_{0,j}^{n} - s_2 f_{0,j}^{n} + \omega_0 s_2 \phi_j^n + \omega_0 \left(1 - \frac{s_2}{2}\right)\Delta t\, R,$$
  yields the source coefficient $\omega_0(1 - s_2/2)\Delta t\, R$ rather than $\omega_0(1 - s_2/4)\Delta t\, R$. Downstream `(2.13)` and `(2.21)` already use the corrected factor $1 - s_2/2$.
- **Lean counterexample**: `Papers.arxiv_2012_10678.erratum_eq2_12_counterexample` (`Papers/arxiv_2012_10678/Model.lean`) exhibits the explicit `IsMRTLBSolution` orbit `mrtLBOrbit 1 1 1 (1 / 2) 1 1 1 (fun _ _ ↦ 0)` (with all physical bounds $0 < \omega_0 < 1$, $0 < s_0, s_1, s_2 < 2$, $\Delta x, \Delta t > 0$), where the printed right-hand side fails and the corrected identity holds.
- **Formalized statement**: `Papers.arxiv_2012_10678.IsMRTLBSolution.center_elim_step` (`Papers/arxiv_2012_10678/Model.lean`).

---

### 2. Eq. `(2.18)` — Intermediate spatial index typo in side-population elimination

- **Source location**: `manuscript.tex`, Section 2.2 (, line 207, `arXiv:2012.10678v1`).
- **Printed statement** (intermediate middle expression):
  $$f_{0,j+1}^{n-1} + 2f_{-1,j+1}^{n-1} + f_{0,j-1}^{n-1} + 2f_{1,j-1}^{n-1} = -f_{0,j+1}^{n-1} - f_{0,j-1}^{n-1} - 2\big(f_{-1,j}^{n-1} + f_{1,j}^{n-1}\big) + 2\phi_{j+1}^{n-1} + 2\phi_{j-1}^{n-1} - 2\Delta t\, R.$$
- **Note**: Substituting Eq. `(2.8)` at grid sites $(j + 1, n - 1)$ and $(j - 1, n - 1)$ replaces $2f_{-1,j+1}^{n-1} + 2f_{1,j-1}^{n-1}$ by
  $$-2\big(f_{1,j+1}^{n-1} + f_{-1,j-1}^{n-1}\big)$$
  rather than $-2(f_{-1,j}^{n-1} + f_{1,j}^{n-1})$. The final expression on line 208 (applying `(2.13)` at time level $n - 1$) matches the corrected middle expression, so the outer equality of `(2.18)` remains valid.
- **Lean counterexample**: `Papers.arxiv_2012_10678.erratum_eq2_18_mid_counterexample` (`Papers/arxiv_2012_10678/Model.lean`) constructs the explicit `IsMRTLBSolution` orbit `mrtLBOrbit (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 (fun j _ ↦ if j = 1 then 1 else 0)` and proves inequality at $n = 2, j = 0$ against the printed middle expression alongside equality with the corrected middle expression.
- **Amended theorems**: `Papers.arxiv_2012_10678.IsMRTLBSolution.side_sum_elim_mid_corrected` and `Papers.arxiv_2012_10678.IsMRTLBSolution.side_sum_elim` (`Papers/arxiv_2012_10678/Model.lean`).

---

### 3. Eq. `(2.19)` — Typographical sign and index error in rest-population Laplacian recurrence

- **Source location**: `manuscript.tex`, Section 2.2 (, line 215, `arXiv:2012.10678v1`).
- **Printed statement**:
  $$f_{0,j-1}^{n} - 2f_{0,j}^{n} + f_{0,j+1}^{n} = (s_1 - 1)\big(f_{0,j-1}^{n-1} - 2f_{0,j}^{n-1} + f_{0,j+1}^{n-1}\big) - 2\phi_j^n + (2 - s_1)\phi_{j-1}^{n-1} + (2 - s_1)\phi_j^{n-2} - (2s_1 - 2)\phi_j^{n-2} + 2s_1 \Delta t\, R.$$
- **Note**: Substituting `(2.15)` and `(2.18)` into `(2.17)` produces
  $$+ (2 - s_1)\phi_{j+1}^{n-1} + (2s_1 - 2)\phi_j^{n-2}$$
  in place of $+ (2 - s_1)\phi_j^{n-2} - (2s_1 - 2)\phi_j^{n-2}$. Subsequent `(2.20)` and `(2.21)` use the corrected coefficients.
- **Lean counterexample**: `Papers.arxiv_2012_10678.erratum_eq2_19_counterexample` (`Papers/arxiv_2012_10678/Model.lean`) proves at $n = 2, j = 0$ on the `IsMRTLBSolution` orbit `mrtLBOrbit (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 0 (fun j _ ↦ if j = 1 then 1 else 0)` that the printed right-hand side disagrees with $f_{0,-1}^2 - 2f_{0,0}^2 + f_{0,1}^2$ while the amended formula holds identically.
- **Formalized statement**: `Papers.arxiv_2012_10678.IsMRTLBSolution.center_laplacian_recurrence` (`Papers/arxiv_2012_10678/Model.lean`).

---

### 4. Section 3 — Existence threshold $\epsilon_{\max}$ for real sixth-order parameters

- **Source location**: `manuscript.tex`, Section 3 (line 336, `arXiv:2012.10678v1`).
- **Printed statement**: *"Here it should be noted that only under the condition of $0 < \epsilon \le \epsilon_{\max}$ with $\epsilon_{\max}$ being about $0.262$, we can obtain the real roots of Eqs. (3.5) and (3.6)."*
- **Note**: Eliminating $\omega_0$ and $s_2$ reduces `(3.5)`–`(3.6)` to a cubic in $s_1$ (`sixthOrderCubic`) whose exact admissibility threshold for physical roots $(\omega_0, s_1, s_2) \in (0, 1) \times (0, 2) \times (0, 2)$ is
  $$0 < \epsilon < \frac{1}{\sqrt{12}} \approx 0.288675.$$
  Thus physical sixth-order roots exist beyond $0.262$ throughout $[0.262, 1/\sqrt{12})$.
- **Lean counterexample**: `Papers.arxiv_2012_10678.erratum_epsMax_counterexample` (`Papers/arxiv_2012_10678/SixthOrderParams.lean`) exhibits physical parameters $(\omega_0, s_1, s_2) \in (0, 1) \times (0, 2) \times (0, 2)$ satisfying `(3.5)` and `(3.6a)`–`(3.6b)` at $\epsilon = 7/25 = 0.28 > 0.262$.
- **Formalized statement**: `Papers.arxiv_2012_10678.exists_sixthOrder_params_iff` (`Papers/arxiv_2012_10678/SixthOrderParams.lean`), proving that physical sixth-order parameters exist in $(0, 1) \times (0, 2) \times (0, 2)$ if and only if $0 < \epsilon$ and $12\epsilon^2 < 1$.

---

### 5. Eq. `(4.13a)` — Strict vs. non-strict first inequality in Quadrant `(iv)` stability proof

- **Source location**: `manuscript.tex`, Section 4 (, line 493, `arXiv:2012.10678v1`).
- **Printed statement** (under $1 < s_1 < 2$, $1 < s_2 < 2$, $\cos\theta \ne 1$, $-\pi \le \theta \le \pi$):
  $$1 - p_0^2 - p_1 + p_0 p_2 > 2A + B > 2C + B > 0.$$
- **Note**: Since $1 - p_0^2 - p_1 + p_0 p_2 = A(1 - \cos\theta) + B$ with $A < 0$ in Quadrant `(iv)` and $1 - \cos\theta \le 2$ (attaining $2$ at $\theta = \pm\pi$, which satisfies both $-\pi \le \theta \le \pi$ and $\cos\theta \ne 1$), the first step is non-strict:
  $$1 - p_0^2 - p_1 + p_0 p_2 \ge 2A + B > 2C + B > 0.$$
  Because the second inequality $2A + B > 2C + B$ and the positivity $2C + B > 0$ remain strict, the stability conclusion $1 - p_0^2 - p_1 + p_0 p_2 > 0$ still holds everywhere for $\cos\theta \ne 1$.
- **Lean counterexample**: `Papers.arxiv_2012_10678.erratum_eq4_13a_counterexample` (`Papers/arxiv_2012_10678/Stability.lean`) checks all hypotheses at $\omega_0 = 1/2$, $s_1 = 3/2$, $s_2 = 3/2$, $\theta = \pi$ and proves equality $1 - p_0^2 - p_1 + p_0 p_2 = 2A + B = 9/16$ (hence negation of the strict inequality) alongside the strict repaired chain.
- **Amended theorems**: `Papers.arxiv_2012_10678.eq4_13a_repaired` and `Papers.arxiv_2012_10678.eq4_13a_pos` (`Papers/arxiv_2012_10678/Stability.lean`).

## Source & Attribution

- **Title**: *A multiple-relaxation-time lattice Boltzmann model based four-level finite-difference scheme for one-dimensional diffusion equation*
- **Authors / Creators**: Yuxin Lin, Ning Hong, Baochang Shi, and Zhenhua Chai
- **Copyright**: Copyright © 2020 the authors (retained under the Creative Commons Attribution 4.0 International License).
- **Source**: [https://arxiv.org/abs/2012.10678](https://arxiv.org/abs/2012.10678) (`arXiv:2012.10678v1`, `manuscript.tex`); published DOI [`10.1103/PhysRevE.104.015312`](https://doi.org/10.1103/PhysRevE.104.015312), *Phys. Rev. E* **104**, 015312 (2021).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal text: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided without warranties of any kind (see Section 5 of `CC BY 4.0` at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2012_10678.lean`, `Papers/arxiv_2012_10678/*.lean`, and `Papers/arxiv_2012_10678/README.md`) is an AI-generated mathematical adaptation and formalization of the definitions, theorems, proofs, and parameter analyses of `arXiv:2012.10678v1` in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered scope**:
  - Full algebraic derivation of the D1Q3 MRT-LB model and its equivalent explicit four-level macroscopic finite-difference scheme (Section 2, including SRT, TRT, RLB, and MLK reductions, `s₀`-independence, and recursive solution orbits `mrtLBOrbit`).
  - Full modified-equation and analytic `IsBigO` local truncation error analysis up to `O(Δx⁶)` on `C^8` diffusion PDE solutions under diffusive scaling, plus exact sixth-order parameter existence/necessity iff `0 < ε < 1 / √12` (Section 3).
  - Full von Neumann stability proof: equality of `mrtAmpMatrix` and `fdAmpMatrix` characteristic polynomials, Cayley–Möbius transform, Routh–Hurwitz / Schur–Cohn criteria, quadrant-by-quadrant strict Schur stability for `cos θ ≠ 1`, simple-root boundary factorization at `cos θ = 1`, and unconditional closed-unit-disk stability (`‖μ‖ ≤ 1`) (Section 4).
  - Analytical Dirichlet benchmark problem `(5.1)`–`(5.2)`, discrete `RMSE` `(5.3)` and convergence rate `C_R` `(40)`, certified `10⁻¹³` existence brackets around every Table 1 sixth-order parameter row, and exact algebraic/stability/`IsBigO` proofs for the parameter families in Tables 3 and 4 (Section 5).
- **Explicitly outside formalized scope**: Empirical floating-point time-marching simulations and plotted figures (`Fig. 1`–`Fig. 5`, and empirical `RMSE` / `C_R` simulation measurements reported in Tables 2–4) are numerical simulation runs rather than formal theorems and are not executed inside Lean.

## Module Structure

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2012_10678.lean`](Papers/arxiv_2012_10678/) | Umbrella | Exports all five section modules with module-level overview. |
| [`Papers/arxiv_2012_10678/Model.lean`](Papers/arxiv_2012_10678/Model.lean) | Section 2 & §3 Remark I | D1Q3 lattice velocities, transform matrix `M` and explicit `M⁻¹`, collision/source updates, `IsMRTLBSolution` to `IsFourLevelFDSolution` equivalence, `mrtLBOrbit` non-vacuity, SRT/TRT/RLB/MLK specializations, and Eq. `(2.12)`/`(2.18)`/`(2.19)` formalization notes witnesses. |
| [`Papers/arxiv_2012_10678/Accuracy.lean`](Papers/arxiv_2012_10678/Accuracy.lean) | Section 3 (truncation error) | Mesh Fourier number, 4th/6th-order residuals, modified-equation Taylor identities `(3.1)`–`(3.4)`, `IsDiffusionPDESolution` PDE identities, and `IsBigO` truncation error theorems. |
| [`Papers/arxiv_2012_10678/SixthOrderParams.lean`](Papers/arxiv_2012_10678/SixthOrderParams.lean) | Section 3 (root existence) | Cubic parameter elimination `sixthOrderCubic`, exact `0 < ε < 1 / √12` sixth-order solvability characterization `exists_sixthOrder_params_iff`, and `ε = 0.28` counterexample. |
| [`Papers/arxiv_2012_10678/Stability.lean`](Papers/arxiv_2012_10678/Stability.lean) | Section 4 | `mrtAmpMatrix` (`G`) and `fdAmpMatrix` (`H`), Fourier action on genuine solutions, identical charpoly `ampCharPoly`, Cayley–Möbius and Routh–Hurwitz equivalences, quadrant-wise Schur stability (`cos θ ≠ 1`), `cos θ = 1` boundary factorization, unconditional `‖μ‖ ≤ 1`, and Eq. `(4.13a)` counterexample. |
| [`Papers/arxiv_2012_10678/Numerical.lean`](Papers/arxiv_2012_10678/Numerical.lean) | Section 5 | Benchmark solution `sin(π x) exp(-κ π² t)`, `rmse` (bridged to `NumericalAnalysis.rootMeanSquareError`), `convergenceRate` asymptotics, Table 1 sixth-order root brackets (`10⁻¹³`), and Tables 3–4 exact parameter, stability, and `IsBigO` theorems. |
| `## Formalization Notes` | Compiled source | Five verified statement discrepancies with Lean counterexamples and repairs. |

## Verification

All exported modules build with zero `sorry`s and standard Lean axioms only; see `## Formalization Notes` for the five compiled-source statement discrepancies verified during formalization.
